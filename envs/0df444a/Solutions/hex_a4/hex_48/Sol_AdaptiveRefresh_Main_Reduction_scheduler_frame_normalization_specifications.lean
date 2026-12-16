-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_frame_normalization_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T08:16:41.845474+00:00
-- url     : https://prove2.me/submissions/ead33fd2-b64b-4c52-acd3-3755750ce757

import Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
open private isRemoval wasRemoved from Definitions.hex_d4.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerFrameNormalization

namespace AdaptiveRefresh.Main.Reduction

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

private theorem frameNormImported_edit_records : (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  piece_batch_specifications.2.2.2.2.2.2.2.2.2

@[simp] private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] private theorem frameNormCheckpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

private theorem wasRemoved_iff (edits : List PieceEdit) (key : ℕ) :
    wasRemoved edits key = true ↔ PieceEdit.remove key ∈ edits := by
  rw [wasRemoved, List.any_eq_true]
  constructor
  · rintro ⟨edit, he, hRemove⟩
    cases edit <;> simp [isRemoval] at hRemove
    simpa [hRemove] using he
  · intro he
    exact ⟨_, he, by simp [isRemoval]⟩

private theorem removal_key_flip (a b : ℕ) : (!(a == b)) = (b != a) := by
  change (!(a == b)) = (!(b == a))
  have same : (a == b) = (b == a) := Bool.eq_iff_iff.mpr (by simpa only [beq_iff_eq] using (eq_comm : a = b ↔ b = a))
  rw [same]

private theorem lastRemovalRank_le (key : ℕ) (edits : List PieceEdit) :
    lastRemovalRank key edits ≤ frameRecordCount edits := by
  induction edits with
  | nil => rfl
  | cons edit rest ih =>
    unfold lastRemovalRank
    dsimp only
    split
    · exact le_rfl
    · simpa [frameRecordCount,Nat.add_comm] using le_trans ih (Nat.le_add_right (frameRecordCount rest) (pieceEditRecords edit))

private theorem lastRemovalRank_eq_zero (key : ℕ) (edits : List PieceEdit) :
    lastRemovalRank key edits = 0 ↔ PieceEdit.remove key ∉ edits := by
  induction edits with
  | nil => simp [lastRemovalRank]
  | cons edit rest ih =>
    have nonzero : frameRecordCount (edit :: rest) ≠ 0 := by
      cases edit <;> simp [frameRecordCount,pieceEditRecords]
    have tag : isRemoval key edit = true ↔ edit = .remove key := by
      cases edit <;> simp [isRemoval]
    simp only [lastRemovalRank]
    by_cases removed : PieceEdit.remove key ∈ rest
    · have rank : lastRemovalRank key rest ≠ 0 := fun h => (ih.mp h) removed
      simp [rank,removed]
    · have rank := ih.mpr removed
      by_cases same : edit = .remove key
      · subst edit
        simp [rank,isRemoval,nonzero,removed]
      · have negative : isRemoval key edit = false := Bool.eq_false_iff.mpr (fun h => same (tag.mp h))
        simp [rank,negative,removed,same,Ne.symm same]

private theorem frameRecordCount_positive (edit : PieceEdit) (rest : List PieceEdit) :
    frameRecordCount rest < frameRecordCount (edit :: rest) := by
  cases edit <;> simp [frameRecordCount,pieceEditRecords]

/-- A non-removal edit is suppressed exactly when its marked removal
lies later in the unread suffix. -/
private theorem lastRemovalRank_skip (key : ℕ) (rest : List PieceEdit) (edit : PieceEdit)
    (notRemoval : isRemoval key edit = false) :
    let rank := lastRemovalRank key (edit :: rest)
    (0 < rank ∧ rank < frameRecordCount (edit :: rest)) ↔ wasRemoved rest key = true := by
  rw [wasRemoved_iff]
  dsimp only
  simp only [lastRemovalRank,notRemoval,Bool.false_eq_true,and_false,if_false]
  constructor
  · intro present
    by_contra absent
    have zero := (lastRemovalRank_eq_zero key rest).mpr absent
    omega
  · intro present
    have nonzero : lastRemovalRank key rest ≠ 0 := fun e => (lastRemovalRank_eq_zero key rest).mp e present
    exact ⟨Nat.pos_of_ne_zero nonzero,(lastRemovalRank_le key rest).trans_lt (frameRecordCount_positive edit rest)⟩

/-- Clearing a mark at this test leaves later marks intact. -/
private theorem lastRemovalRank_clear (key : ℕ) (rest : List PieceEdit) :
    lastRemovalRank key (.remove key :: rest) = frameRecordCount (.remove key :: rest) ↔
      PieceEdit.remove key ∉ rest := by
  have bigger := frameRecordCount_positive (.remove key) rest
  by_cases later : PieceEdit.remove key ∈ rest
  · have nonzero : lastRemovalRank key rest ≠ 0 := fun e => (lastRemovalRank_eq_zero key rest).mp e later
    have le := lastRemovalRank_le key rest
    simp [lastRemovalRank,nonzero,later,show lastRemovalRank key rest ≠ frameRecordCount (.remove key :: rest) by omega]
  · have empty := (lastRemovalRank_eq_zero key rest).mpr later
    simp [lastRemovalRank,empty,isRemoval,later]

/-- The RAM table describes the unread suffix. Clearing a final removal
restores the same invariant without rewriting any other key. -/
private theorem lastRemovalRank_replay_step (edit : PieceEdit) (rest : List PieceEdit) :
    let table := fun key => lastRemovalRank key (edit :: rest)
    let next := match edit with
      | .remove key => if table key = frameRecordCount (edit :: rest) then Function.update table key 0 else table
      | _ => table
    next = fun key => lastRemovalRank key rest := by
  dsimp only
  funext key
  cases edit with
  | eraseEdge other id => simp [lastRemovalRank,isRemoval]
  | create other parents edges => simp [lastRemovalRank,isRemoval]
  | remove other =>
    dsimp only
    by_cases together : key = other
    · subst other
      by_cases missing : PieceEdit.remove key ∉ rest
      · have empty := (lastRemovalRank_eq_zero key rest).mpr missing
        simp [lastRemovalRank,empty,isRemoval]
      · have present : lastRemovalRank key rest ≠ 0 := fun e => missing ((lastRemovalRank_eq_zero key rest).mp e)
        have different := fun h => missing ((lastRemovalRank_clear key rest).mp h)
        rw [if_neg different]
        simp [lastRemovalRank,present]
    · by_cases last : lastRemovalRank other (.remove other :: rest) = frameRecordCount (.remove other :: rest) <;>
        simp only [last,if_true,if_false,Function.update_of_ne together] <;>
        simp [lastRemovalRank,isRemoval,Ne.symm together]

/-- The forward scan overwrites earlier marks for the same key. Values
for keys missing from the scan are preserved. -/
private theorem scanRemovalRanks_at (edits : List PieceEdit) (table : ℕ → ℕ) (key : ℕ) :
    scanRemovalRanks edits table key =
      if lastRemovalRank key edits = 0 then table key else lastRemovalRank key edits := by
  induction edits generalizing table with
  | nil => simp [scanRemovalRanks,lastRemovalRank]
  | cons edit rest ih =>
    simp only [scanRemovalRanks,lastRemovalRank,ih]
    by_cases remaining : lastRemovalRank key rest = 0
    · cases edit with
      | remove other =>
        by_cases same : key = other
        · subst other
          simp [isRemoval,remaining,frameRecordCount,pieceEditRecords]
        · simp [isRemoval,remaining,same,Ne.symm same,Function.update_of_ne]
      | eraseEdge other id => simp [isRemoval,remaining]
      | create other labels edges => simp [isRemoval,remaining]
    · simp [remaining]

/-- The first pass only follows the retire handler. Repeated removals
of a key have no effect once its original directory entry is gone. -/
private theorem frameRemovalEdits_fold (edits : List PieceEdit) (batches : List PieceBatch) :
    (frameRemovalEdits edits).foldl advancePieceBatches batches = survivingOldBatches edits batches := by
  induction edits generalizing batches with
  | nil => simp [frameRemovalEdits,survivingOldBatches,wasRemoved]
  | cons edit rest ih =>
    cases edit with
    | remove key =>
      change (frameRemovalEdits rest).foldl advancePieceBatches (advancePieceBatches batches (.remove key)) = _
      rw [ih]
      simp [survivingOldBatches,advancePieceBatches,wasRemoved,isRemoval,List.filter_filter,
        Bool.not_or,removal_key_flip,Bool.and_comm]
    | eraseEdge key id => exact ih batches
    | create key parents edges => exact ih batches

private theorem advanceFrameReplay_suffix (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch) :
    advanceFrameReplay ⟨frameRecordCount (edit::rest), fun key => lastRemovalRank key (edit::rest), batches⟩ edit =
      ⟨frameRecordCount rest, fun key => lastRemovalRank key rest,
        match edit with
        | .remove _ => batches
        | .eraseEdge key _ | .create key _ _ =>
          if wasRemoved rest key then batches else advancePieceBatches batches edit⟩ := by
  have count : frameRecordCount (edit::rest)-pieceEditRecords edit = frameRecordCount rest := by
    change pieceEditRecords edit+frameRecordCount rest-pieceEditRecords edit = _
    omega
  have ranks := lastRemovalRank_replay_step edit rest
  cases edit with
  | remove key =>
    simpa only [advanceFrameReplay,count] using
      congrArg (fun table => (⟨frameRecordCount rest,table,batches⟩ : FrameScanState)) ranks
  | eraseEdge key id =>
    have zero : lastRemovalRank key (.eraseEdge key id::rest) = 0 ↔ wasRemoved rest key = false := by
      rw [lastRemovalRank_eq_zero]
      simp [wasRemoved_iff,Bool.eq_false_iff]
    cases marked : wasRemoved rest key
    · have z := zero.mpr marked
      simpa only [advanceFrameReplay,count,z,marked,Bool.false_eq_true,if_true,if_false] using
        congrArg (fun table => (⟨frameRecordCount rest,table,advancePieceBatches batches (.eraseEdge key id)⟩ : FrameScanState)) ranks
    · have nz : lastRemovalRank key (.eraseEdge key id::rest) ≠ 0 := by simp [zero,marked]
      simpa only [advanceFrameReplay,count,nz,marked,if_true,if_false] using
        congrArg (fun table => (⟨frameRecordCount rest,table,batches⟩ : FrameScanState)) ranks
  | create key parents edges =>
    have zero : lastRemovalRank key (.create key parents edges::rest) = 0 ↔ wasRemoved rest key = false := by
      rw [lastRemovalRank_eq_zero]
      simp [wasRemoved_iff,Bool.eq_false_iff]
    cases marked : wasRemoved rest key
    · have z := zero.mpr marked
      simpa only [advanceFrameReplay,count,z,marked,Bool.false_eq_true,if_true,if_false] using
        congrArg (fun table => (⟨frameRecordCount rest,table,advancePieceBatches batches (.create key parents edges)⟩ : FrameScanState)) ranks
    · have nz : lastRemovalRank key (.create key parents edges::rest) ≠ 0 := by simp [zero,marked]
      simpa only [advanceFrameReplay,count,nz,marked,if_true,if_false] using
        congrArg (fun table => (⟨frameRecordCount rest,table,batches⟩ : FrameScanState)) ranks

/-- The live scheduler list is the original intermediate list with
exactly the lifetimes that end in the remaining suffix filtered out. -/
private theorem advanceFrameReplay_survivors (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch) :
    advanceFrameReplay
      ⟨frameRecordCount (edit::rest),(fun key => lastRemovalRank key (edit::rest)),survivingOldBatches (edit::rest) batches⟩ edit =
    ⟨frameRecordCount rest,(fun key => lastRemovalRank key rest),survivingOldBatches rest (advancePieceBatches batches edit)⟩ := by
  rw [advanceFrameReplay_suffix]
  congr 1
  cases edit with
  | remove key =>
    simp [survivingOldBatches,wasRemoved,isRemoval,advancePieceBatches,List.filter_filter,
      Bool.not_or,removal_key_flip,Bool.and_comm]
  | create key parents edges =>
    have preserve (k : ℕ) : wasRemoved (.create key parents edges::rest) k = wasRemoved rest k := rfl
    cases h : wasRemoved rest key <;>
      simp [survivingOldBatches,advancePieceBatches,preserve,h,initialPieceBatch,newPiece]
  | eraseEdge key id =>
    simp only [survivingOldBatches,advancePieceBatches,List.filter_map,Function.comp_def]
    have keyAfter (b : PieceBatch) :
        (if b.start.key = key then {b with erasedRev := id::b.erasedRev} else b).start.key = b.start.key := by
      split <;> rfl
    have untouched (k : ℕ) : wasRemoved (.eraseEdge key id::rest) k = wasRemoved rest k := rfl
    simp only [keyAfter,untouched]
    cases h : wasRemoved rest key
    · simp [h,advancePieceBatches]
    · simp only [h,if_true]
      conv_lhs => rw [← List.map_id (batches.filter fun b => !wasRemoved rest b.start.key)]
      apply List.map_congr_left
      intro b member
      have keep := (List.mem_filter.mp member).2
      have other : b.start.key ≠ key := by intro same; simp [same,h] at keep
      simp [other]

private theorem surviving_erase_has_live_edge (batches : List PieceBatch) (rest : List PieceEdit) (key id : ℕ)
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (batches.map PieceBatch.checkpoint) (.eraseEdge key id) = some next)
    (kept : .remove key ∉ rest) :
    ∃ b ∈ survivingOldBatches (.eraseEdge key id::rest) batches,
      b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id := by
  simp only [applyPieceEdit] at valid
  cases found : (batches.map PieceBatch.checkpoint).find? (fun p => p.key == key) with
  | none => simp [found] at valid
  | some p =>
    have hm := List.mem_of_find?_eq_some found
    have same : p.key = key := by simpa using List.find?_some found
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
    have bKey : b.start.key = key := by simpa using same
    have checked := valid
    simp [found] at checked
    obtain ⟨e,he,hId⟩ := checked.1
    refine ⟨b,List.mem_filter.mpr ⟨hb,?_⟩,bKey,e,he,hId⟩
    rw [bKey,show wasRemoved (.eraseEdge key id::rest) key = wasRemoved rest key from rfl]
    have no : wasRemoved rest key = false := by
      cases mark : wasRemoved rest key
      · rfl
      · exact (kept ((wasRemoved_iff _ _).mp mark)).elim
    simp [no]

private theorem frameReplay_finish (edits : List PieceEdit) (batches : List PieceBatch) :
    edits.foldl advanceFrameReplay ⟨frameRecordCount edits,fun key => lastRemovalRank key edits,batches⟩ =
      ⟨0,(fun _ => 0),(survivingFrameEdits edits).foldl advancePieceBatches batches⟩ := by
  induction edits generalizing batches with
  | nil => rfl
  | cons edit rest ih =>
    rw [List.foldl_cons,advanceFrameReplay_suffix]
    cases edit with
    | remove key => exact ih batches
    | eraseEdge key id =>
      cases mark : wasRemoved rest key <;> simpa [survivingFrameEdits,mark] using ih _
    | create key parents edges =>
      cases mark : wasRemoved rest key <;> simpa [survivingFrameEdits,mark] using ih _

private theorem advanceFrameScan_finish (edits : List PieceEdit) (table : ℕ → ℕ) (batches : List PieceBatch) :
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,table,batches⟩ =
      ⟨0,scanRemovalRanks edits table,(frameRemovalEdits edits).foldl advancePieceBatches batches⟩ := by
  induction edits generalizing table batches with
  | nil => rfl
  | cons edit rest ih =>
    have count : frameRecordCount (edit :: rest)-pieceEditRecords edit = frameRecordCount rest := by
      change pieceEditRecords edit+(rest.map pieceEditRecords).sum-pieceEditRecords edit = (rest.map pieceEditRecords).sum
      omega
    cases edit <;> simp [advanceFrameScan,List.foldl_cons,scanRemovalRanks,frameRemovalEdits,count,ih]

private theorem frameScan_init_to_replay (edits : List PieceEdit) (batches : List PieceBatch) :
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,(fun _ => 0),batches⟩ =
      ⟨0,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩ := by
  rw [advanceFrameScan_finish,frameRemovalEdits_fold]
  congr 1
  funext key
  rw [scanRemovalRanks_at]
  split <;> simp_all

/-- Retiring old lifetimes before replay and skipping transient births
preserves the final batch list, including its order. -/
private theorem survivingFrameEdits_fold (edits : List PieceEdit) (batches : List PieceBatch) :
    (survivingFrameEdits edits).foldl advancePieceBatches (survivingOldBatches edits batches) =
      edits.foldl advancePieceBatches batches := by
  have replay (es : List PieceEdit) (bs : List PieceBatch) :
      es.foldl advanceFrameReplay
        ⟨frameRecordCount es,(fun key => lastRemovalRank key es),survivingOldBatches es bs⟩ =
        ⟨0,(fun _ => 0),es.foldl advancePieceBatches bs⟩ := by
    induction es generalizing bs with
    | nil => simp [frameRecordCount,lastRemovalRank,survivingOldBatches,wasRemoved]
    | cons edit rest ih =>
      rw [List.foldl_cons,List.foldl_cons,advanceFrameReplay_survivors]
      exact ih (advancePieceBatches bs edit)
  have outcome := congrArg FrameScanState.batches (replay edits batches)
  rw [frameReplay_finish] at outcome
  exact outcome
private theorem survivingFrameEdits_no_remove (edits : List PieceEdit) (key : ℕ) :
    PieceEdit.remove key ∉ survivingFrameEdits edits := by
  induction edits with
  | nil => simp [survivingFrameEdits]
  | cons edit rest ih =>
    cases edit <;> simp only [survivingFrameEdits]
    · exact ih
    all_goals split <;> simp [ih]

private theorem survivingFrameEdits_sublist (edits : List PieceEdit) :
    (survivingFrameEdits edits).Sublist edits := by
  induction edits with
  | nil => exact List.Sublist.refl []
  | cons edit rest ih =>
    cases edit with
    | remove key => exact ih.cons _
    | eraseEdge key id =>
      simp only [survivingFrameEdits]
      split
      · exact ih.cons _
      · exact ih.cons_cons _
    | create key parents edges =>
      simp only [survivingFrameEdits]
      split
      · exact ih.cons _
      · exact ih.cons_cons _

private theorem frameRecordCount_ge_length (edits : List PieceEdit) : edits.length ≤ frameRecordCount edits := by
  induction edits with
  | nil => exact le_rfl
  | cons edit rest ih =>
    have more := frameRecordCount_positive edit rest
    simp only [List.length_cons]
    omega

/-- Charge the fixed overhead of both scanning loops by the number of
records in the decomposer's frame. Child work is charged separately. -/
private theorem normalizedFrame_scans_le_records {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (decoded : decodeEdits fuel rows = some edits) :
    edits.length + (survivingFrameEdits edits).length ≤ 2*rows.length := by
  have replay := (survivingFrameEdits_sublist edits).length_le
  have total := frameNormImported_edit_records decoded
  change frameRecordCount edits = rows.length at total
  have allEdits := frameRecordCount_ge_length edits
  omega

private theorem weaklyRetainsBatch (edits : List PieceEdit) (batches : List PieceBatch)
    (piece : ExpanderPiece) (kept : PieceEdit.remove piece.key ∉ edits)
    (existsBatch : ∃ b ∈ batches, b.start = piece) :
    ∃ b ∈ edits.foldl advancePieceBatches batches, b.start = piece := by
  induction edits generalizing batches with
  | nil => exact existsBatch
  | cons e rest ih =>
    apply ih (advancePieceBatches batches e) (fun hr => kept (List.mem_cons_of_mem _ hr))
    obtain ⟨b, mem, rfl⟩ := existsBatch
    cases e with
    | remove key =>
      have different : b.start.key ≠ key := by
        intro eq
        exact kept (List.mem_cons.mpr (Or.inl (by rw [eq])))
      exact ⟨b,List.mem_filter.mpr ⟨mem,by simp [different]⟩,rfl⟩
    | eraseEdge key id =>
      refine ⟨_,List.mem_map_of_mem mem,?_⟩
      split <;> rfl
    | create key parents edges =>
      exact ⟨b,List.mem_cons_of_mem _ mem,rfl⟩

private theorem survivingCreate_has_batch (edits : List PieceEdit) (batches : List PieceBatch)
    (key : ℕ) (parents : List ℕ) (edges : Graph)
    (kept : PieceEdit.create key parents edges ∈ survivingFrameEdits edits) :
    ∃ b ∈ (survivingFrameEdits edits).foldl advancePieceBatches batches,
      b.start = newPiece key parents edges := by
  generalize replayEq : survivingFrameEdits edits = replay at kept ⊢
  have noRemove : PieceEdit.remove key ∉ replay := replayEq ▸ survivingFrameEdits_no_remove edits key
  clear replayEq
  induction replay generalizing batches with
  | nil => simp at kept
  | cons e rest ih =>
    rw [List.foldl_cons]
    have restSafe : PieceEdit.remove key ∉ rest := fun h => noRemove (List.mem_cons_of_mem _ h)
    rcases List.mem_cons.mp kept with here | later
    · subst e
      apply weaklyRetainsBatch rest _ _ restSafe
      exact ⟨initialPieceBatch (newPiece key parents edges),by simp [advancePieceBatches],rfl⟩
    · exact ih (advancePieceBatches batches e) later restSafe

/-- Every birth that the normalized replay launches satisfies the graph
premise of the child sampler, using validity at the end of this frame. -/
private theorem survivingFrameEdits_valid_birth {C φ : ℝ} {n m : ℕ} {G : Graph}
    {edits : List PieceEdit} {batches : List PieceBatch}
    (valid : ValidDecomposition C φ n m G ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    {key : ℕ} {parents : List ℕ} {edges : Graph}
    (kept : PieceEdit.create key parents edges ∈ survivingFrameEdits edits) :
    ValidGraph parents.length edges ∧ UnweightedInput edges := by
  obtain ⟨batch, mem, start⟩ := survivingCreate_has_batch edits (survivingOldBatches edits batches) key parents edges kept
  rw [survivingFrameEdits_fold] at mem
  have fields (b : PieceBatch) : b.checkpoint.parent = b.start.parent ∧ b.checkpoint.birth = b.start.birth := by
    rcases b with ⟨p,ids⟩
    induction ids with
    | nil => exact ⟨rfl,rfl⟩
    | cons id rest ih => exact ih
  obtain ⟨par,birth⟩ := fields batch
  rw [start] at par birth
  have facts := valid.2.2.2.2 _ (List.mem_map_of_mem mem)
  have graph := facts.2.2.1
  have unit := facts.2.2.2.2.1
  rw [par,birth] at graph
  rw [birth] at unit
  exact ⟨graph,unit⟩

private theorem advance_origin {batches : List PieceBatch} {edit : PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ advancePieceBatches batches edit) :
    (∃ prev ∈ batches, batch.start = prev.start ∧ edit ≠ .remove batch.start.key) ∨
      ∃ key parent edges, edit = .create key parent edges ∧ batch.start = newPiece key parent edges := by
  cases edit with
  | remove key =>
    obtain ⟨hb', hkey⟩ := List.mem_filter.mp hb
    refine Or.inl ⟨batch, hb', rfl, ?_⟩
    intro he
    injection he with heq
    simp [heq] at hkey
  | eraseEdge key id =>
    obtain ⟨prev, hp, rfl⟩ := List.mem_map.mp hb
    exact Or.inl ⟨prev, hp, by split <;> rfl, by intro h; cases h⟩
  | create key parent edges =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr ⟨key, parent, edges, rfl, rfl⟩
    · exact Or.inl ⟨batch, hb, rfl, by intro h; cases h⟩

/-- A surviving context comes from a piece that was never removed, or
from a creation in this frame. Reusing a key after removal counts as
a fresh creation, even if its piece record is identical. -/
private theorem grouped_edits_origin {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches) :
    (∃ prev ∈ batches, batch.start = prev.start ∧ PieceEdit.remove batch.start.key ∉ edits) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges := by
  induction edits generalizing batches with
  | nil => exact Or.inl ⟨batch, hb, rfl, List.not_mem_nil⟩
  | cons edit rest ih =>
    rcases ih (batches := advancePieceBatches batches edit) hb with
      ⟨prev, hp, heq, hn⟩ | ⟨key, parent, edges, hm, heq⟩
    · rcases advance_origin hp with ⟨start, hs, heq', hne⟩ | ⟨key, parent, edges, rfl, heq'⟩
      · refine Or.inl ⟨start, hs, heq.trans heq', ?_⟩
        intro h
        rcases List.mem_cons.mp h with h | h
        · exact hne (h.symm.trans (congrArg (fun p : ExpanderPiece => PieceEdit.remove p.key) heq))
        · exact hn h
      · exact Or.inr ⟨key, parent, edges, List.mem_cons_self, heq.trans heq'⟩
    · exact Or.inr ⟨key, parent, edges, List.mem_cons_of_mem _ hm, heq⟩

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (edits : List PieceEdit) (key : ℕ),
    wasRemoved edits key = true ↔ PieceEdit.remove key ∈ edits) ∧
  (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits ≤ frameRecordCount edits) ∧
  (∀ (key : ℕ) (edits : List PieceEdit),
    lastRemovalRank key edits = 0 ↔ PieceEdit.remove key ∉ edits) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit),
    frameRecordCount rest < frameRecordCount (edit :: rest)) ∧
  (∀ (key : ℕ) (rest : List PieceEdit) (edit : PieceEdit)
    (notRemoval : isRemoval key edit = false),
    let rank := lastRemovalRank key (edit :: rest)
    (0 < rank ∧ rank < frameRecordCount (edit :: rest)) ↔ wasRemoved rest key = true) ∧
  (∀ (key : ℕ) (rest : List PieceEdit),
    lastRemovalRank key (.remove key :: rest) = frameRecordCount (.remove key :: rest) ↔
      PieceEdit.remove key ∉ rest) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit),
    let table := fun key => lastRemovalRank key (edit :: rest)
    let next := match edit with
      | .remove key => if table key = frameRecordCount (edit :: rest) then Function.update table key 0 else table
      | _ => table
    next = fun key => lastRemovalRank key rest) ∧
  (∀ (edits : List PieceEdit) (table : ℕ → ℕ) (key : ℕ),
    scanRemovalRanks edits table key =
      if lastRemovalRank key edits = 0 then table key else lastRemovalRank key edits) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    (frameRemovalEdits edits).foldl advancePieceBatches batches = survivingOldBatches edits batches) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay ⟨frameRecordCount (edit::rest), fun key => lastRemovalRank key (edit::rest), batches⟩ edit =
      ⟨frameRecordCount rest, fun key => lastRemovalRank key rest,
        match edit with
        | .remove _ => batches
        | .eraseEdge key _ | .create key _ _ =>
          if wasRemoved rest key then batches else advancePieceBatches batches edit⟩) ∧
  (∀ (edit : PieceEdit) (rest : List PieceEdit) (batches : List PieceBatch),
    advanceFrameReplay
      ⟨frameRecordCount (edit::rest),(fun key => lastRemovalRank key (edit::rest)),survivingOldBatches (edit::rest) batches⟩ edit =
    ⟨frameRecordCount rest,(fun key => lastRemovalRank key rest),survivingOldBatches rest (advancePieceBatches batches edit)⟩) ∧
  (∀ (batches : List PieceBatch) (rest : List PieceEdit) (key id : ℕ)
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (batches.map PieceBatch.checkpoint) (.eraseEdge key id) = some next)
    (kept : .remove key ∉ rest),
    ∃ b ∈ survivingOldBatches (.eraseEdge key id::rest) batches,
      b.start.key = key ∧ ∃ e ∈ b.checkpoint.live, e.id = id) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameReplay ⟨frameRecordCount edits,fun key => lastRemovalRank key edits,batches⟩ =
      ⟨0,(fun _ => 0),(survivingFrameEdits edits).foldl advancePieceBatches batches⟩) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    edits.foldl advanceFrameScan ⟨frameRecordCount edits,(fun _ => 0),batches⟩ =
      ⟨0,(fun key => lastRemovalRank key edits),survivingOldBatches edits batches⟩) ∧
  (∀ (edits : List PieceEdit) (batches : List PieceBatch),
    (survivingFrameEdits edits).foldl advancePieceBatches (survivingOldBatches edits batches) =
      edits.foldl advancePieceBatches batches) ∧
  (∀ (edits : List PieceEdit) (key : ℕ),
    PieceEdit.remove key ∉ survivingFrameEdits edits) ∧
  (∀ (edits : List PieceEdit),
    (survivingFrameEdits edits).Sublist edits) ∧
  (∀ (edits : List PieceEdit),
    edits.length ≤ frameRecordCount edits) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (decoded : decodeEdits fuel rows = some edits),
    edits.length + (survivingFrameEdits edits).length ≤ 2*rows.length) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {G : Graph}
    {edits : List PieceEdit} {batches : List PieceBatch}
    (valid : ValidDecomposition C φ n m G ((edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint))
    {key : ℕ} {parents : List ℕ} {edges : Graph}
    (kept : PieceEdit.create key parents edges ∈ survivingFrameEdits edits),
    ValidGraph parents.length edges ∧ UnweightedInput edges) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches),
    (∃ prev ∈ batches, batch.start = prev.start ∧ PieceEdit.remove batch.start.key ∉ edits) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges) :=
  ⟨@wasRemoved_iff,
    @lastRemovalRank_le,
    @lastRemovalRank_eq_zero,
    @frameRecordCount_positive,
    @lastRemovalRank_skip,
    @lastRemovalRank_clear,
    @lastRemovalRank_replay_step,
    @scanRemovalRanks_at,
    @frameRemovalEdits_fold,
    @advanceFrameReplay_suffix,
    @advanceFrameReplay_survivors,
    @surviving_erase_has_live_edge,
    @frameReplay_finish,
    @frameScan_init_to_replay,
    @survivingFrameEdits_fold,
    @survivingFrameEdits_no_remove,
    @survivingFrameEdits_sublist,
    @frameRecordCount_ge_length,
    @normalizedFrame_scans_le_records,
    @survivingFrameEdits_valid_birth,
    @grouped_edits_origin⟩

#print axioms solution
