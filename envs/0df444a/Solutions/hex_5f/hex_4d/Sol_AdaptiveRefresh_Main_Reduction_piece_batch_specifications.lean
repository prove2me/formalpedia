-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.piece_batch_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-15T20:48:03.488029+00:00
-- url     : https://prove2.me/submissions/2c914438-976b-4265-ab98-77210013a994

import Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

set_option autoImplicit false

namespace AdaptiveRefresh.Main.Reduction

open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

theorem initialization_births_have_no_deletions (edits : List PieceEdit) (initial : List PieceBatch)
    (onlyBirths : ∀ edit ∈ edits, edit.isBirth)
    (noDeletions : ∀ b ∈ initial, b.erasedRev = []) :
    ∀ b ∈ edits.foldl advancePieceBatches initial, b.erasedRev = [] := by
  induction edits generalizing initial with
  | nil => exact noDeletions
  | cons edit rest ih =>
    have birth := onlyBirths edit (by simp)
    cases edit with
    | remove _ | eraseEdge _ _ => exact birth.elim
    | create key parents edges =>
      apply ih _ (fun e he => onlyBirths e (List.mem_cons_of_mem _ he))
      intro b member
      rcases List.mem_cons.mp member with rfl | inside
      · rfl
      · exact noDeletions b inside

@[simp] private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] theorem PieceBatch.checkpoint_key (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

theorem PieceBatch.checkpoint_live_sublist (batch : PieceBatch) :
    batch.checkpoint.live.Sublist batch.start.live := by
  rcases batch with ⟨start, ids⟩
  induction ids with
  | nil => exact List.Sublist.refl _
  | cons id ids ih =>
    exact List.filter_sublist.trans ih

private theorem checkpoint_advance_erase (batch : PieceBatch) (key id : ℕ) :
    (if batch.start.key = key then {batch with erasedRev := id :: batch.erasedRev}
      else batch).checkpoint =
    (if batch.checkpoint.key = key then eraseFromPiece batch.checkpoint id
      else batch.checkpoint) := by
  rw [PieceBatch.checkpoint_key]
  split <;> rfl

private theorem checkpoint_advance {batches : List PieceBatch} {edit : PieceEdit}
    {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next) :
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next := by
  cases edit with
  | remove key =>
    simp only [applyPieceEdit] at h
    split at h
    · have heq := (Option.some.inj h).symm
      simp [advancePieceBatches, List.filter_map, Function.comp_def, heq]
    · contradiction
  | eraseEdge key id =>
    simp only [applyPieceEdit] at h
    cases heq : (batches.map PieceBatch.checkpoint).find? (fun p => p.key == key) with
    | none => simp [heq] at h
    | some piece =>
      simp [heq] at h
      rw [← h.2]
      simp only [advancePieceBatches, List.map_map]
      exact List.map_congr_left fun batch _ => checkpoint_advance_erase batch key id
  | create key parent edges =>
    simp only [applyPieceEdit] at h
    split at h
    · contradiction
    · exact Option.some.inj h

theorem checkpoints_of_grouped_edits {batches : List PieceBatch} {edits : List PieceEdit}
    {pieces : List ExpanderPiece}
    (h : applyPieceEdits (batches.map PieceBatch.checkpoint) edits = some pieces) :
    (edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint = pieces := by
  induction edits generalizing batches with
  | nil => exact Option.some.inj h
  | cons edit rest ih =>
    unfold applyPieceEdits at h
    cases heq : applyPieceEdit (batches.map PieceBatch.checkpoint) edit with
    | none => simp [heq] at h
    | some next =>
      have hrest : applyPieceEdits next rest = some pieces := by simpa [heq] using h
      have hnext := checkpoint_advance heq
      exact ih (batches := advancePieceBatches batches edit) (hnext ▸ hrest)

private theorem advance_start {batches : List PieceBatch} {edit : PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ advancePieceBatches batches edit) :
    (∃ prev ∈ batches, batch.start = prev.start) ∨
      ∃ key parent edges, edit = .create key parent edges ∧ batch.start = newPiece key parent edges := by
  cases edit with
  | remove key =>
    exact Or.inl ⟨batch, List.mem_of_mem_filter hb, rfl⟩
  | eraseEdge key id =>
    obtain ⟨prev, hp, rfl⟩ := List.mem_map.mp hb
    exact Or.inl ⟨prev, hp, by split <;> rfl⟩
  | create key parent edges =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact Or.inr ⟨key, parent, edges, rfl, rfl⟩
    · exact Or.inl ⟨batch, hb, rfl⟩

theorem grouped_edits_start {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches) :
    (∃ prev ∈ batches, batch.start = prev.start) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges := by
  induction edits generalizing batches with
  | nil => exact Or.inl ⟨batch, hb, rfl⟩
  | cons edit rest ih =>
    rcases ih (batches := advancePieceBatches batches edit) hb with
      ⟨prev, hp, heq⟩ | ⟨key, parent, edges, hm, heq⟩
    · rcases advance_start hp with ⟨start, hs, heq'⟩ | ⟨key, parent, edges, rfl, heq'⟩
      · exact Or.inl ⟨start, hs, heq.trans heq'⟩
      · exact Or.inr ⟨key, parent, edges, List.mem_cons_self, heq.trans heq'⟩
    · exact Or.inr ⟨key, parent, edges, List.mem_cons_of_mem _ hm, heq⟩

theorem grouped_decomposition_frame {C φ : ℝ} {n m : ℕ} {old : List ExpanderPiece}
    {frame : Snapshot} {rest : List Snapshot}
    (h : ValidDecompositionTrace C φ n m old (frame :: rest)) :
    ∃ edits batches,
      decodeEdits frame.H.length frame.H = some edits ∧
      batches = edits.foldl advancePieceBatches (old.map initialPieceBatch) ∧
      ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m (batches.map PieceBatch.checkpoint) rest := by
  obtain ⟨edits, next, hdecode, happly, hvalid, hrest⟩ := h
  have hinitial : (old.map initialPieceBatch).map PieceBatch.checkpoint = old := by
    simp only [List.map_map, Function.comp_def]
    exact List.map_id' old
  have hbatch : applyPieceEdits ((old.map initialPieceBatch).map PieceBatch.checkpoint)
      edits = some next := by rwa [hinitial]
  have heq := checkpoints_of_grouped_edits hbatch
  exact ⟨edits, _, hdecode, rfl, heq.symm ▸ hvalid, heq.symm ▸ hrest⟩

theorem deliverDeletionIDs_singleton (n m : ℕ) (G : Graph) (id : ℕ) :
    deliverDeletionIDs n m G [id] = deliver n m 0 true G ([1, id], []) := by
  simp only [deliverDeletionIDs]
  cases deliver n m 0 true G ([1, id], []) <;> rfl

private theorem deliver_one_deletion {n m id : ℕ} {G H : Graph}
    (hG : ValidGraph n G) (h : deliver n m 0 true G ([1, id], []) = some H) :
    ValidGraph n H ∧ H.length + 1 = G.length := by
  simp only [deliver] at h
  split at h
  · rename_i hLive
    obtain ⟨edge, he, hid⟩ := hLive
    have hmem : id ∈ G.map Edge.id := List.mem_map.mpr ⟨edge, he, hid⟩
    have hCount : (G.map Edge.id).count id = 1 := by
      rw [List.Nodup.count hG.1, if_pos hmem]
    rw [List.count_eq_length_filter, List.filter_map, List.length_map] at hCount
    change (G.filter fun e => e.id == id).length = 1 at hCount
    have hPredicate : (fun e : Edge => decide (e.id ≠ id)) = (fun e => e.id != id) := by
      funext e
      by_cases he : e.id = id <;> simp [he]
    rw [← Option.some.inj h, hPredicate]
    have hSub := List.filter_sublist (p := fun e : Edge => e.id != id) (l := G)
    refine ⟨⟨(hSub.map Edge.id).nodup hG.1, fun e he => hG.2 e (hSub.subset he)⟩, ?_⟩
    have hLength := List.length_eq_length_filter_add (l := G) (fun e => e.id != id)
    simpa only [bne, Bool.not_not, hCount] using hLength.symm
  · contradiction

theorem deliverDeletionIDs_length {n m : ℕ} {G H : Graph} {ids : List ℕ}
    (hG : ValidGraph n G) (h : deliverDeletionIDs n m G ids = some H) :
    ValidGraph n H ∧ H.length + ids.length = G.length := by
  induction ids generalizing G with
  | nil =>
    have heq : G = H := Option.some.inj h
    subst H
    exact ⟨hG, by simp⟩
  | cons id rest ih =>
    cases heq : deliver n m 0 true G ([1, id], []) with
    | none => simp [deliverDeletionIDs, heq] at h
    | some next =>
      obtain ⟨hNext, hLength⟩ := deliver_one_deletion hG heq
      have hRest : deliverDeletionIDs n m next rest = some H := by
        simpa [deliverDeletionIDs, heq] using h
      obtain ⟨hH, hTotal⟩ := ih hNext hRest
      exact ⟨hH, by simp only [List.length_cons]; omega⟩

theorem deliverDeletionBatch_singleton (n m : ℕ) (G : Graph) (id : ℕ) :
    deliverDeletionBatch n m G ([1, id], []) = deliver n m 0 true G ([1, id], []) :=
  deliverDeletionIDs_singleton n m G id

theorem batchOnlineStep_eq_onlineStep {P : OnlineProgram} {n m T : ℕ} {ε : ℝ}
    {G₀ : Graph} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hDeliver : ∀ hist, deliverDeletionBatch n m s.G (S hist) =
      deliver n m 0 true s.G (S hist)) :
    batchOnlineStep P n m T ε G₀ S ω s = onlineStep P n m 0 T ε G₀ true S ω s := by
  have hReject : deliver n m 0 true s.G ([], []) = none := by simp [deliver]
  by_cases hStop : s.done = true ∨ s.machine.halted = true
  · simp [batchOnlineStep, onlineStep, hStop]
  · cases hInst : P[s.machine.pc]? with
    | none => simp [batchOnlineStep, onlineStep, hStop, hInst]
    | some inst =>
      cases inst <;> try simp [batchOnlineStep, onlineStep, hStop, hInst]
      by_cases hLast : T ≤ s.outputs.length
      · simp [hLast, not_lt_of_ge hLast]
      · have hDone : s.done = false := by
          cases hd : s.done
          · rfl
          · exact False.elim (hStop (Or.inl hd))
        simp [hLast, hReject, hDeliver, Nat.lt_of_not_ge hLast]
        split <;> rename_i heq <;> simp [heq, hDone]

theorem pieceEditRecords_sum_of_decode {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits) :
    (edits.map pieceEditRecords).sum = rows.length := by
  induction fuel generalizing rows edits with
  | zero =>
    cases rows with
    | nil => simp [decodeEdits] at h; simp [h]
    | cons row rows => simp [decodeEdits] at h
  | succ fuel ih =>
    cases rows with
    | nil => simp [decodeEdits] at h; simp [h]
    | cons row rows =>
      rcases row with ⟨tag, key, aux, weight⟩
      rcases tag with _ | _ | _ | tag
      · cases hRest : decodeEdits fuel rows with
        | none => simp [decodeEdits, hRest] at h
        | some rest =>
          have heq : PieceEdit.remove key :: rest = edits := by simpa [decodeEdits, hRest] using h
          subst edits
          simp only [List.map_cons, List.sum_cons, pieceEditRecords, List.length_cons, ih hRest]
          omega
      · cases hRest : decodeEdits fuel rows with
        | none => simp [decodeEdits, hRest] at h
        | some rest =>
          have heq : PieceEdit.eraseEdge key aux :: rest = edits := by
            simpa [decodeEdits, hRest] using h
          subst edits
          simp only [List.map_cons, List.sum_cons, pieceEditRecords, List.length_cons, ih hRest]
          omega
      · cases rows with
        | nil => simp [decodeEdits] at h
        | cons dims records =>
          by_cases hFits : dims.id + dims.u ≤ records.length
          · cases hRest : decodeEdits fuel (records.drop (dims.id + dims.u)) with
            | none => simp [decodeEdits, hFits, hRest] at h
            | some rest =>
              have heq : PieceEdit.create key ((records.take dims.id).map Edge.id)
                  (((records.drop dims.id).take dims.u).map (fun e => {e with weight := 1}))
                  :: rest = edits := by simpa [decodeEdits, hFits, hRest] using h
              subst edits
              simp only [List.map_cons, List.sum_cons, pieceEditRecords, List.length_cons,
                List.length_map, List.length_take, List.length_drop, ih hRest]
              omega
          · simp [decodeEdits, hFits] at h
      · simp [decodeEdits] at h

end AdaptiveRefresh.Main.Reduction

open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem solution :
  (∀ (edits : List PieceEdit) (initial : List PieceBatch)
    (onlyBirths : ∀ edit ∈ edits, edit.isBirth)
    (noDeletions : ∀ b ∈ initial, b.erasedRev = []),
    ∀ b ∈ edits.foldl advancePieceBatches initial, b.erasedRev = []) ∧
  (∀ (batch : PieceBatch),
    batch.checkpoint.live.Sublist batch.start.live) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {pieces : List ExpanderPiece}
    (h : applyPieceEdits (batches.map PieceBatch.checkpoint) edits = some pieces),
    (edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint = pieces) ∧
  (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {batch : PieceBatch} (hb : batch ∈ edits.foldl advancePieceBatches batches),
    (∃ prev ∈ batches, batch.start = prev.start) ∨
      ∃ key parent edges, PieceEdit.create key parent edges ∈ edits ∧
        batch.start = newPiece key parent edges) ∧
  (∀ {C φ : ℝ} {n m : ℕ} {old : List ExpanderPiece}
    {frame : Snapshot} {rest : List Snapshot}
    (h : ValidDecompositionTrace C φ n m old (frame :: rest)),
    ∃ edits batches,
      decodeEdits frame.H.length frame.H = some edits ∧
      batches = edits.foldl advancePieceBatches (old.map initialPieceBatch) ∧
      ValidDecomposition C φ n m frame.G (batches.map PieceBatch.checkpoint) ∧
      ValidDecompositionTrace C φ n m (batches.map PieceBatch.checkpoint) rest) ∧
  (∀ (n m : ℕ) (G : Graph) (id : ℕ),
    deliverDeletionIDs n m G [id] = deliver n m 0 true G ([1, id], [])) ∧
  (∀ {n m : ℕ} {G H : Graph} {ids : List ℕ}
    (hG : ValidGraph n G) (h : deliverDeletionIDs n m G ids = some H),
    ValidGraph n H ∧ H.length + ids.length = G.length) ∧
  (∀ (n m : ℕ) (G : Graph) (id : ℕ),
    deliverDeletionBatch n m G ([1, id], []) = deliver n m 0 true G ([1, id], [])) ∧
  (∀ {P : OnlineProgram} {n m T : ℕ} {ε : ℝ}
    {G₀ : Graph} {S : Strategy} {ω : ℕ → ℝ} {s : InteractionState}
    (hDeliver : ∀ hist, deliverDeletionBatch n m s.G (S hist) =
      deliver n m 0 true s.G (S hist)),
    batchOnlineStep P n m T ε G₀ S ω s = onlineStep P n m 0 T ε G₀ true S ω s) ∧
  (∀ {fuel : ℕ} {rows : Graph} {edits : List PieceEdit}
    (h : decodeEdits fuel rows = some edits),
    (edits.map pieceEditRecords).sum = rows.length) :=
  ⟨@initialization_births_have_no_deletions,
    @PieceBatch.checkpoint_live_sublist,
    @checkpoints_of_grouped_edits,
    @grouped_edits_start,
    @grouped_decomposition_frame,
    @deliverDeletionIDs_singleton,
    @deliverDeletionIDs_length,
    @deliverDeletionBatch_singleton,
    @batchOnlineStep_eq_onlineStep,
    @pieceEditRecords_sum_of_decode⟩

#print axioms solution
