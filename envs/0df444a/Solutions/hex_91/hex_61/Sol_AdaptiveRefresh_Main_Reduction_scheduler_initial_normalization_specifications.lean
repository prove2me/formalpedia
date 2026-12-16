-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.scheduler_initial_normalization_specifications
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-16T11:15:25.934237+00:00
-- url     : https://prove2.me/submissions/95bcbce2-88b5-4824-b3a7-a20042029b79

import Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
import Theorems.hex_5f.hex_4d.Thm_AdaptiveRefresh_Main_Reduction_piece_batch_specifications

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 850000

namespace AdaptiveRefresh.Main.Reduction

open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization
open private eraseFromPiece from Definitions.hex_94.hex_20.Def_AdaptiveRefresh_Main_Reduction_PieceBatches

private theorem normalizationImported_groupedEdits : (∀ {batches : List PieceBatch} {edits : List PieceEdit}
    {pieces : List ExpanderPiece}
    (h : applyPieceEdits (batches.map PieceBatch.checkpoint) edits = some pieces),
    (edits.foldl advancePieceBatches batches).map PieceBatch.checkpoint = pieces) :=
  piece_batch_specifications.2.2.1

@[simp] private theorem checkpoint_fold_key (ids : List ℕ) (p : ExpanderPiece) :
    (ids.foldr (fun id p => eraseFromPiece p id) p).key = p.key := by
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

@[simp] private theorem PieceBatch.initialCheckpointKey (batch : PieceBatch) :
    batch.checkpoint.key = batch.start.key :=
  checkpoint_fold_key batch.erasedRev batch.start

private theorem checkpoint_parent (batch : PieceBatch) :
    batch.checkpoint.parent = batch.start.parent := by
  rcases batch with ⟨start, ids⟩
  induction ids with
  | nil => rfl
  | cons id ids ih => exact ih

private theorem PieceBatch.checkpoint_live_filter (b : PieceBatch) :
    b.checkpoint.live = b.start.live.filter (fun e => !b.erasedRev.contains e.id) := by
  rcases b with ⟨start,ids⟩
  induction ids with
  | nil => simp [PieceBatch.checkpoint]
  | cons id ids ih =>
    change (eraseFromPiece (PieceBatch.checkpoint ⟨start,ids⟩) id).live = _
    rw [eraseFromPiece,ih,List.filter_filter]
    change start.live.filter (fun e => e.id != id && !ids.contains e.id) =
      start.live.filter (fun e => !(id::ids).contains e.id)
    congr 1
    funext e
    simp only [List.contains_cons,Bool.not_or]
    have comm : (e.id == id) = (id == e.id) := by
      by_cases eq : e.id = id
      · simp [eq]
      · simp [eq,Ne.symm eq]
    simp only [bne,comm,Bool.and_comm]

private theorem checkpoint_advance {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next) :
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next := by
  have one : applyPieceEdits (batches.map PieceBatch.checkpoint) [edit] = some next := by
    simp [applyPieceEdits, h]
  simpa only [List.foldl_cons, List.foldl_nil] using normalizationImported_groupedEdits one

private theorem InitialReportBook.erase_stamp {s : InitialReportBook} {key id : ℕ}
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) (.eraseEdge key id) = some next) :
    ∃ stamp, s.directory key = some stamp := by
  cases found : (s.recover.map PieceBatch.checkpoint).find? (fun p => p.key == key) with
  | none => simp [applyPieceEdit,found] at valid
  | some piece =>
    have keyEq : piece.key = key := by simpa using List.find?_some found
    have listed := List.mem_of_find?_eq_some found
    obtain ⟨batch,hb,rfl⟩ := List.mem_map.mp listed
    obtain ⟨birth,_,entry⟩ := List.mem_filterMap.mp hb
    by_cases present : s.directory birth.piece.key = some birth.stamp
    · have same : (⟨birth.piece,s.erased birth.stamp⟩ : PieceBatch) = batch := by
        simpa [present] using entry
      rw [← same,PieceBatch.initialCheckpointKey] at keyEq
      exact ⟨birth.stamp,by rwa [← keyEq]⟩
    · simp [present] at entry

private theorem InitialReportBook.positive_stamps (edits : List PieceEdit) :
    let book : InitialReportBook := edits.foldl InitialReportBook.step {}
    0 < book.next ∧ ∀ key stamp, book.directory key = some stamp → 0 < stamp := by
  have preserved (s : InitialReportBook) (edit : PieceEdit) (next : 0 < s.next)
      (good : ∀ key stamp, s.directory key = some stamp → 0 < stamp) :
      0 < (s.step edit).next ∧
        ∀ key stamp, (s.step edit).directory key = some stamp → 0 < stamp := by
    cases edit with
    | eraseEdge key id =>
      cases found : s.directory key <;> simpa only [InitialReportBook.step,found] using And.intro next good
    | remove key =>
      refine ⟨next,?_⟩
      intro other stamp entry
      by_cases eq : other = key
      · simp [InitialReportBook.step,eq] at entry
      · exact good other stamp (by simpa [InitialReportBook.step,eq] using entry)
    | create key parents edges =>
      refine ⟨by simp [InitialReportBook.step],?_⟩
      intro other stamp entry
      by_cases eq : other = key
      · have assigned : s.next = stamp := by simpa [InitialReportBook.step,eq] using entry
        exact assigned ▸ next
      · exact good other stamp (by simpa [InitialReportBook.step,eq] using entry)
  let book : InitialReportBook := {}
  have run (s : InitialReportBook) (next : 0 < s.next)
      (good : ∀ key stamp, s.directory key = some stamp → 0 < stamp) :
      0 < (edits.foldl InitialReportBook.step s).next ∧
        ∀ key stamp, (edits.foldl InitialReportBook.step s).directory key = some stamp → 0 < stamp := by
    induction edits generalizing s with
    | nil => exact ⟨next,good⟩
    | cons edit rest ih =>
      have now := preserved s edit next good
      exact ih (s.step edit) now.1 now.2
  exact run book (by decide) (by simp [book])

private theorem InitialReportBook.step_bounds {s : InitialReportBook}
    (h : s.inBounds) (edit : PieceEdit) : (s.step edit).inBounds := by
  obtain ⟨births,directory,erased,unique⟩ := h
  cases edit with
  | remove key =>
    have retained (q stamp : ℕ)
        (eq : (s.step (.remove key)).directory q = some stamp) : s.directory q = some stamp := by
      by_cases same : q = key
      · simp [InitialReportBook.step,same] at eq
      · simpa [InitialReportBook.step,Function.update_of_ne same] using eq
    exact ⟨births,(fun q stamp eq => directory q stamp (retained q stamp eq)),erased,
      fun a b stamp aEq bEq => unique a b stamp (retained a stamp aEq) (retained b stamp bEq)⟩
  | eraseEdge key id =>
    cases hkey : s.directory key with
    | none => simpa [InitialReportBook.step,hkey] using (show s.inBounds from ⟨births,directory,erased,unique⟩)
    | some stamp =>
      simp only [InitialReportBook.step,hkey]
      refine ⟨births,directory,?_,unique⟩
      intro i hi
      change s.next ≤ i at hi
      have old := directory key stamp hkey
      exact (Function.update_of_ne (show i ≠ stamp by omega) _ _).trans (erased i hi)
  | create key parents edges =>
    refine ⟨?_,?_,?_,?_⟩
    · intro b member
      rcases List.mem_cons.mp member with rfl | hb
      · exact Nat.lt_succ_self _
      · exact (births b hb).trans (Nat.lt_succ_self _)
    · intro q stamp eq
      by_cases same : q = key
      · have eq' : s.next = stamp := by simpa [InitialReportBook.step,same] using eq
        simp [InitialReportBook.step,← eq']
      · exact (directory q stamp (by simpa [InitialReportBook.step,Function.update_of_ne same] using eq)).trans
          (Nat.lt_succ_self _)
    · intro i hi
      exact erased i (by change s.next+1 ≤ i at hi; omega)
    · intro a b stamp aEq bEq
      simp only [InitialReportBook.step] at aEq bEq
      by_cases ha : a = key <;> by_cases hb : b = key
      · exact ha.trans hb.symm
      · subst a
        simp only [Function.update_self,Option.some.injEq] at aEq
        rw [Function.update_of_ne hb] at bEq
        have old := directory b stamp bEq
        omega
      · subst b
        simp only [Function.update_self,Option.some.injEq] at bEq
        rw [Function.update_of_ne ha] at aEq
        have old := directory a stamp aEq
        omega
      · exact unique a b stamp (by simpa only [Function.update_of_ne ha] using aEq)
          (by simpa only [Function.update_of_ne hb] using bEq)

private theorem InitialReportBook.recover_step {s : InitialReportBook} {edit : PieceEdit} {next : List ExpanderPiece}
    (bounds : s.inBounds)
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) edit = some next) :
    (s.step edit).recover = advancePieceBatches s.recover edit := by
  have mapPiece (b : InitialBirth) (hb : s.directory b.piece.key = some b.stamp) :
      b ∈ s.births → (⟨b.piece,s.erased b.stamp⟩ : PieceBatch) ∈ s.recover := by
    intro member
    exact List.mem_filterMap.mpr ⟨b,member,by simp [hb]⟩
  have perBirth (births : List InitialBirth) (known : ∀ b ∈ births, b.stamp < s.next)
      (absent : ∀ key parents edges, edit = .create key parents edges →
        ∀ b ∈ births, b.piece.key = key → s.directory key ≠ some b.stamp) :
      ({s.step edit with births := births}).recover =
        match edit with
        | .create _ _ _ => ({s with births := births}).recover
        | _ => advancePieceBatches ({s with births := births}).recover edit := by
    induction births with
    | nil => cases edit <;> rfl
    | cons b tail ih =>
      have rest := ih (fun p hp => known p (List.mem_cons_of_mem _ hp))
        (fun key ps es eq p hp => absent key ps es eq p (List.mem_cons_of_mem _ hp))
      cases edit with
      | create key parents edges =>
        by_cases same : b.piece.key = key
        · have previous := absent key parents edges rfl b (by simp) same
          have fresh : b.stamp ≠ s.next := Nat.ne_of_lt (known b (by simp))
          simpa [InitialReportBook.step,InitialReportBook.recover,same,previous,Ne.symm fresh] using rest
        · by_cases live : s.directory b.piece.key = some b.stamp <;>
            simp [InitialReportBook.step,InitialReportBook.recover,same,Function.update_of_ne same,live] at rest ⊢ <;>
            simp [rest]
      | remove key =>
        by_cases same : b.piece.key = key
        · subst key
          by_cases active : s.directory b.piece.key = some b.stamp <;>
            simp [InitialReportBook.step,InitialReportBook.recover,advancePieceBatches,List.filterMap_cons,active] at rest ⊢ <;>
            exact rest
        · by_cases active : s.directory b.piece.key = some b.stamp <;>
            simp [InitialReportBook.step,InitialReportBook.recover,advancePieceBatches,List.filterMap_cons,
              same,active,Function.update_of_ne same] at rest ⊢ <;>
            rw [rest]
      | eraseEdge key id =>
        cases found : s.directory key with
        | none =>
          by_cases same : b.piece.key = key
          · subst key
            simpa [InitialReportBook.step,InitialReportBook.recover,List.filterMap_cons,advancePieceBatches,found] using rest
          · by_cases active : s.directory b.piece.key = some b.stamp <;>
              simp [InitialReportBook.step,InitialReportBook.recover,List.filterMap_cons,advancePieceBatches,found,same,active] at rest ⊢ <;>
              rw [← rest]
        | some stamp =>
          by_cases active : s.directory b.piece.key = some b.stamp
          · by_cases same : b.piece.key = key
            · have stampEq : b.stamp = stamp := by rw [same,found] at active; exact (Option.some.inj active).symm
              simp [InitialReportBook.step,InitialReportBook.recover,advancePieceBatches,found,same,stampEq] at rest ⊢
              rw [rest]
            · -- Distinct active keys have distinct stamps in the scan.
              have stampEq : b.stamp ≠ stamp := fun eq =>
                same (bounds.2.2.2 b.piece.key key stamp (eq ▸ active) found)
              simp [InitialReportBook.step,InitialReportBook.recover,advancePieceBatches,found,active,same,
                Function.update_of_ne stampEq] at rest ⊢
              rw [rest]
          · simpa [InitialReportBook.step,InitialReportBook.recover,advancePieceBatches,found,active] using rest
  have absent (key : ℕ) (parents : List ℕ) (edges : Graph)
      (isCreate : edit = .create key parents edges) (b : InitialBirth) (member : b ∈ s.births)
      (same : b.piece.key = key) : s.directory key ≠ some b.stamp := by
    intro active
    have candidate := mapPiece b (by simpa [same] using active) member
    have checkpoint : (⟨b.piece,s.erased b.stamp⟩ : PieceBatch).checkpoint ∈ s.recover.map PieceBatch.checkpoint :=
      List.mem_map.mpr ⟨_,candidate,rfl⟩
    have present : (s.recover.map PieceBatch.checkpoint).any (fun p => p.key == key) = true :=
      List.any_eq_true.mpr ⟨_,checkpoint,by simp [same]⟩
    simp [isCreate,applyPieceEdit,present] at valid
  have recover := perBirth s.births bounds.1 absent
  cases edit with
  | remove key => simpa [InitialReportBook.step] using recover
  | eraseEdge key id => cases h : s.directory key <;> simpa [InitialReportBook.step,h] using recover
  | create key parents edges =>
    have prior : ({s.step (.create key parents edges) with births := s.births}).recover = s.recover := recover
    simp only [InitialReportBook.step,InitialReportBook.recover] at prior
    simp [InitialReportBook.step,InitialReportBook.recover,List.filterMap_cons,advancePieceBatches,initialPieceBatch,newPiece,
      bounds.2.2.1 s.next le_rfl,prior]

private theorem InitialReportBook.recover_all (edits : List PieceEdit) (s : InitialReportBook)
    (bounds : s.inBounds) {final : List ExpanderPiece}
    (valid : applyPieceEdits (s.recover.map PieceBatch.checkpoint) edits = some final) :
    (edits.foldl InitialReportBook.step s).recover = edits.foldl advancePieceBatches s.recover := by
  induction edits generalizing s with
  | nil => rfl
  | cons edit rest ih =>
    simp only [applyPieceEdits] at valid
    cases first : applyPieceEdit (s.recover.map PieceBatch.checkpoint) edit with
    | none => simp [first] at valid
    | some next =>
      have nextValid : applyPieceEdits next rest = some final := by simpa [first] using valid
      have recovered := InitialReportBook.recover_step bounds first
      have grouped := checkpoint_advance first
      simp only [List.foldl_cons]
      rw [ih (s.step edit) (InitialReportBook.step_bounds bounds edit)
        (by simpa only [recovered,grouped] using nextValid),recovered]

private theorem normalizedInitialEdits_correct {edits : List PieceEdit} {final : List ExpanderPiece}
    (valid : applyPieceEdits [] edits = some final) :
    normalizedInitialEdits edits = initialSamplerEdits (edits.foldl advancePieceBatches []) := by
  let initial : InitialReportBook := {}
  have bounds : initial.inBounds := by simp [initial,InitialReportBook.inBounds]
  have replay := InitialReportBook.recover_all edits initial bounds valid
  exact congrArg initialSamplerEdits replay

private theorem InitialReportBook.births_fold (edits : List PieceEdit) (s : InitialReportBook) :
    (edits.foldl InitialReportBook.step s).births = (initialBirthsFrom s.next edits).reverse++s.births := by
  induction edits generalizing s with
  | nil => rfl
  | cons edit rest ih =>
    rw [List.foldl_cons,ih]
    cases edit with
    | remove key => simp [InitialReportBook.step,initialBirthsFrom]
    | eraseEdge key id => cases found : s.directory key <;> simp [InitialReportBook.step,initialBirthsFrom,found]
    | create key parents edges =>
      simp [InitialReportBook.step,initialBirthsFrom,List.reverse_cons,List.append_assoc]

private theorem InitialReportBook.emitBirths_correct (edits : List PieceEdit) :
    let book := edits.foldl InitialReportBook.step {}
    (initialBirthsFrom 1 edits).filterMap book.emitBirth = normalizedInitialEdits edits := by
  let initial : InitialReportBook := {}
  let book := edits.foldl InitialReportBook.step initial
  have births : book.births = (initialBirthsFrom 1 edits).reverse := by
    simpa [book,initial] using InitialReportBook.births_fold edits initial
  have decode (b : InitialBirth) :
      (if book.directory b.piece.key = some b.stamp then some (⟨b.piece,book.erased b.stamp⟩ : PieceBatch) else none).map
          (fun batch => PieceEdit.create batch.checkpoint.key batch.checkpoint.parent batch.checkpoint.live) =
        book.emitBirth b := by
    by_cases active : book.directory b.piece.key = some b.stamp
    · simp only [active,if_true,Option.map_some,InitialReportBook.emitBirth,
        PieceBatch.initialCheckpointKey,PieceBatch.checkpoint_live_filter]
      rw [checkpoint_parent]
    · simp [active,InitialReportBook.emitBirth]
  change _ = initialSamplerEdits book.recover
  simp only [initialSamplerEdits,InitialReportBook.recover,births,← List.filterMap_reverse,List.reverse_reverse,
    List.map_filterMap,Function.comp_def]
  exact (List.filterMap_congr (fun b _ => decode b)).symm

end AdaptiveRefresh.Main.Reduction

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction
open private initialBirthsFrom from Definitions.hex_6d.hex_89.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialNormalization

theorem solution :
  (∀ {batches : List PieceBatch} {edit : PieceEdit} {next : List ExpanderPiece}
    (h : applyPieceEdit (batches.map PieceBatch.checkpoint) edit = some next),
    (advancePieceBatches batches edit).map PieceBatch.checkpoint = next) ∧
  (∀ {s : InitialReportBook} {key id : ℕ}
    {next : List ExpanderPiece}
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) (.eraseEdge key id) = some next),
    ∃ stamp, s.directory key = some stamp) ∧
  (∀ (edits : List PieceEdit),
    let book : InitialReportBook := edits.foldl InitialReportBook.step {}
    0 < book.next ∧ ∀ key stamp, book.directory key = some stamp → 0 < stamp) ∧
  (∀ {s : InitialReportBook}
    (h : s.inBounds) (edit : PieceEdit),
    (s.step edit).inBounds) ∧
  (∀ {s : InitialReportBook} {edit : PieceEdit} {next : List ExpanderPiece}
    (bounds : s.inBounds)
    (valid : applyPieceEdit (s.recover.map PieceBatch.checkpoint) edit = some next),
    (s.step edit).recover = advancePieceBatches s.recover edit) ∧
  (∀ {edits : List PieceEdit} {final : List ExpanderPiece}
    (valid : applyPieceEdits [] edits = some final),
    normalizedInitialEdits edits = initialSamplerEdits (edits.foldl advancePieceBatches [])) ∧
  (∀ (edits : List PieceEdit),
    let book := edits.foldl InitialReportBook.step {}
    (initialBirthsFrom 1 edits).filterMap book.emitBirth = normalizedInitialEdits edits) :=
  ⟨@checkpoint_advance, @InitialReportBook.erase_stamp, @InitialReportBook.positive_stamps, @InitialReportBook.step_bounds, @InitialReportBook.recover_step, @normalizedInitialEdits_correct, @InitialReportBook.emitBirths_correct⟩

#print axioms solution
