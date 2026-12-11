-- Prove2me | solution 1 for DynApproxIdx.Main.native_count_cells_by_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:19:52.460299+00:00
-- url     : https://prove2.me/submissions/1c1f750e-0033-4726-9efb-701e56c518ac

import Definitions.hex_9f.hex_2b.Def_DynApproxIdx_Main_NativeCellCountFrame

open DynApproxIdx.Main DynApproxIdx.Main.NativeCellCountFrame

theorem solution : NativeCellCountFrame.Spec := by
  refine ⟨?_,?_,?_,?_⟩
  · intro w m n A S same
    have sub : {a | a∈A ∧ n a ≠ 0} ⊆ {a | a∈A ∧ m a ≠ 0} ∪ (S : Set ℕ) := by
      intro a ⟨inA,nz⟩
      by_cases hS : a∈S
      · exact Or.inr hS
      · exact Or.inl ⟨inA,by rw [←same a hS];exact nz⟩
    calc cellsIn n A ≤ ({a | a∈A ∧ m a ≠ 0} ∪ (S : Set ℕ)).encard := Set.encard_le_encard sub
      _ ≤ {a | a∈A ∧ m a ≠ 0}.encard+(S : Set ℕ).encard := Set.encard_union_le _ _
      _ = cellsIn m A+(S.card : ℕ∞) := by rw [Set.encard_coe_eq_coe_finsetCard];rfl
  · intro w m A
    have split : {a | m a ≠ 0}={a | a∈A ∧ m a ≠ 0} ∪ {a | a∈Aᶜ ∧ m a ≠ 0} := by
      ext a;by_cases h : a∈A <;> simp [h]
    rw [split,Set.encard_union_eq]
    · rfl
    · rw [Set.disjoint_left];intro a ha hb;exact hb.1 ha.1
  · intro w m n A same
    unfold cellsIn
    congr 1
    ext a
    constructor
    · rintro ⟨h,nz⟩;exact ⟨h,by rw [←same a h];exact nz⟩
    · rintro ⟨h,nz⟩;exact ⟨h,by rw [same a h];exact nz⟩
  · intro w m A
    calc cellsIn m A ≤ (A : Set ℕ).encard := Set.encard_le_encard (fun a h=>h.1)
      _ = (A.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard A
