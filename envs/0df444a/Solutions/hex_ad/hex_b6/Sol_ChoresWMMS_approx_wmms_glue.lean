-- Prove2me | solution 1 for ChoresWMMS.approx_wmms_glue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:15:13.618586+00:00
-- url     : https://prove2.me/submissions/1ae0648f-339b-4a47-8b20-2573c6faf9f2

import Theorems.hex_f3.hex_ff.Thm_ChoresWMMS_wmms_split_bounds

open ChoresWMMS Finset

theorem solution {N M M' : Type} [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M]
    [DecidableEq M] [Fintype M'] [DecidableEq M'] (I : ChoresWMMS.Instance N (M ⊕ M'))
    (hpos : ∀ j, 0 < I.w j) (hnn : ∀ i e, 0 ≤ I.v i e) (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (A1 : M → N) (A2 : M' → N)
    (h1 : IsApproxWMMS (⟨I.w, fun k e => I.v k (Sum.inl e)⟩ : ChoresWMMS.Instance N M) α A1)
    (h2 : IsApproxWMMS (⟨I.w, fun k e => I.v k (Sum.inr e)⟩ : ChoresWMMS.Instance N M') β A2) :
    IsApproxWMMS I (α + β) (Sum.elim A1 A2) := by
  intro i
  set I1 : ChoresWMMS.Instance N M := ⟨I.w, fun k e => I.v k (Sum.inl e)⟩ with hI1
  set I2 : ChoresWMMS.Instance N M' := ⟨I.w, fun k e => I.v k (Sum.inr e)⟩ with hI2
  have hb := (wmms_split_bounds I hpos i (hnn i)).1
  have hW1 : WMMS I1 i ≤ WMMS I i := le_trans (le_max_left _ _) hb
  have hW2 : WMMS I2 i ≤ WMMS I i := le_trans (le_max_right _ _) hb
  have hcost : I.cost i (bundle (Sum.elim A1 A2) i) =
      I1.cost i (bundle A1 i) + I2.cost i (bundle A2 i) := by
    unfold Instance.cost bundle
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_sum_type]
    rfl
  rw [hcost]
  calc I1.cost i (bundle A1 i) + I2.cost i (bundle A2 i) ≤ α * WMMS I1 i + β * WMMS I2 i :=
        add_le_add (h1 i) (h2 i)
    _ ≤ α * WMMS I i + β * WMMS I i :=
        add_le_add (mul_le_mul_of_nonneg_left hW1 hα) (mul_le_mul_of_nonneg_left hW2 hβ)
    _ = (α + β) * WMMS I i := by ring
