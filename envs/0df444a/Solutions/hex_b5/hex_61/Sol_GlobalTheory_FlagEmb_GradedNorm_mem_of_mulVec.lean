-- Prove2me | solution 1 for GlobalTheory.FlagEmb.GradedNorm.mem_of_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:20:24.474304+00:00
-- url     : https://prove2.me/submissions/2efa8f20-eec5-40f7-84b8-700b37a6451a

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsIntegralPivotDecomposition
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.GradedNorm
open Matrix
theorem _root_.solution {C : Type} [Field C] (W : ValuationSubring C) {m n : ℕ} (ι : Fin n → Fin m)
    (u : Matrix (Fin m) (Fin n) C) (huW : ∀ i j, u i j ∈ W)
    (hu0 : ∀ i j : Fin n, i < j → u (ι i) j = 0) (hu1 : ∀ i, u (ι i) i = 1) (y : Fin n → C)
    (hy : ∀ s, (u *ᵥ y) s ∈ W) (i : Fin n) : y i ∈ W := by
  classical
  suffices H : ∀ k : ℕ, ∀ i : Fin n, i.1 < k → y i ∈ W from H (i.1 + 1) i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    intro i hi
    have hsum : (u *ᵥ y) (ι i) = y i + ∑ j ∈ Finset.univ.erase i, u (ι i) j * y j := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hu1, _root_.one_mul]
    have hrest : ∑ j ∈ Finset.univ.erase i, u (ι i) j * y j ∈ W := by
      refine sum_mem fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · exact mul_mem (huW _ _) (ih j (by have := Fin.lt_def.1 hlt; omega))
      · simpa [hu0 i j hgt] using zero_mem W
    have := sub_mem (hy (ι i)) hrest
    rwa [hsum, add_sub_cancel_right] at this
