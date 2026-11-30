-- Prove2me | solution 1 for PositivityTheory.KB.TwSMInt2.sHtB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:16:32.619474+00:00
-- url     : https://prove2.me/submissions/9bcb6b8d-dd72-404d-aebf-147d489a8080

import Definitions.hex_92.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_PrimalPlace
import Definitions.hex_a5.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_PrimalY
import Theorems.hex_0c.hex_f6.Thm_PositivityTheory_KB_TwSMInt2_primal_y
import Theorems.hex_c8.hex_6f.Thm_PositivityTheory_KB_TwSMInt2_dual_y
import Theorems.hex_84.hex_dd.Thm_PositivityTheory_KB_MomentRationality_Ht_exists_den
import Theorems.hex_17.hex_b3.Thm_PositivityTheory_KB_MomentRationality_Ht_lam_ge
import Theorems.hex_78.hex_ea.Thm_PositivityTheory_KB_MomentRationality_Ht_sub_le_sum_abs_consecutive_diff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2
open MomentRationality MomentRationality.Ht
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.TwSMInt2
theorem _root_.solution : SHtB := by
  intro L _ _ hL N hN c hrat M
  obtain ⟨g, z, hc⟩ := hrat
  classical
  obtain ⟨d, hd, hint⟩ := exists_den
    ((Finset.univ.image fun ij : Fin N × Fin N => gi g ij.1 ij.2) ∪
      (Finset.univ.image fun ij : Fin N × Fin N => ((g : Matrix (Fin N) (Fin N) L)ᵀ) ij.1 ij.2))
  have hdi : ∀ i j, IsIntegral ℤ ((d : L) * gi g i j) := fun i j =>
    hint _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  have hdg : ∀ i j, IsIntegral ℤ ((d : L) * ((g : Matrix (Fin N) (Fin N) L)ᵀ) i j) := fun i j =>
    hint _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
  set A1 := (M⁻¹) ^ 2 * (∑ w : InfinitePlace L, ‖z w‖ ^ 2 + 1)⁻¹ * ((d : ℝ) ^ 2)⁻¹ with hA1def
  set A2 := (M⁻¹) ^ 2 * (∑ w : InfinitePlace L, ‖z w‖⁻¹ ^ 2 + 1)⁻¹ * ((d : ℝ) ^ 2)⁻¹ with hA2def
  refine ⟨(A1 * A2)⁻¹, ?_⟩
  intro p hp s hs k hk
  haveI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨imax, himax⟩ := Finite.exists_max s
  obtain ⟨imin, himin⟩ := Finite.exists_min s
  have hM : M ≠ 0 := by
    rintro rfl
    obtain ⟨w0⟩ := (inferInstance : Nonempty (InfinitePlace L))
    have h1 := hp.2.2.2 ⟨0, hN⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ w0)] at h1
    · exact zero_ne_one h1
    · exact le_antisymm (hp.2.1 w0 _ _) (norm_nonneg _)
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hA1 : 0 < A1 := by positivity
  have hA2 : 0 < A2 := by positivity
  have h1 := lam_ge hN (fun y hy => primal_y hL hN hc hd hdi hp hs hk himax y hy)
  have h2 := lam_ge hN (fun y hy => dual_y hL hN hc hd hdg hp hs hk himin y hy)
  set e1 := Real.exp (-s imax) ^ 2
  set e2 := Real.exp (s imin) ^ 2
  set X := Real.exp (2 * (s imax - s imin))
  have he1 : 0 < e1 := by positivity
  have he2 : 0 < e2 := by positivity
  have hprod : e1 * e2 * X = 1 := by
    simp only [e1, e2, X, sq, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hX : X = (e1 * e2)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hprod)
  show (lam _ * lam _)⁻¹ ≤ _
  calc (lam _ * lam _)⁻¹ ≤ (A1 * e1 * (A2 * e2))⁻¹ := by
        apply inv_anti₀ (by positivity)
        exact mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = (A1 * A2)⁻¹ * X := by rw [hX]; ring
    _ ≤ (A1 * A2)⁻¹ * Real.exp (2 * W s) := by
        gcongr
        show Real.exp (2 * (s imax - s imin)) ≤ Real.exp (2 * W s)
        apply Real.exp_le_exp.mpr
        have hW := sub_le_sum_abs_consecutive_diff s imax imin
        unfold W
        linarith
end PositivityTheory.KB.TwSMInt2
