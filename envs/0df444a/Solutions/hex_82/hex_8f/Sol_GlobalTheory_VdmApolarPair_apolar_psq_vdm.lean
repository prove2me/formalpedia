-- Prove2me | solution 1 for GlobalTheory.VdmApolarPair.apolar_psq_vdm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:20:09.7348+00:00
-- url     : https://prove2.me/submissions/0fd5013f-c663-4766-921b-2f1aa84d2b2d

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_c3.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeLaplacianVanishesStatement
import Definitions.hex_07.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeSecondDerivative
import Theorems.hex_e9.hex_c6.Thm_GlobalTheory_VdmApolarPair_bb_diag
import Theorems.hex_04.hex_37.Thm_GlobalTheory_VdmApolarPair_bb_off
import Theorems.hex_43.hex_a7.Thm_GlobalTheory_VdmApolarPair_row_sum
import Theorems.hex_f9.hex_39.Thm_GlobalTheory_VdmApolarPair_trace_sum
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_cb.hex_ea.Thm_GlobalTheory_T_vandermonde_laplacian_vanishes
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.VdmApolarPair
open MvPolynomial
namespace GlobalTheory.VdmApolarPair
theorem _root_.solution : ∀ r : ℕ, ∃ κ : ℝ, ∀ a b : Fin r,
    apolar ((∑ i : Fin r, MvPolynomial.X (some i) ^ 2) *
      ∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (some i') - MvPolynomial.X (some i)) :
        MvPolynomial (Option (Fin r)) ℝ)
      (MvPolynomial.X (some a) * (MvPolynomial.X (some b) *
        ∏ i : Fin r, ∏ i' ∈ Finset.Ioi i, (MvPolynomial.X (some i') - MvPolynomial.X (some i)))) =
      κ * ((if a = b then (r : ℝ) + 1 else 0) - 1) := by
  intro r
  obtain ⟨hW1, hW2⟩ := GlobalTheory.T.vandermonde_laplacian_vanishes r
  have hW1' : ∑ a : Fin r, pderiv (some a) (vdm r) = 0 := hW1
  have hW2' : ∑ a : Fin r, pderiv (some a) (pderiv (some a) (vdm r)) = 0 := hW2
  refine ⟨2 * apolar (vdm r) (vdm r), fun a b => ?_⟩
  change bb r a b = _
  have hdiag : ∀ c : Fin r, bb r c c = 2 * (r : ℝ) * apolar (vdm r) (vdm r) := by
    intro c
    have ht := trace_sum r hW2'
    have hc : ∑ x : Fin r, bb r x x = (r : ℝ) * bb r c c := by
      rw [Finset.sum_congr rfl fun x _ => bb_diag r x c, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hr : (r : ℝ) ≠ 0 := by
      have := c.pos; exact_mod_cast this.ne'
    rw [hc] at ht
    apply mul_left_cancel₀ hr
    linear_combination ht
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl, hdiag]
    ring
  · rw [if_neg hab]
    have h2 : 2 ≤ r := by
      have := a.isLt; have := b.isLt
      have : a.val ≠ b.val := fun h => hab (Fin.ext h)
      omega
    have hrow := row_sum r hW1' b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), hdiag,
      Finset.sum_congr rfl fun x hx => bb_off r x b a b (Finset.ne_of_mem_erase hx) hab,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hrow
    have hr : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast h2
      linarith
    apply mul_left_cancel₀ hr
    linear_combination hrow
end GlobalTheory.VdmApolarPair
