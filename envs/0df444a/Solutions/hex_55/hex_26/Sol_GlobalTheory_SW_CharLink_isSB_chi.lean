-- Prove2me | solution 1 for GlobalTheory.SW.CharLink.isSB_chi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:28:58.51401+00:00
-- url     : https://prove2.me/submissions/8bfe7fb5-fd63-4766-a598-67edc00a968f

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
import Theorems.hex_cc.hex_a9.Thm_GlobalTheory_SW_CharLink_isIntegral_iff_int
import Theorems.hex_8e.hex_76.Thm_GlobalTheory_SW_CharLink_exists_den
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
namespace GlobalTheory.SW.CharLink
theorem _root_.solution (a b : Fin n → Fin g → ℚ) : IsSB (chi a b) := by
  obtain ⟨R, hR, ha⟩ := exists_den a
  obtain ⟨S, hS, hb⟩ := exists_den b
  choose u hu using ha
  choose v hv using hb
  refine ⟨R * S, Nat.mul_pos hR hS, fun x hx k i => ?_, fun x y hy => ?_⟩
  · have h : ∀ k i, IsIntegral ℤ (x k i - a k i) := by
      by_contra h
      exact hx (if_neg h)
    obtain ⟨z, hz⟩ := (isIntegral_iff_int _).1 (h k i)
    refine (isIntegral_iff_int _).2 ⟨R * S * z + S * u k i, ?_⟩
    simp only [Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [hz, hu]
    ring
  · choose w hw using fun k i => (isIntegral_iff_int _).1 (hy k i)
    have h1 : (∀ k i, IsIntegral ℤ ((x + ((R * S : ℕ) : ℚ) • y) k i - a k i)) ↔
        ∀ k i, IsIntegral ℤ (x k i - a k i) := by
      refine forall₂_congr fun k i => ?_
      simp only [isIntegral_iff_int, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ← hw]
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨z - R * S * w k i, by push_cast at hz ⊢; linarith⟩
      · rintro ⟨z, hz⟩
        exact ⟨z + R * S * w k i, by push_cast; linarith⟩
    have h2 : ∑ k, (x + ((R * S : ℕ) : ℚ) • y) k ⬝ᵥ b k =
        ∑ k, x k ⬝ᵥ b k + ((∑ k, ∑ i, R * w k i * v k i : ℤ) : ℚ) := by
      push_cast
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, ← Finset.sum_add_distrib, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, hw, hv]
      exact Finset.sum_congr rfl fun i _ => by ring
    unfold chi
    rw [if_congr h1 rfl rfl, h2, Rat.cast_add, mul_add, Complex.exp_add, Rat.cast_intCast,
      mul_comm (2 * π * I) ((_ : ℤ) : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
end GlobalTheory.SW.CharLink
