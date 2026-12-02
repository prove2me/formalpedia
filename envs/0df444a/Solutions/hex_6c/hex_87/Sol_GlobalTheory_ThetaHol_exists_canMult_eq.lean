-- Prove2me | solution 1 for GlobalTheory.ThetaHol.exists_canMult_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:12:23.583023+00:00
-- url     : https://prove2.me/submissions/ea6f0ac3-bfd1-4287-9f16-52c00d826e2e

import Mathlib
import Definitions.hex_bf.hex_99.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TorusAtData
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_03.hex_a8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ModerateCoefficientPositivity
import Definitions.hex_58.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormalisedThetaNormInvariant
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_b7.hex_79.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PeriodTorusConstantEqBase
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnimodularSymplecticCoordinatesAndLatticeRank
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_ff.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PointwiseNormCanonicalThetaEqSqThetaConstant
import Theorems.hex_98.hex_78.Thm_GlobalTheory_ThetaHol_canMult_add
import Theorems.hex_dc.hex_a4.Thm_GlobalTheory_CMLattice_embAll_apply
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CMLattice.embAll_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.I2
open GlobalTheory GlobalTheory.ThetaHol
open Matrix Complex MeasureTheory
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open GlobalTheory.ThFr GlobalTheory.CanTh
noncomputable section
variable {g : ℕ}
namespace GlobalTheory.ThetaHol
theorem _root_.solution (ε : (Fin g ⊕ Fin g → ℤ) → ℤ) (h1 : ∀ m, ε m = 1 ∨ ε m = -1)
    (hadd : ∀ m m', (ε (m + m') : ℂ) = ε m * ε m' * cexp (π * I * (omegaStd m m' : ℤ))) :
    ∃ a b : Fin g → ℝ, ∀ m, canMult a b (fun i => m (.inl i)) (fun i => m (.inr i)) = ε m := by
  let t : Fin g ⊕ Fin g → ℝ := fun j => if ε (Pi.single j 1) = 1 then 0 else 1 / 2
  refine ⟨fun i => t (.inl i), fun i => t (.inr i), ?_⟩
  set C : (Fin g ⊕ Fin g → ℤ) → ℂ := fun m => canMult (fun i => t (.inl i)) (fun i => t (.inr i))
    (fun i => m (.inl i)) (fun i => m (.inr i)) with hC
  have hCadd : ∀ m m', C (m + m') = C m * C m' * cexp (π * I * (omegaStd m m' : ℤ)) :=
    canMult_add _ _
  have hne : ∀ m, (ε m : ℂ) ≠ 0 := fun m => by rcases h1 m with h | h <;> simp [h]
  have hC0 : C 0 = 1 := by simp [hC, canMult, dotProduct]
  have h0 : (ε 0 : ℂ) = 1 := by
    have := hadd 0 0
    simp only [add_zero, omegaStd, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero,
      Int.cast_zero, Complex.exp_zero, mul_one] at this
    exact (mul_left_cancel₀ (hne 0) (this.symm.trans (mul_one _).symm))
  let S : AddSubgroup (Fin g ⊕ Fin g → ℤ) :=
    { carrier := {m | C m = ε m}
      add_mem' := fun {m m'} hm hm' => by
        rw [Set.mem_setOf_eq] at hm hm' ⊢
        rw [hCadd, hadd, hm, hm']
      zero_mem' := hC0.trans h0.symm
      neg_mem' := fun {m} hm => by
        rw [Set.mem_setOf_eq] at hm ⊢
        have e1 := hCadd m (-m)
        have e2 := hadd m (-m)
        rw [add_neg_cancel] at e1 e2
        rw [hC0, hm] at e1
        rw [h0] at e2
        exact mul_left_cancel₀ (hne m)
          (mul_right_cancel₀ (Complex.exp_ne_zero _) (e1.symm.trans e2)) }
  have hgen : ∀ j, Pi.single j 1 ∈ S := by
    intro j
    change C _ = _
    have e : C (Pi.single j 1) = cexp (2 * π * I * t j) ∨ C (Pi.single j 1) =
        cexp (-(2 * π * I * t j)) := by
      rcases j with j | j
      · left; simp [hC, canMult, dotProduct, Pi.single_apply]
      · right; simp [hC, canMult, dotProduct, Pi.single_apply]
    rcases h1 (Pi.single j 1) with h | h
    · have : t j = 0 := if_pos h
      rcases e with e | e <;> simp [e, this, h]
    · have : t j = 1 / 2 := if_neg (by rw [h]; decide)
      have e2 : 2 * π * I * (t j : ℂ) = π * I := by rw [this]; push_cast; ring
      rcases e with e | e <;> simp [e, e2, h, Complex.exp_neg]
  intro m
  have hm : m = ∑ j, m j • Pi.single j (1 : ℤ) := by
    funext j; simp [Pi.single_apply]
  have : m ∈ S := hm ▸ S.sum_mem fun j _ => S.zsmul_mem (hgen j) _
  exact this
end GlobalTheory.ThetaHol
