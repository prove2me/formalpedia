-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.cf_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:32:14.831182+00:00
-- url     : https://prove2.me/submissions/ec8a54f5-f4e7-4a90-a864-a752fc5ef982

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_6e.hex_9d.Thm_CompanionTheory_D_gk_FinalFormK_sum_sn
import Theorems.hex_e0.hex_0c.Thm_CompanionTheory_D_gk_FinalFormK_cf_eq
import Theorems.hex_7f.hex_7d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_sum
import Theorems.hex_2a.hex_13.Thm_CompanionTheory_D_gk_FinalFormK_nu_nonneg
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_99.hex_51.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_gN_ge_one
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_63.hex_22.Thm_P2M_CompanionTheory_D_Upq_Sm_dsigW_eq__320e841fce93
import Theorems.hex_dc.hex_bd.Thm_PI_PolynomialProperness_GN_gN_ge_one
import Theorems.hex_4f.hex_ff.Thm_PI_PolynomialProperness_GN_gN_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution {X : Obj k r} (hX : X.1.OK) {m : ℕ} (hD : Decay X.2 m) (hm : X.1.deg + (2 * r + k + 1) ^ 2 + 1 ≤ m)
    (c : X.1.ι) {w : X.2.R.H} (hw : w ∈ X.2.R.sm) :
    ∃ (C : ℝ) (Ws : List (List (Mx k r))), (∀ W ∈ Ws, LieWd k r W) ∧ ∀ (x : M X) (g : GM k r),
      ‖cf X c w x g‖ ≤ C * (Ws.map fun W => sn X W x).sum * B.gN g.mat ^ (-(((2 * r + k + 1) ^ 2 + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, Ws, hW, hb⟩ := hD
  obtain ⟨C', hC'⟩ := hX.growth
  refine ⟨|C'| * (|C| * nu X.2.R.σ Ws w), Ws, hW, fun x g => ?_⟩
  have hi : B.gN g.mat⁻¹ = B.gN g.mat := PI.PolynomialProperness.GN.gN_inv g.mem
  have h1 : 1 ≤ B.gN g.mat := PI.PolynomialProperness.GN.gN_ge_one g.mem
  set N := B.gN g.mat with hN
  have hN0 : 0 < N := one_pos.trans_le h1
  have hNi : B.gN (g⁻¹).mat = N := hi
  rw [cf_eq, sum_sn, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  have a1 := hC' _ (g⁻¹).mem c d
  have a2 := hb _ (x d).2 w hw _ (g⁻¹).mem
  simp only [dsigW_eq'] at a2
  change _ ≤ C * nu X.2.R.σ Ws (x d) * nu X.2.R.σ Ws w at a2
  rw [hNi] at a1 a2
  have n1 := nu_nonneg (σ := X.2.R.σ) Ws (x d : X.2.R.H)
  have n2 := nu_nonneg (σ := X.2.R.σ) Ws w
  rw [Real.rpow_neg hN0.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), norm_mul]
  have a3 : N ^ X.1.deg * N ^ ((2 * r + k + 1) ^ 2 + 1) ≤ N ^ m := by
    rw [← pow_add]; exact pow_le_pow_right₀ h1 (by omega)
  have a4 : ‖X.1.ρ (g⁻¹).mat c d‖ ≤ |C'| * N ^ X.1.deg :=
    a1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have a5 : N ^ m * ‖⟪w, X.2.R.σ (g⁻¹).mat (x d)⟫_ℂ‖ ≤ |C| * nu X.2.R.σ Ws w * nu X.2.R.σ Ws (x d) :=
    a2.trans (by rw [mul_right_comm]; gcongr; exact le_abs_self _)
  set q := ‖⟪w, X.2.R.σ (g⁻¹).mat (x d)⟫_ℂ‖
  have hq : 0 ≤ q := norm_nonneg _
  calc ‖X.1.ρ (g⁻¹).mat c d‖ * q * N ^ ((2 * r + k + 1) ^ 2 + 1)
      ≤ |C'| * N ^ X.1.deg * q * N ^ ((2 * r + k + 1) ^ 2 + 1) := by gcongr
    _ = |C'| * ((N ^ X.1.deg * N ^ ((2 * r + k + 1) ^ 2 + 1)) * q) := by ring
    _ ≤ |C'| * (N ^ m * q) := by gcongr
    _ ≤ |C'| * (|C| * nu X.2.R.σ Ws w * nu X.2.R.σ Ws (x d)) := by gcongr
    _ = _ := by ring
end CompanionTheory.D.gk.FinalFormK
