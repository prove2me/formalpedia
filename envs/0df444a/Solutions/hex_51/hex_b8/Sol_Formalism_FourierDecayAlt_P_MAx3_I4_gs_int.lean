-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.gs_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:44:57.602705+00:00
-- url     : https://prove2.me/submissions/0b8591cf-d109-41e2-8f51-0857a5a94db0

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_47.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_Wq_pos
import Theorems.hex_b0.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx3_dwW_meas
import Theorems.hex_46.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_conj_rep
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_78.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_normal_form_two_bounded
import Theorems.hex_01.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_comp_le
import Theorems.hex_73.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_memLp_listsum
import Theorems.hex_ea.hex_91.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_gs_meas
import Theorems.hex_51.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_th_meas
import Theorems.hex_b8.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_hat_product_square_integrable
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {j : M.Ty P → SmQ P.r P.TT}
  {lam : Fin (P.k + 2 * P.r + 1) → ℝ} {α β Lb : ℝ} {Ntot : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution (hH : Hyps P l L j lam α β Lb Ntot) (w : List ℝ) (hl : w.length < Ntot) (ε : ℝ) (hε : 0 < ε)
    (Y s : ℝ) : Integrable (fun ω => LE.th ε (4 * Ntot) (Gq P ω) *
      LE.sq (baseQ P) (dwW P l (Y :: w)) (LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s) ω)
      (mu0 P.r P.TT) := by
  have hOK := hH.1.1
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hL := hH.1.2.2.2.1
  have hLaw := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTTp.le
  have hD := hH.2.1
  obtain ⟨𝒵, h𝒵, hrep⟩ := conj_rep hL hLaw hTTp.le l j w Y s
  choose C T hC hT hb using fun e => normal_form_two_bounded hTTp hL hLaw j (h𝒵 e)
  have hσ : ((w.length + 1 : ℕ) : ℝ) ≤ 4 * (Ntot : ℝ) := by
    have : w.length + 1 ≤ Ntot := by omega
    have h2 : ((w.length + 1 : ℕ) : ℝ) ≤ Ntot := by exact_mod_cast this
    nlinarith [(Nat.cast_nonneg Ntot : (0 : ℝ) ≤ Ntot)]
  let F : Ix (Fin (w.length + 1)) → Qp P.r P.TT → ℝ :=
    fun e q => ((T e).map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖).sum
  have hF2 : ∀ e, Integrable (fun q => F e q ^ 2) (mu0 P.r P.TT) := fun e =>
    (memLp_listsum (T e) _ fun t ht => hat_product_square_integrable hD t.1 (by rw [(hT e t ht).1]; omega) (hT e t ht).2 t.2).integrable_sq
  let n := w.length + 1
  let cc : Iota P n → ℝ := fun a => |(cs (M.x0 P l (ixOf P n a).2) (M.qC P) (wordP (Y :: w)) (ixOf P n a).1).re|
  refine Integrable.mono' (g := fun q => ∑ a : Iota P n, cc a * (ε⁻¹) ^ n * (C (ixOf P n a).1 * F (ixOf P n a).1 q) ^ 2)
    ?_ ?_ ?_
  · refine integrable_finset_sum _ fun a _ => ?_
    have := (hF2 (ixOf P n a).1).const_mul (cc a * (ε⁻¹) ^ n * C (ixOf P n a).1 ^ 2)
    refine this.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only []; ring
  · refine (Measurable.mul (th_meas ε _) ?_).aestronglyMeasurable
    exact Finset.measurable_sum _ fun a _ => (MAx3.dwW_meas P l (Y :: w) a).mul
      ((gs_meas l L w Y s _ a).norm.pow_const 2)
  · refine Filter.Eventually.of_forall fun q => ?_
    have hth0 : 0 ≤ LE.th ε (4 * Ntot) (Gq P q) := by unfold LE.th; have := Gq_pos P q; positivity
    rw [Real.norm_eq_abs]
    unfold LE.sq
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have hz := hb (ixOf P n a).1 (ixOf P n a).2 q
    rw [← hrep q a] at hz
    have h1 := comp_le hTTp.le ε (4 * Ntot) n hε hσ
      (|(cs (M.x0 P l (ixOf P n a).2) (M.qC P) (wordP (Y :: w)) (ixOf P n a).1).re|)
      (LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q a) q
    rw [abs_abs] at h1
    have hDp : 0 ≤ ‖LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q a‖ * Dabs q ^ n :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (Dabs_pos hTTp.le q).le _)
    calc |LE.th ε (4 * Ntot) (Gq P q) * (dwW P l (Y :: w) q a *
          ‖LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q a‖ ^ 2)|
        = LE.th ε (4 * Ntot) (Gq P q) * (Wq P q ^ n * cc a) *
          ‖LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q a‖ ^ 2 := by
          rw [abs_mul, abs_of_nonneg hth0, abs_mul, abs_pow, abs_norm]
          simp only [dwW, cc, n, abs_mul, abs_pow, abs_of_pos (MAx3.Wq_pos P hTTp.le q), List.length_cons]
          ring
      _ ≤ cc a * (ε⁻¹) ^ n * (‖LE.conjS (baseQ P) (gL P l L w Y) (Xw P l L (ju P j) w) s q a‖ * Dabs q ^ n) ^ 2 := h1
      _ ≤ cc a * (ε⁻¹) ^ n * (C (ixOf P n a).1 * F (ixOf P n a).1 q) ^ 2 := by
          gcongr
end Formalism.FourierDecayAlt.P.MAx3.I4
