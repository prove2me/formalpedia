-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx4.mc_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:04:59.584424+00:00
-- url     : https://prove2.me/submissions/9857b3c0-eadb-4ef7-b3f8-9c1dd87321b3

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_1b.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveDensityModerateGrowth
import Theorems.hex_9c.hex_3b.Thm_Formalism_FourierDecayAlt_P_JCx4_mc_fderiv_conv
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le
import Theorems.hex_4b.hex_d6.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sub
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_fd.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_of_le
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_02.hex_c4.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_sub
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_sub
import Theorems.hex_ea.hex_4b.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_sub
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_b8.hex_10.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sub
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_a1.hex_dc.Thm_PI_UnitaryCorollaryDerivatives_LatticeLocalGlobalTheory_Good_sub
import Theorems.hex_31.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx4
open MeasureTheory
open scoped Convolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]
namespace Formalism.FourierDecayAlt.P.JCx4
theorem _root_.solution (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (h : V → F),
    ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) h → HasCompactSupport h → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      ∀ φ : ContDiffBump (0 : V), φ.rOut < δ → ∀ x,
        ‖iteratedFDeriv ℝ n (fun x =>
          (φ.normed (Measure.addHaar : Measure V) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) x
            - h x) x‖ ≤ η := by
  induction n with
  | zero =>
    intro F _ _ _ h hh hc η hη
    have huc : UniformContinuous h := hc.uniformContinuous_of_continuous hh.continuous
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.1 huc η hη
    refine ⟨δ, hδ, fun φ hφ x => ?_⟩
    rw [norm_iteratedFDeriv_zero, ← dist_eq_norm]
    refine dist_convolution_le (μ := (Measure.addHaar : Measure V)) hη.le
      (φ.support_normed_eq (μ := Measure.addHaar)).subset (φ.nonneg_normed) φ.integral_normed
      hh.continuous.aestronglyMeasurable fun x' hx' => ?_
    refine (hδ' ?_).le
    rw [Metric.mem_ball] at hx'
    exact hx'.trans hφ
  | succ n ih =>
    intro F _ _ _ h hh hc η hη
    have hh1 : ContDiff ℝ 1 h := hh.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    have hfd : ContDiff ℝ ((n : ℕ∞) : WithTop ℕ∞) (fderiv ℝ h) :=
      hh.fderiv_right (by push_cast; exact le_rfl)
    obtain ⟨δ, hδ, hδ'⟩ := ih (V →L[ℝ] F) (fderiv ℝ h) hfd (hc.fderiv ℝ) η hη
    refine ⟨δ, hδ, fun φ hφ x => ?_⟩
    set ρ := φ.normed (Measure.addHaar : Measure V) with hρ
    have hρc : Continuous ρ := φ.continuous_normed
    have hdy : Differentiable ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) := fun x =>
      (hc.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) (μ := Measure.addHaar)
        hρc.locallyIntegrable hh1 x).differentiableAt
    have hdh : Differentiable ℝ h := hh1.differentiable one_ne_zero
    have e : fderiv ℝ (fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) x - h x) =
        fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] (fderiv ℝ h)) x - fderiv ℝ h x := by
      funext y
      have hd : HasFDerivAt (fun x => (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) x - h x)
          (fderiv ℝ (ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (Measure.addHaar : Measure V)] h) y - fderiv ℝ h y) y :=
        (hdy y).hasFDerivAt.sub (hdh y).hasFDerivAt
      rw [hd.fderiv, mc_fderiv_conv ρ hρc h hh1 hc]
    rw [← norm_iteratedFDeriv_fderiv, e]
    exact hδ' φ hφ x
end Formalism.FourierDecayAlt.P.JCx4
