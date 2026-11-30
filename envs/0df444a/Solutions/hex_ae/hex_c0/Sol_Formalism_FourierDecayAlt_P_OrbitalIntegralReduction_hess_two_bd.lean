-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.OrbitalIntegralReduction.hess_two_bd
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:41:18.304304+00:00
-- url     : https://prove2.me/submissions/a501b171-86bc-4f26-8e32-a19ad207ede6

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_9d.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelNonzeroModulusDeterminantEq
import Definitions.hex_38.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstKernelExplicitFormula
import Definitions.hex_f7.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralLatticeRefinementIdentity
import Definitions.hex_81.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramKernelHermitian
import Definitions.hex_5e.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralReduction
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_a1.hex_37.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hess_two
import Theorems.hex_82.hex_29.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_sg_map
import Theorems.hex_59.hex_e7.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_sg_smul
import Theorems.hex_96.hex_a3.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_lift_map
import Theorems.hex_42.hex_f8.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_lift_hess
import Theorems.hex_78.hex_f1.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_lift_det
import Theorems.hex_59.hex_7c.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_lift_prod
import Theorems.hex_b3.hex_75.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_hs_inv_pow
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply



set_option autoImplicit false
noncomputable section
open Matrix Formalism.DoubleCosetMeasures Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Formalism.FourierDecayAlt.P.A5x5 Formalism.FourierDecayAlt.P.A5x8 Formalism.FourierDecayAlt.P.A6x8 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.OrbitalIntegralReduction
variable {A : Type} [CommRing A]
variable {K : Type} [CommRing K] {R : Subring K} {ϖ : Kˣ}
namespace Formalism.FourierDecayAlt.P.OrbitalIntegralReduction
theorem _root_.solution (hϖ : (ϖ : K) ∈ R) {n a : ℕ} {t : K} (M : Matrix (Fin n) (Fin n) K)
    (h : IsHess t M) (ht : Bd R ϖ a t) (hM : ∀ i j, Bd R ϖ a (M i j)) :
    ∃ r, Bd R ϖ (n * a) r ∧ M.det = ∏ i, M i i - t * sg M + t ^ 2 * r := by
  obtain ⟨r, hr⟩ := hess_two (hs_lift M hM) (hs_lift_hess M h ht hM)
  have hs : ((sg (hs_lift M hM) : R) : K) = sg ((ϖ : K) ^ a • M) := by
    have := hs_sg_map R.subtype (hs_lift M hM)
    rw [hs_lift_map] at this
    exact this
  have hsm := hs_sg_smul ((ϖ : K) ^ a) M
  have hr' : ((ϖ : K) ^ a) ^ n * M.det =
      ((ϖ : K) ^ a) ^ n * ∏ i, M i i - (ϖ : K) ^ a * t * sg ((ϖ : K) ^ a • M) +
        ((ϖ : K) ^ a * t) ^ 2 * (r : K) := by
    have := congrArg (fun x : R => (x : K)) hr
    simp only [Subring.coe_add, Subring.coe_mul, AddSubgroupClass.coe_sub, Subring.coe_pow] at this
    rw [hs_lift_det, hs_lift_prod, hs] at this
    exact this
  have hi := hs_inv_pow (ϖ := ϖ) a n
  refine ⟨(((ϖ⁻¹ : Kˣ) : K) ^ a) ^ n * (((ϖ : K) ^ a) ^ 2 * (r : K)), ?_, ?_⟩
  · have : (ϖ : K) ^ (n * a) * ((((ϖ⁻¹ : Kˣ) : K) ^ a) ^ n * (((ϖ : K) ^ a) ^ 2 * (r : K))) =
        ((ϖ : K) ^ a) ^ 2 * (r : K) := by
      rw [mul_comm n a, pow_mul]
      linear_combination (((ϖ : K) ^ a) ^ 2 * (r : K)) * hi
    unfold Bd
    rw [this]
    exact R.mul_mem (R.pow_mem (R.pow_mem hϖ a) 2) r.2
  · linear_combination ((((ϖ⁻¹ : Kˣ) : K) ^ a) ^ n) * hr' +
      (∏ i, M i i - t * sg M - M.det) * hi - ((((ϖ⁻¹ : Kˣ) : K) ^ a) ^ n * t) * hsm
end Formalism.FourierDecayAlt.P.OrbitalIntegralReduction
