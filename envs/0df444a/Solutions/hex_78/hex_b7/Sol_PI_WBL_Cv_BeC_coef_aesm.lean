-- Prove2me | solution 1 for PI.WBL.Cv.BeC.coef_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:09.436649+00:00
-- url     : https://prove2.me/submissions/21e130c2-9300-422a-9424-3d44e802aec3

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_56.hex_48.Thm_Formalism_MainNotions_BridgeCSB_isClosed_UH
import Theorems.hex_8f.hex_b6.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_isClosed_UH
import Theorems.hex_0b.hex_17.Thm_PI_WBL_Cv_BeC_continuous_matrix_mul
import Theorems.hex_d6.hex_d2.Thm_PI_WBL_Cv_BeC_isClosed_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Filter Topology
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (μW μN : Measure (Mt k r))
    (σ : Mx k r → (H →L[ℂ] H)) (hG : GrpF k r z) (hM : MeasF z π μW μN)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r))) (v w : H) :
    AEStronglyMeasurable (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ) (μW.prod μN) := by
  have hmem : ∀ᵐ p ∂(μW.prod μN), p ∈ (fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹'
      UH (Hpk k r) := by
    filter_upwards [hM.1] with p hp
    exact hG.1 _ hp.1.1 _ hp.2.1
  have hT : MeasurableSet ((fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹'
      UH (Hpk k r)) := (isClosed_UH.preimage continuous_matrix_mul).measurableSet
  have hcoT : ContinuousOn (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ)
      ((fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹' UH (Hpk k r)) :=
    continuousOn_const.inner ((hcont w).comp continuous_matrix_mul.continuousOn (fun p hp => hp))
  have h := hcoT.aestronglyMeasurable (μ := μW.prod μN) hT
  rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h
end PI.WBL.Cv.BeC
