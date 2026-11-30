-- Prove2me | solution 1 for PI.WBL.Cv.BeC.decayOn_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:09:30.816773+00:00
-- url     : https://prove2.me/submissions/9bbe5945-d772-48ec-b929-3877ac6197cf

import Definitions.hex_da.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PsiMulStar
import Definitions.hex_82.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselBoundFamilyOfDoubleCoset
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Theorems.hex_d6.hex_d2.Thm_PI_WBL_Cv_BeC_isClosed_UH
import Theorems.hex_0b.hex_17.Thm_PI_WBL_Cv_BeC_continuous_matrix_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv PI.WBL.Cv.BeC
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.Cv
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv.BeC
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (a : ℝ) {V : H → Prop}
    (hG : GrpF k r z) (hM : MeasF z π μW μN)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r)))
    (hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a))
      (μW.prod μN))
    (hP : PtDec σ a V) : DecayOn μW μN σ V := by
  intro v hv
  obtain ⟨C, Ws, hWs, hb⟩ := hP v hv
  refine ⟨C * ∫ p, Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a) ∂(μW.prod μN), Ws, hWs,
    fun w hw => ?_⟩
  have hmem : ∀ᵐ p ∂(μW.prod μN), p ∈ (fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹'
      UH (Hpk k r) := by
    filter_upwards [hM.1] with p hp
    exact hG.1 _ hp.1.1 _ hp.2.1
  have hT : MeasurableSet ((fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹'
      UH (Hpk k r)) := (isClosed_UH.preimage continuous_matrix_mul).measurableSet
  have hcoT : ContinuousOn (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ)
      ((fun p : Mt k r × Mt k r => (Matrix.of p.1 * Matrix.of p.2 : Mx k r)) ⁻¹' UH (Hpk k r)) :=
    continuousOn_const.inner ((hcont w).comp continuous_matrix_mul.continuousOn (fun p hp => hp))
  have hae : AEStronglyMeasurable (fun p : Mt k r × Mt k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ)
      (μW.prod μN) := by
    have h := hcoT.aestronglyMeasurable (μ := μW.prod μN) hT
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at h
  have hbd : ∀ᵐ p ∂(μW.prod μN), ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ ≤
      C * (Ws.map fun W => ‖dsigW σ W w‖).sum * Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a) := by
    filter_upwards [hmem] with p hp
    exact hb w hw _ hp
  have hint := Integrable.mono' (hgr.const_mul (C * (Ws.map fun W => ‖dsigW σ W w‖).sum)) hae hbd
  refine ⟨hint, ?_⟩
  calc ∫ p, ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ ∂(μW.prod μN)
      ≤ ∫ p, C * (Ws.map fun W => ‖dsigW σ W w‖).sum *
          Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a) ∂(μW.prod μN) :=
        integral_mono_ae hint.norm (hgr.const_mul _) hbd
    _ = C * (Ws.map fun W => ‖dsigW σ W w‖).sum *
          ∫ p, Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a) ∂(μW.prod μN) :=
        integral_const_mul _ _
    _ = _ := by ring
end PI.WBL.Cv.BeC
