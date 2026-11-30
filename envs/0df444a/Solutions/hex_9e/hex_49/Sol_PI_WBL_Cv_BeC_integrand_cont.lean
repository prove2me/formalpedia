-- Prove2me | solution 1 for PI.WBL.Cv.BeC.integrand_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:15.096532+00:00
-- url     : https://prove2.me/submissions/031e4525-da40-410f-8a0d-5e8218596ae5

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul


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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (σ : Mx k r → (H →L[ℂ] H)) (hG : GrpF k r z) (hσ : SigU σ)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r))) (u v : H) (p : Mt k r × Mt k r)
    (hp : Matrix.of p.1 ∈ UWset k r z ∧ Matrix.of p.2 ∈ Nset k r) :
    ContinuousOn (fun x => beF z c π σ (σ x u) v p) (UH (Hpk k r)) := by
  have hs : Matrix.of p.1 * Matrix.of p.2 ∈ UH (Hpk k r) := hG.1 _ hp.1.1 _ hp.2.1
  have hg : ContinuousOn (fun x : Mx k r => (⟪v, σ (Matrix.of p.1 * Matrix.of p.2 * x) u⟫_ℂ *
      star (psi k r z c (Matrix.of p.2))) • π (Matrix.of p.1)⁻¹) (UH (Hpk k r)) := by
    have hm' : Continuous (fun x : Mx k r => Matrix.of p.1 * Matrix.of p.2 * x) :=
      continuous_const.matrix_mul continuous_id
    have hm : ContinuousOn (fun x : Mx k r => Matrix.of p.1 * Matrix.of p.2 * x) (UH (Hpk k r)) :=
      hm'.continuousOn
    have hin : ContinuousOn (fun x : Mx k r => σ (Matrix.of p.1 * Matrix.of p.2 * x) u) (UH (Hpk k r)) :=
      (hcont u).comp hm (fun x hx => hG.1 _ hs _ hx)
    have hv : ContinuousOn (fun _ : Mx k r => v) (UH (Hpk k r)) := continuousOn_const
    have h1 : ContinuousOn (fun x : Mx k r => ⟪v, σ (Matrix.of p.1 * Matrix.of p.2 * x) u⟫_ℂ) (UH (Hpk k r)) :=
      hv.inner hin
    have h2 : ContinuousOn (fun _ : Mx k r => star (psi k r z c (Matrix.of p.2))) (UH (Hpk k r)) :=
      continuousOn_const
    have h3 : ContinuousOn (fun _ : Mx k r => π (Matrix.of p.1)⁻¹) (UH (Hpk k r)) := continuousOn_const
    exact (h1.mul h2).smul h3
  refine hg.congr (fun y hy => ?_)
  unfold beF
  beta_reduce
  rw [hσ.2.1 _ hs _ hy]
  rfl
end PI.WBL.Cv.BeC
