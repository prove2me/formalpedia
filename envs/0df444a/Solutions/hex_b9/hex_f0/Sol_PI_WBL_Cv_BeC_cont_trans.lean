-- Prove2me | solution 1 for PI.WBL.Cv.BeC.cont_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:15:13.163129+00:00
-- url     : https://prove2.me/submissions/7935f4c5-2792-46b7-ad56-4f27b546c157

import Definitions.hex_6d.hex_9c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_SumNonnegNorms
import Definitions.hex_7c.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_ConvMeas
import Definitions.hex_76.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KfinOfMemLowKSub
import Definitions.hex_b4.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_NonnegNormSums_IntegrandCont
import Theorems.hex_78.hex_b7.Thm_PI_WBL_Cv_BeC_coef_aesm
import Theorems.hex_f8.hex_fa.Thm_PI_WBL_Cv_BeC_finv_cont
import Theorems.hex_6f.hex_d2.Thm_PI_WBL_Cv_BeC_bound_trans
import Theorems.hex_9e.hex_49.Thm_PI_WBL_Cv_BeC_integrand_cont
import Theorems.hex_d8.hex_ca.Thm_Formalism_FourierDecayAlt_P_B6_gN_nonneg
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_2a.hex_27.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_integrand_cont
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_91.hex_4e.Thm_PI_WBL_Cv_BeC_ptB_nonneg
import Theorems.hex_e7.hex_a0.Thm_PI_WBL_Cv_BeC_sum_nonneg_norms
import Theorems.hex_da.hex_c3.Thm_PI_WBL_Cv_beF_aesm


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
    (μW μN : Measure (Mt k r)) [SFinite μN] (σ : Mx k r → (H →L[ℂ] H)) (a : ℝ)
    (hG : GrpF k r z) (hσ : SigU σ) (hπ : PiU z π) (hM : MeasF z π μW μN)
    (hcont : ∀ w : H, ContinuousOn (fun g => σ g w) (UH (Hpk k r)))
    (hgr : Integrable (fun p : Mt k r × Mt k r => Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a))
      (μW.prod μN)) (ha : 1 ≤ a)
    {u v : H} (hu : u ∈ smoothVecs (k := k) (r := r) σ) (hv : PtB σ a v) :
    ContinuousOn (fun x => be z c π μW μN σ (σ x u) v) (UH (Hpk k r)) := by
  intro x0 hx0
  obtain ⟨C, Ws, hC, -, hb⟩ := ptB_nonneg hv
  have hS := sum_nonneg_norms σ Ws u
  have hev : ∀ᶠ x in 𝓝[UH (Hpk k r)] x0, finv k r a x < finv k r a x0 + 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((finv_cont a ha).continuousAt.eventually_lt continuousAt_const (lt_add_one _))
  have key := continuousWithinAt_of_dominated (μ := μW.prod μN) (s := UH (Hpk k r)) (x₀ := x0)
    (F := fun x p => beF z c π σ (σ x u) v p)
    (bound := fun p => C * (Ws.map fun W => ‖dsigW σ W u‖).sum * (finv k r a x0 + 1) *
      Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a))
    (Filter.Eventually.of_forall fun x =>
      beF_aesm z c π μW μN σ (σ x u) v hM.2.2.2 (coef_aesm z π μW μN σ hG hM hcont v (σ x u)))
    (by
      filter_upwards [hev, self_mem_nhdsWithin] with x hx hxG
      filter_upwards [hM.1] with p hp
      refine (bound_trans z c π σ a hG hσ hπ ha hu hC hb hxG p hp).trans ?_
      have hg0 : 0 ≤ Formalism.FourierDecayAlt.B.gN (Matrix.of p.1 * Matrix.of p.2) ^ (1 - a) :=
        Real.rpow_nonneg (Formalism.FourierDecayAlt.P.B6.gN_nonneg _) _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx.le (mul_nonneg hC hS)) hg0)
    (hgr.const_mul _)
    (by
      filter_upwards [hM.1] with p hp
      exact integrand_cont z c π σ hG hσ hcont u v p hp x0 hx0)
  exact key
end PI.WBL.Cv.BeC
