-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.fderiv_snd_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:10.121089+00:00
-- url     : https://prove2.me/submissions/2b8227ef-850e-450d-be20-ee57cd13ad0d

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_ea.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ann_open

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {v : ℂ → ℂ} (hv : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) v (Ann P)) (q : Qp P.r P.TT) :
    fderiv ℝ (fun x : E P.r => v x.2) q.1 = (fderiv ℝ v q.1.2).comp (ContinuousLinearMap.snd ℝ _ _) := by
  have hq : q.1.2 ∈ Ann P := q.2.2
  have hd : DifferentiableAt ℝ v q.1.2 :=
    (hv.differentiableOn (by first | simp | exact_mod_cast le_top)).differentiableAt
      ((ann_open P).mem_nhds hq)
  rw [show (fun x : E P.r => v x.2) = v ∘ Prod.snd from rfl, fderiv_comp q.1 hd differentiableAt_snd,
    fderiv_snd]
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
