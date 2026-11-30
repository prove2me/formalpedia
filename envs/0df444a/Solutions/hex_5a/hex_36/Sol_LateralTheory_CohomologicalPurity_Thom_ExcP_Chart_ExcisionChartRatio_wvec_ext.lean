-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.wvec_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:09:24.296515+00:00
-- url     : https://prove2.me/submissions/acae6743-87b1-4600-bf6e-2c89ea29d42b

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
variable {d : ℕ}
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {U : Scheme.{0}} {v w : WVec d U} (h0 : v.1.1 0 = w.1.1 0) (hr : ratio v = ratio w) : v = w := by
  apply Subtype.ext; apply Subtype.ext; funext j
  refine Fin.cases h0 (fun k => ?_) j
  rw [← ratio_spec v k, ← ratio_spec w k, h0, hr]
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
