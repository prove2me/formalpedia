-- Prove2me | solution 1 for PositivityTheory.Xgp.gram_grad.line_deriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:20.765114+00:00
-- url     : https://prove2.me/submissions/ab0ec53c-817d-4257-a6dc-89a4dc51b57b

import Mathlib
import Definitions.hex_02.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_TripleDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.gram_grad
namespace PositivityTheory.Xgp.gram_grad
theorem _root_.solution {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : E → F) (x : E) (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun s : ℝ => f (x + s • v)) (fderiv ℝ f x v) 0 :=
  hf.hasFDerivAt.hasLineDerivAt v
end PositivityTheory.Xgp.gram_grad
