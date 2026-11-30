-- Prove2me | solution 1 for GlobalTheory.TorusAngles.exp_neg_I_arg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:46.226779+00:00
-- url     : https://prove2.me/submissions/42eab54e-0926-42f5-8708-4cde27792d9f

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_4b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorusAnglesOfUnimodularProdOne
import Theorems.hex_17.hex_ce.Thm_GlobalTheory_TorusAngles_exp_I_arg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
open GlobalTheory GlobalTheory.TorusAngles
namespace GlobalTheory.TorusAngles
theorem _root_.solution {w : ℂ} (hw : ‖w‖ = 1) : Complex.exp (-(Complex.I * (Complex.arg w : ℂ))) = w⁻¹ := by
  rw [Complex.exp_neg, exp_I_arg hw]
end GlobalTheory.TorusAngles
