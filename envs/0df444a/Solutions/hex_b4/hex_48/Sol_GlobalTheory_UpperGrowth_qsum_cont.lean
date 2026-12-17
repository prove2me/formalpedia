-- Prove2me | solution 1 for GlobalTheory.UpperGrowth.qsum_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:09.275904+00:00
-- url     : https://prove2.me/submissions/2a34f0dc-0a96-4815-a8f4-9ebbc1c4d53b

import Mathlib
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog
import Definitions.hex_9c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImaginaryPeriodLowerBoundLog
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ShFam.Hor
open scoped Topology
open GlobalTheory GlobalTheory.UpperGrowth
open Complex
namespace GlobalTheory.UpperGrowth
theorem _root_.solution {d : ℕ} (A : Fin d → Fin d → ℂ) :
    Continuous (fun v : Fin d → ℝ => (∑ i, ∑ j, (v i : ℂ) * A i j * (v j : ℂ)).im) := by
  fun_prop
end GlobalTheory.UpperGrowth
