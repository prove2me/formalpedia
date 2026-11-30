-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chartEval_first_275705165f6e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:49:00.36976+00:00
-- url     : https://prove2.me/submissions/33fd4921-f099-4547-988e-7c95b21ba7ac

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeBase
theorem _root_.solution (α : T → k) (M : T → Fin 1 → k) (a b : k) (t : T) :
    chartEval α M a b (graphFirst t) = α t * a⁻¹ := by
  simp [chartEval, LinPrimeExample.linPointMap_first, chartPt]
end GroundTheory.Heights₂.Heights.LinearPrimeBase
