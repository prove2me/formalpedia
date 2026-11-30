-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeBase_linPointMap_firstLin_666b492bcc97
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:08:06.589456+00:00
-- url     : https://prove2.me/submissions/ba08fd97-9019-448d-83ac-96d943ca30b2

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
theorem _root_.solution (α : T → k) (M : T → Fin 1 → k) (n : T → ℤ) :
    linPointMap α M (firstLin n) = C (∑ t, n t • α t) * X none := by
  simp only [firstLin, map_sum, map_zsmul, LinPrimeExample.linPointMap_first, Finset.sum_mul, smul_mul_assoc]
end GroundTheory.Heights₂.Heights.LinearPrimeBase
