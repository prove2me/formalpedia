-- Prove2me | solution 1 for Formalism.ELL.FormalGroupPointsTorsion.dom
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T02:01:59.171365+00:00
-- url     : https://prove2.me/submissions/57e56222-bc27-46ea-b8bf-05587767c860

import Mathlib
import Definitions.hex_86.hex_d3.Def_Formalism_EllipticTorsion_FormalGroupPointsTorsionFree
import Definitions.hex_c5.hex_94.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsNoPrimeToPTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open Formalism Formalism.ELL Formalism.ELL.FormalGroupPointsTorsion
open WeierstrassCurve Polynomial
variable {K : Type u} [NormedField K] [IsUltrametricDist K]
namespace Formalism.ELL.FormalGroupPointsTorsion
theorem _root_.solution {a b : K} (h : ‖b‖ < ‖a‖) : ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne']
  exact max_eq_left h.le
end Formalism.ELL.FormalGroupPointsTorsion
