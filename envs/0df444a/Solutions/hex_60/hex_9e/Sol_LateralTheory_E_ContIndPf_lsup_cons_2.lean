-- Prove2me | solution 2 for LateralTheory.E.ContIndPf.lsup_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:57:43.196131+00:00
-- url     : https://prove2.me/submissions/33a4719f-4166-4415-86d9-1e6167d1e46e

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}
theorem solution (a : X.Opens) (l : List X.Opens) : lsup (a :: l) = a ⊔ lsup l := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
