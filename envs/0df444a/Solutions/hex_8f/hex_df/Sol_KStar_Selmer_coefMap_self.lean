-- Prove2me | solution 1 for KStar.Selmer.coefMap_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:25.672283+00:00
-- url     : https://prove2.me/submissions/06d31897-687c-4487-b59a-ecdafb4215b9

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Theorems.hex_12.hex_ea.Thm_KStar_Selmer_coefMap_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {m n m' n' : Type*}
namespace KStar.Selmer
theorem _root_.solution [Fintype n] (Φ : Matrix m n R) : coefMap Φ R = Φ.mulVecLin := by
  refine LinearMap.ext fun v => funext fun i => ?_
  rw [coefMap_apply]
  simp [Matrix.mulVec, dotProduct]
end KStar.Selmer
