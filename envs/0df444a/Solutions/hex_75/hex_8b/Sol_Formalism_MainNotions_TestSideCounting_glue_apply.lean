-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.glue_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:42:43.660986+00:00
-- url     : https://prove2.me/submissions/64d15b4a-a0e9-41fc-953d-518ecfb6f0af

import Definitions.hex_42.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_DgFalseDiag
import Definitions.hex_56.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ThAllMonomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
open Formalism.L2.G.Model (Nv)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution {n' k : ℕ} {d : Fin n' → ℕ} (a : ∀ s, Aset k (d s)) (s : Fin n') (c : Fin k) :
    glue a (s, c) = (a s).1 c := rfl
end Formalism.MainNotions.TestSideCounting
