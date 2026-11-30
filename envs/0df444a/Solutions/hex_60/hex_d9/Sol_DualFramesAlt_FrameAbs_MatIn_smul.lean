-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.MatIn.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:37:12.089718+00:00
-- url     : https://prove2.me/submissions/96926199-6604-48e4-81eb-5555ab96dc9f

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {I J : Ideal A} {X Y : Matrix (Fin d) (Fin d) A}
namespace DualFramesAlt.FrameAbs
namespace MatIn
theorem _root_.solution (hX : MatIn I X) (a : A) : MatIn I (a • X) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact I.mul_mem_left a (hX i j)
end MatIn
end DualFramesAlt.FrameAbs
