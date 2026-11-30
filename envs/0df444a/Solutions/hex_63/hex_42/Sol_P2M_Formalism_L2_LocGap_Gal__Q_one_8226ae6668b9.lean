-- Prove2me | solution 1 for P2M_Formalism_L2_LocGap_Gal__Q_one_8226ae6668b9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:07:43.967488+00:00
-- url     : https://prove2.me/submissions/d7b0aea3-9ef6-4c74-9834-142748acddf6

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_fa.hex_4c.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_NormSubToZModPowVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc
variable (l : ℕ) [Fact l.Prime]
variable {l}
variable (l)
namespace Formalism.L2.LocGap.Gal
theorem _root_.solution : ζQ l 1 ≠ 1 := (exists_root_ne_one l).choose_spec.2
end Formalism.L2.LocGap.Gal
