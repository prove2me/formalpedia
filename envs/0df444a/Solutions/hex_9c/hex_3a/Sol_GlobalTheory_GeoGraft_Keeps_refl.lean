-- Prove2me | solution 1 for GlobalTheory.GeoGraft.Keeps.refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:07:47.308257+00:00
-- url     : https://prove2.me/submissions/2785aee1-1495-42de-9e24-453940a582c9

import Mathlib
import Definitions.hex_04.hex_c4.Def_Formalism_LocalToGlobal_LatticeGeometry_GeoTiedP
import Definitions.hex_fb.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GeoTiedPGraft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Geo NumberField
open GlobalTheory GlobalTheory.GeoGraft
variable {D : D7}
namespace GlobalTheory.GeoGraft
namespace Keeps
theorem _root_.solution (X : DivX D) : Keeps X X := ⟨X, X.iMj, X.iMj_mem, rfl⟩
end Keeps
end GlobalTheory.GeoGraft
