-- Prove2me | solution 1 for GlobalTheory.GeoGraft.GeoOver.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:14:48.15059+00:00
-- url     : https://prove2.me/submissions/354321bc-5ea8-45d0-b5e8-af30221b379f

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
namespace GeoOver
theorem _root_.solution {Q Q' : DivX D → Prop} (h : ∀ X, Q X → Q' X) {X₀ : DivX D} (g : GeoOver Q X₀) : GeoOver Q' X₀ :=
  let ⟨X, k, a, b, c⟩ := g; ⟨X, k, a, b, h X c⟩
end GeoOver
end GlobalTheory.GeoGraft
