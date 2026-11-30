-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.pb_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:02:22.686026+00:00
-- url     : https://prove2.me/submissions/eb0de62b-8608-4968-9244-76edb2b88147

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AmpleLocal_pb_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AmpleLocal
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution (h : Y ⟶ Z) (g : Z ⟶ X) (F : Fn X) : pb (h ≫ g) F = pb h (pb g F) := by
  funext y
  rw [pb_apply, Scheme.Hom.stalkMap_comp]
  rfl
end GlobalTheory.AmpleLocal
