-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.gm_divPullGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:12:43.091656+00:00
-- url     : https://prove2.me/submissions/6a2f0788-3df6-4308-9798-fc3206f91d6f

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
variable {X Y Z : Scheme.{0}}
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {L M : LB X} (f : Y ⟶ X) (a : LB.Gen (L.pull f)) (b : LB.Gen (M.pull f)) (g : Z ⟶ Y) (z : Z)
    (J : PUnit → M.ι × L.ι) (hz : g z ∈ ((LB.div M L).pull f).U J) :
    gm g z _ ((divPullGen f a b).s J) =
      gm g z _ (b.s (fun _ => (J ⟨⟩).1)) * (gm g z _ (a.s (fun _ => (J ⟨⟩).2)))⁻¹ := by
  show gm g z _ (res (le_div_left f J) (b.s _) * (res (le_div_right f J) (a.s _))⁻¹) = _
  rw [map_mul, map_inv]
  exact congrArg₂ (· * ·) (gm_res g z _ hz _) (congrArg (·⁻¹) (gm_res g z _ hz _))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
