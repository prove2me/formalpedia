-- Prove2me | solution 1 for GlobalTheory.SecTwist.sec_ext_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:33.518475+00:00
-- url     : https://prove2.me/submissions/d84df4b5-f9df-467f-85c9-d66c27abad13

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankOfIsSecBasis
import Theorems.hex_39.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_compat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.SecTwist
variable {X X' Y Z : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R']
namespace GlobalTheory.SecTwist
theorem _root_.solution {N : LB Y} {s t : LB.Sec N}
    (h : ∀ y, ∃ j, y ∈ N.U j ∧ gs (𝟙 Y) y (N.U j) (s.f j) = gs (𝟙 Y) y (N.U j) (t.f j)) : s = t := by
  have : s.f = t.f := funext fun j => fn_ext fun y hy => by
    obtain ⟨k, hk, e⟩ := h y
    rw [gs_compat s (𝟙 Y) y hy hk, gs_compat t (𝟙 Y) y hy hk, e]
  obtain ⟨a, ha⟩ := s
  obtain ⟨b, hb⟩ := t
  cases this
  rfl
end GlobalTheory.SecTwist
