-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.uwRQe_isNsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:23:57.782276+00:00
-- url     : https://prove2.me/submissions/5f835a8c-7a2c-473d-b7ea-a5316970a407

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Theorems.hex_2c.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_isZero
import Theorems.hex_bb.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_isAdd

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R] [IsDomain R] (D : Out.DegPre R) {F F' : Type} [Field F]
  [Algebra (FractionRing R) F] [Field F'] [Algebra (FractionRing R) F'] (f : F →+* F')
  (hf : ∀ r : FractionRing R, f (algebraMap _ F r) = algebraMap _ F' r)
include hf
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {k : ℕ} {g h : Out.GtPtF D F} (H : Out.GtPtF.IsNsmul k g h) :
    Out.GtPtF.IsNsmul k (uwRQe_ext D f hf g) (uwRQe_ext D f hf h) := by
  unfold Out.GtPtF.IsNsmul at H ⊢
  obtain ⟨gs, h0, hs, hl⟩ := H
  exact ⟨fun i => uwRQe_ext D f hf (gs i), uwRQe_isZero D f hf h0, fun i => uwRQe_isAdd D f hf (hs i),
    congrArg (uwRQe_ext D f hf) hl⟩
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
