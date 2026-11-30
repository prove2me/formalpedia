-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.qkExtExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:04.678532+00:00
-- url     : https://prove2.me/submissions/a9c42e04-6961-4a14-ab83-e0ef3d2c98c8

import Definitions.hex_1f.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_QkExtExistsSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_78.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UwRQeIsNsmul
import Theorems.hex_22.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_val
import Theorems.hex_ed.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_isIota
import Theorems.hex_8e.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_uwRQe_isNsmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution : QkExtExistsSt := by
  unfold QkExtExistsSt
  intro R _ _ D F F' _ _ _ _ f hf k p
  obtain ⟨h, hn, hi⟩ := p.eq
  refine ⟨⟨p.y, uwRQe_ext D f hf p.g, ⟨uwRQe_ext D f hf h, uwRQe_isNsmul D f hf hn, uwRQe_isIota D f hf hi⟩⟩, ?_⟩
  unfold QkExt
  dsimp only
  refine ⟨rfl, rfl, fun χ => corr_of_val D.P.isLB fun q J hJ => ?_⟩
  rw [uwRQe_val D f hf p.g χ _ q J hJ]
  first
    | exact (val_pull _ _ _).symm
    | exact (val_pull hJ _ _ _).symm
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
