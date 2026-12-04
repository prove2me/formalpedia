-- Prove2me | solution 1 for GlobalTheory.MinkowskiTate.eq_zero_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:20:36.792552+00:00
-- url     : https://prove2.me/submissions/d3dafb98-5d44-4790-a89c-9cf1e4faf6f5

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_1e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOneOfFiniteOrderOfTrivialModSqTateModule
import Theorems.hex_63.hex_d0.Thm_GlobalTheory_MinkowskiTate_lev_nsmul
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinkowskiTate
variable {l : ℕ} {M : Type} [CommGroup M]
namespace GlobalTheory.MinkowskiTate
theorem _root_.solution {t : Tate l M} (h : l • t = 0) : t = 0 := by
  ext m
  show t.lev m = 1
  calc t.lev m = t.lev (m + 1) ^ l := (Tate.lev_succ t m).symm
    _ = (l • t).lev (m + 1) := (lev_nsmul t l (m + 1)).symm
    _ = 1 := by rw [h]; rfl
end GlobalTheory.MinkowskiTate
