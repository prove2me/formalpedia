-- Prove2me | solution 1 for GlobalTheory.CoverDeg.etale_map_basicOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:54.301571+00:00
-- url     : https://prove2.me/submissions/4f12540f-ad48-4560-83e9-ee24c7d3d7bf

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCover
import Definitions.hex_1b.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineEtalePullbackCoordinatesGoodCover
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverDeg
namespace GlobalTheory.CoverDeg
theorem _root_.solution {X : Scheme.{0}} {W : X.Opens} (hW : IsAffineOpen W) (g : Γ(X, W))
    (O : X.Opens) (hO : O = X.basicOpen g) (hle : O ≤ W) :
    (X.presheaf.map (homOfLE hle).op).hom.Etale := by
  subst hO
  have := hW.isLocalization_basicOpen g
  exact Algebra.Etale.of_isLocalizationAway g
end GlobalTheory.CoverDeg
