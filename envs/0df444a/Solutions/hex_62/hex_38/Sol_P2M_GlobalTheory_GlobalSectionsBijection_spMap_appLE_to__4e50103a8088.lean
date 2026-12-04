-- Prove2me | solution 1 for P2M_GlobalTheory_GlobalSectionsBijection_spMap_appLE_to__4e50103a8088
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:39:51.567694+00:00
-- url     : https://prove2.me/submissions/13593287-0b2c-44dc-974e-d05cb8c29166

import Mathlib
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsCan
import Definitions.hex_6b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFunctionOfSmoothLocalDescentReducedStatement
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatioLocalFunctionsGeometricFibreDescendsBase
import Theorems.hex_7d.hex_b4.Thm_GlobalTheory_GlobalSectionsBijection_appLE_top_top
import Theorems.hex_6d.hex_cc.Thm_GlobalTheory_ProperFunctions_appLE_top_top
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HkFam GlobalTheory.Frames GlobalTheory.HeckeEx
open GlobalTheory.IndefiniteRowSideFullHecke.FibrePushforwardExistenceTori (IsLinHom IsLieImg IsThGen IsHeckeIsog)
open GlobalTheory GlobalTheory.GlobalSectionsBijection
namespace GlobalTheory.GlobalSectionsBijection
theorem _root_.solution {T Ω : Type} [CommRing T] [CommRing Ω] (χ : T →+* Ω) (a : T) :
    ((spMap χ).appLE ⊤ ⊤ le_top).hom (toΓ T a) = toΓ Ω (χ a) := by
  rw [appLE_top_top]
  exact (congrArg (fun q => q.hom a) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom χ))).symm
end GlobalTheory.GlobalSectionsBijection
