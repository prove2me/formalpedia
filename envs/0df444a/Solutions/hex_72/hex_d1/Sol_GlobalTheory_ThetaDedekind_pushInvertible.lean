-- Prove2me | solution 1 for GlobalTheory.ThetaDedekind.pushInvertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:30.494248+00:00
-- url     : https://prove2.me/submissions/215acce8-9754-4e5c-806b-f2f0cb4dc39c

import Mathlib
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_1c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletionIsDomainAndIsIntegrallyClosed
import Definitions.hex_fd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FiniteResidueFieldOfIsClosedOfLocallyOfFiniteTyp
import Definitions.hex_bc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModel
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsIsoOfDensePartOfIsIntegral
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharZeroEssFiniteTypeStalk
import Theorems.hex_19.hex_83.Thm_GlobalTheory_ThetaDedekind_hasTheta
import Theorems.hex_72.hex_ad.Thm_GlobalTheory_GlobalClauses_hasTheta
import Theorems.hex_f5.hex_95.Thm_GlobalTheory_PushInv_pushInvertible_of_model
import Theorems.hex_a7.hex_ab.Thm_GlobalTheory_TripleOut_hasTheta
import Theorems.hex_f9.hex_1e.Thm_GlobalTheory_allSixLaws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open CategoryTheory Limits IsLocalRing
open GlobalTheory GlobalTheory.ThetaDedekind
open GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.Models GlobalTheory.ThetaNormal
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Geo.Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.ThetaDedekind
theorem _root_.solution (hβ : IsDedFrac β) [Algebra.FiniteType ℤ O] (Y : Model Xo c β) :
    PushInvertible Y.t.G Y.t.PP.L :=
  GlobalTheory.PushInv.pushInvertible_of_model GlobalTheory.allSixLaws.1 GlobalTheory.allSixLaws.2.1 GlobalTheory.allSixLaws.2.2.1 E H D l _ _ _ _ _ _ Y.oF _
    β (ofModel Y) hβ (hasTheta hβ Y)
end GlobalTheory.ThetaDedekind
