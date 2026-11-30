-- Prove2me | solution 1 for GlobalTheory.AbDual.isPerfect_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:49:35.893133+00:00
-- url     : https://prove2.me/submissions/8905fcb8-716c-4155-8fdc-6f2acc6e43b2

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Theorems.hex_32.hex_6a.Thm_GlobalTheory_AbDual_isPerfect_lam
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S : Scheme.{0}} {A B T Y Z : Over S}
variable [GrpObj A] [GrpObj B]
namespace GlobalTheory.AbDual
theorem _root_.solution {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic] :
    haveI := (WeierstrassCurve.ellPolAV W).isAb.comm
    IsPerfect (WeierstrassCurve.ellPolAV W).A (WeierstrassCurve.ellPolAV W).A
      (abelian₂ _ (WeierstrassCurve.ellPolAV W).L) :=
  haveI := (WeierstrassCurve.ellPolAV W).isAb.comm
  isPerfect_lam (WeierstrassCurve.ellPolAV W).isLB (WeierstrassCurve.ellPolAV W).ktriv
end GlobalTheory.AbDual
