-- Prove2me | solution 1 for GlobalTheory.DeRhamCpl.bcHom_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:37:30.778529+00:00
-- url     : https://prove2.me/submissions/f20164c7-048f-4035-8c9c-6223148c2ba5

import Mathlib
import Definitions.hex_1d.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DeRhamVectorExtension_93df79d54dfc125a
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_7d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcObjIsAbelianScheme
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsGrpPullback isGrpPullback_pullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme)
open GlobalTheory.Cris (dp0)
open GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRhamCpl
open GlobalTheory.PDiv (ModPow)
variable {O O' B B' : Type} [CommRing O] [CommRing O'] [CommRing B] [CommRing B']
namespace GlobalTheory.DeRhamCpl
theorem _root_.solution {σ : O →+* O'} {a : O →+* B} {a' : O' →+* B'} {τ : B →+* B'}
    (h : a'.comp σ = τ.comp a) {A : Over (Sp O)} {A' : Over (Sp O')} {φ : A'.left ⟶ A.left}
    (hφ : φ ≫ A.hom = A'.hom ≫ spMap σ) :
    bcHom h hφ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap τ := pullback.lift_snd _ _ _
end GlobalTheory.DeRhamCpl
