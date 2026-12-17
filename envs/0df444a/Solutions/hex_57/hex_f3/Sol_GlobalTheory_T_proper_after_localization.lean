-- Prove2me | solution 1 for GlobalTheory.T.proper_after_localization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:55:26.002107+00:00
-- url     : https://prove2.me/submissions/76b30d59-9f8a-4536-8597-9b01e9107ce8

import Mathlib
import Definitions.hex_b1.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperAfterLocalization
import Mathlib
import Definitions.hex_90.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpansAt
import Definitions.hex_ef.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProperAfterLocalizationStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c7.hex_87.Thm_GlobalTheory_PolNear_exists_near


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.L2.Pj GlobalTheory.RayEv
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [CharZero R], IsIntegrallyClosed R → ∀ (t : SAB H (Sp R)), GlobalTheory.LN.PolAt t (jK R) → ∀ (C : Type) [Field C] (g : R →+* C), GlobalTheory.LN.PolAt t (spMap g) → ∃ r : R, g r ≠ 0 ∧ ∃ (t' : SAB H (Sp (Localization.Away r))) (_ : SABMap t' t (spMap (algebraMap R (Localization.Away r)))), IsProper t'.G.hom ∧ RelAmple t'.G t'.PP.L ∧ KTriv t'.G t'.PP.L := by
  first | exact @GlobalTheory.PolNear.exists_near | exact GlobalTheory.PolNear.exists_near | (intros; apply GlobalTheory.PolNear.exists_near <;> assumption)
end _root_.GlobalTheory.T
