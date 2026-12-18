-- Prove2me | solution 1 for GlobalTheory.T.isProper_relAmple_kTriv_of_trivialisations_generate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T01:47:47.495974+00:00
-- url     : https://prove2.me/submissions/a00f059a-1c32-420e-95f2-7e197d9d7103

import Mathlib
import Definitions.hex_c1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRelAmpleKTrivOfTrivialisationsGenerate
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_5a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRelAmpleKTrivOfTrivialisationsGenerateStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_7a.hex_88.Thm_GlobalTheory_UCanon_Principal_isProper_relAmple_kTriv_of_psiUnitOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], GlobalTheory.Mum.Base R → ∀ (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) (f : R), (∀ y, PsiUnitOn P.D.toPre y (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R))) → ∀ tO : SAB H (Sp (Localization.Away f)), SABMap tO t (spMap (algebraMap R (Localization.Away f))) → IsProper tO.G.hom ∧ Out.RelAmple tO.G tO.PP.L ∧ Out.KTriv tO.G tO.PP.L := by
  first | exact @GlobalTheory.UCanon.Principal.isProper_relAmple_kTriv_of_psiUnitOn | exact GlobalTheory.UCanon.Principal.isProper_relAmple_kTriv_of_psiUnitOn | (intros; apply GlobalTheory.UCanon.Principal.isProper_relAmple_kTriv_of_psiUnitOn <;> assumption)
end _root_.GlobalTheory.T
