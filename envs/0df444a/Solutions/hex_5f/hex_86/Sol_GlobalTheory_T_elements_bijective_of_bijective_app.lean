-- Prove2me | solution 1 for GlobalTheory.T.elements_bijective_of_bijective_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:37:49.482375+00:00
-- url     : https://prove2.me/submissions/fb6fef99-756c-4ad8-8f2e-9a763180ef28

import Mathlib
import Definitions.hex_a5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveApp
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Theorems.hex_fb.hex_d5.Thm_GlobalTheory_CompanionTheory_Cech_elMor_bijective_of_bijective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {E' E : C ⥤ Type t} (p : E' ⟶ E) (F : C ⥤ ModuleCat.{w} R), (∀ T, Function.Bijective (p.app T)) → ∀ n, Function.Bijective ((elMor p F).hom.f n) := by
  first | exact @GlobalTheory.CompanionTheory.Cech.elMor_bijective_of_bijective | exact GlobalTheory.CompanionTheory.Cech.elMor_bijective_of_bijective | (intros; apply GlobalTheory.CompanionTheory.Cech.elMor_bijective_of_bijective <;> assumption)
end _root_.GlobalTheory.T
