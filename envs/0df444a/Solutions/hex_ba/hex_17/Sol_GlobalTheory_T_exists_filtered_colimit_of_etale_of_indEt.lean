-- Prove2me | solution 1 for GlobalTheory.T.exists_filtered_colimit_of_etale_of_indEt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:59.616479+00:00
-- url     : https://prove2.me/submissions/d8a30dea-593c-4d8f-9071-09655896d91d

import Mathlib
import Definitions.hex_37.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitEtaleOfIndEt
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ed.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFilteredColimitEtaleOfIndEtStatement
import Theorems.hex_6b.hex_40.Thm_GlobalTheory_EtC_exists_filtered_colimit_etale_of_indEt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A O : Type) [CommRing A] [CommRing O] [Algebra A O], IndEt A O → ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J) (D : J ⥤ Under (CommRingCat.of A)) (ι : D ⟶ (Functor.const J).obj (Under.mk (CommRingCat.ofHom (algebraMap A O)))), Nonempty (IsColimit (Cocone.mk _ ι)) ∧ ∀ j, (D.obj j).hom.hom.Etale := by
  first | (exact @GlobalTheory.EtC.exists_filtered_colimit_etale_of_indEt) | (exact GlobalTheory.EtC.exists_filtered_colimit_etale_of_indEt) | (intros; apply GlobalTheory.EtC.exists_filtered_colimit_etale_of_indEt  <;> assumption)
end _root_.GlobalTheory.T
