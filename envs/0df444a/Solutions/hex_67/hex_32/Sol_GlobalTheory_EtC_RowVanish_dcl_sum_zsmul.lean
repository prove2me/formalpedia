-- Prove2me | solution 1 for GlobalTheory.EtC.RowVanish.dcl_sum_zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:02:13.854842+00:00
-- url     : https://prove2.me/submissions/13b0b46b-d210-490d-8b56-5629d548819d

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_06.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPos
import Definitions.hex_7b.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CohomologyComplexOfSheafCocycleClassProperties
import Definitions.hex_27.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicProperti
import Definitions.hex_2b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceCohomologyEqZeroOfSimplicialRowExact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RowVanish
open GlobalTheory.EtC.ClsBasic GlobalTheory.EtC.HCElements
variable {R : Type} [CommRing R] {F : Shv R}
namespace GlobalTheory.EtC.RowVanish
theorem _root_.solution (P : PSh) (m : ℤ) {ι : Type} (S : Finset ι) (c : ι → ℤ) (t : ι → ((free R).obj P ⟶ (res R F).X m))
    (ht : ∀ i, t i ≫ (res R F).d m (m + 1) = 0) (h) :
    ∑ i ∈ S, c i • dcl P m (t i) (ht i) = dcl P m (∑ i ∈ S, c i • t i) h := by
  have hs : (∑ i ∈ S, c i • (⟨t i, ht i⟩ : closedSub (F := F) P m)) = ⟨∑ i ∈ S, c i • t i, h⟩ := by
    apply Subtype.ext
    rw [AddSubgroup.val_finset_sum]
    rfl
  have e : dclHom (F := F) P m (∑ i ∈ S, c i • (⟨t i, ht i⟩ : closedSub (F := F) P m)) =
      ∑ i ∈ S, c i • dcl P m (t i) (ht i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    rfl
  rw [← e, hs]
  rfl
end GlobalTheory.EtC.RowVanish
