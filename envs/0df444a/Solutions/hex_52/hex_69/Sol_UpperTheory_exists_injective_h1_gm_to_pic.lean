-- Prove2me | solution 1 for UpperTheory.exists_injective_h1_gm_to_pic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T10:39:38.524771+00:00
-- url     : https://prove2.me/submissions/b3413dca-bb95-48b5-b4af-e87541bda3a1

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_89.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafSectionsExactStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchClsCocycleSecStatement
import Definitions.hex_55.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveDegreeClassesDieOnEtaleCoverStatement
import Definitions.hex_96.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicMain
import Definitions.hex_15.hex_72.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_PicUnit
import Definitions.hex_7a.hex_22.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsUniqueSectionOfEtaleFaithfullyFlatDescent
import Definitions.hex_7f.hex_57.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_UnitSectionsMultiplicativeGroupBijectiveAffine
import Definitions.hex_48.hex_3b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupOneCocycleEtaleLocallyCobound
import Definitions.hex_60.hex_e8.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsInjectiveH1GmToPic
import Theorems.hex_78.hex_ac.Thm_GlobalTheory_T_cocycle_ev_d_eq_zero_and_mk_eq_zero_iff
import Theorems.hex_3d.hex_2b.Thm_GlobalTheory_T_etaleCochainEvalOnSimplex_basic_properties
import Theorems.hex_1c.hex_75.Thm_UpperTheory_PicD_Data_main
import Theorems.hex_3b.hex_39.Thm_UpperTheory_multiplicativeGroup_oneCocycle_etaleLocally_coboundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
set_option maxHeartbeats 1000000
open UpperTheory.PicD
namespace UpperTheory
theorem _root_.solution :
    ∀ (A : Type) [CommRing A], ∃ φ : H ℤ (sp A) Gm 1 →+ Additive (CommRing.Pic A), Function.Injective φ := by
  intro A _
  let X := Spec (CommRingCat.of A)
  let Z : AddSubgroup (PD.S1.obj (CommRingCat.of A)) :=
    ((SFd ((res ℤ Gm).d 1 2)).app (CommRingCat.of A)).hom.ker
  have hZ : ∀ z ∈ Z, PD.LocEx z := fun z hz => UpperTheory.multiplicativeGroup_oneCocycle_etaleLocally_coboundary A z hz
  obtain ⟨ψ, hψ⟩ := PD.main A Z hZ
  have hT := GlobalTheory.T.cocycle_ev_d_eq_zero_and_mk_eq_zero_iff ℤ X (res ℤ Gm) 0 1 2 (by norm_num) (by norm_num)
  let e : Cocycle ((chains ℤ).obj (sp A)) (res ℤ Gm) 1 → Sec ((res ℤ Gm).X 1) X :=
    fun α => ev (α : Cochain ((chains ℤ).obj (sp A)) (res ℤ Gm) 1) 0 1 (by norm_num) X (𝟙 X)
  have hmem : ∀ α, e α ∈ Z := fun α => AddMonoidHom.mem_ker.mpr (hT.2 α).1
  let τ : Cocycle ((chains ℤ).obj (sp A)) (res ℤ Gm) 1 →+ Z :=
    { toFun := fun α => ⟨e α, hmem α⟩
      map_zero' := by
        ext
        exact ((GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties ℤ).1 (0 : Cochain ((chains ℤ).obj (sp A)) (res ℤ Gm) 1)
          0 0 1 (by norm_num) X (𝟙 X)).2.2.1
      map_add' := by
        intro α β
        ext
        exact ((GlobalTheory.T.etaleCochainEvalOnSimplex_basic_properties ℤ).1 (α : Cochain ((chains ℤ).obj (sp A)) (res ℤ Gm) 1)
          β 0 1 (by norm_num) X (𝟙 X)).1 }
  have hf : coboundaries ((chains ℤ).obj (sp A)) (res ℤ Gm) 1 ≤ (ψ.comp τ).ker := by
    intro α hα
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hψ]
    exact ((hT.2 α).2.mp ((CohomologyClass.mk_eq_zero_iff α).mpr hα))
  refine ⟨CohomologyClass.descAddMonoidHom (ψ.comp τ) hf, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro c hc
  obtain ⟨α, rfl⟩ := CohomologyClass.mk_surjective c
  rw [CohomologyClass.descAddMonoidHom_cohomologyClass, AddMonoidHom.comp_apply, hψ] at hc
  exact (hT.2 α).2.mpr hc
end UpperTheory
