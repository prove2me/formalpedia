-- Prove2me | solution 1 for GlobalTheory.EtC.acycRes_computes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T00:17:40.034447+00:00
-- url     : https://prove2.me/submissions/b2adb75f-0806-48c2-a704-08309c8d6d92

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_84.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyMappingConeSecondVariableExactStatement
import Definitions.hex_e5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNaturalHomotopyEquivChainsConstantPresheafStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_e6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackPushforwardFunctorialStatement
import Definitions.hex_ef.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsBasicStatement
import Definitions.hex_d4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyTrivialOfTermsDegreeZeroStatement
import Definitions.hex_52.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SheafCohomologyClassSubsingletonOfAcyclicBoundedStatement
import Definitions.hex_b0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MappingConeTermsSheafExtSubsingletonStatement
import Definitions.hex_1a.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafComplexMappingConeAcyclicOfQuasiIsoStatement
import Definitions.hex_9a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicResolutionComputesEtaleCohomology
import Theorems.hex_14.hex_d6.Thm_GlobalTheory_EtC_AcycRes_coneBij
import Theorems.hex_ee.hex_34.Thm_GlobalTheory_EtC_AcycRes_subOfIso
import Theorems.hex_d1.hex_86.Thm_GlobalTheory_EtC_AcycRes_discFree
import Theorems.hex_e5.hex_bd.Thm_GlobalTheory_T_chains_map_and_d_eq_sum_neg_one_pow_smul_delta
import Theorems.hex_43.hex_e5.Thm_GlobalTheory_T_chosenInjectiveResolution_etaleSheaf_properties
import Theorems.hex_f4.hex_d5.Thm_GlobalTheory_T_etaleSheafComplex_mappingCone_acyclic_of_quasiIso
import Theorems.hex_93.hex_ef.Thm_GlobalTheory_T_hypercohomology_trivial_of_terms_degreeZero
import Theorems.hex_1c.hex_62.Thm_GlobalTheory_T_mappingCone_terms_sheafExt_subsingleton
import Theorems.hex_d3.hex_02.Thm_GlobalTheory_T_sheafCohomologyClass_subsingleton_of_acyclic_boundedBelow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory.EtC.AcycRes
namespace GlobalTheory.EtC
theorem _root_.solution : ∀ (R : Type) [CommRing R] (F : Shv R) (C : Cx R) [C.IsStrictlyGE 0] (ε : sgl F ⟶ C) [QuasiIso ε] (u : C ⟶ res R F), ε ≫ u = resAug F → (∀ (t : ℤ) (P : PSh) (n : ℤ), 0 < n → Subsingleton (H R (disc.obj P) (C.X t) n)) → ∀ (E : Spc) (n : ℤ), Function.Bijective (cpush ((chains R).obj E) u n) := by
  intro R _ F C _ ε _ u hu hC E n
  obtain ⟨-, hinj, hge, hqa, -⟩ := GlobalTheory.T.chosenInjectiveResolution_etaleSheaf_properties R F
  have : QuasiIso (ε ≫ u) := by rw [hu]; exact hqa
  have : QuasiIso u := quasiIso_of_comp_left ε u
  have : ((chains R).obj E).IsStrictlyLE 0 := (GlobalTheory.T.chains_map_and_d_eq_sum_neg_one_pow_smul_delta R).1 E
  have : (mappingCone u).IsStrictlyGE (-1) := isStrictlyGE_mappingCone u 0 0 (-1)
  apply coneBij
  intro m
  apply GlobalTheory.T.hypercohomology_trivial_of_terms_degreeZero R _ _ _ m
  intro p k hp
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = -(q : ℤ) := ⟨(-p).toNat, by omega⟩
  apply subOfIso (chainsXIso R E q)
  apply GlobalTheory.T.sheafCohomologyClass_subsingleton_of_acyclic_boundedBelow R _ _ (-1) (GlobalTheory.T.etaleSheafComplex_mappingCone_acyclic_of_quasiIso R u)
  intro t i hi
  apply GlobalTheory.T.mappingCone_terms_sheafExt_subsingleton R _ u hinj _ t i hi
  intro t' i' hi'
  exact discFree _ _ _ (hC t' _ i' hi')
end GlobalTheory.EtC
