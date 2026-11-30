-- Prove2me | solution 1 for GlobalTheory.EtC.RedUnit.resGen_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T00:43:17.064274+00:00
-- url     : https://prove2.me/submissions/294ffefa-005c-4c85-a621-e2f7ef9edf6d

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_de.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistUnitClassRootClassSpecStatement
import Definitions.hex_be.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsImageCocycleSemilinearSheafComplexMapStatement
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_05.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistReductionResolutionMapGeneratorStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistCoefficientReductionUnitClass
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_EtC_RedUnit_res_resGen
import Theorems.hex_3a.hex_64.Thm_GlobalTheory_EtC_RedUnit_val_one_smul
import Theorems.hex_87.hex_4d.Thm_GlobalTheory_EtC_ClsSpec_res_resGen
import Theorems.hex_bb.hex_df.Thm_GlobalTheory_T_etaleLocal_primitiveRoot_and_roots_of_unity
import Theorems.hex_82.hex_74.Thm_GlobalTheory_T_etaleSheafSections_ext_and_glue
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.RedUnit
namespace GlobalTheory.EtC.RedUnit
theorem _root_.solution {q : ℕ} [NeZero q] {U : Scheme.{0}} (ζ ξ : Prim q Γ(U, ⊤)) : resGen 0 ζ = resGen 0 ξ := by
  apply (GlobalTheory.T.etaleSheafSections_ext_and_glue _ _ U).1
  obtain ⟨S, hS, hP⟩ := (GlobalTheory.T.etaleLocal_primitiveRoot_and_roots_of_unity q U).2.1 ζ ξ
  refine ⟨S, hS, fun W h hh => ?_⟩
  obtain ⟨a, ha⟩ := hP W h hh
  rw [res_resGen, res_resGen]
  have := (GlobalTheory.T.tateTwist_sections_locally_generated q 0).2.2.2.2.1 W (ζ.map h.appTop.hom) (ξ.map h.appTop.hom) a ha
  unfold resGen
  rw [this, zpow_zero, Units.val_one, val_one_smul]
end GlobalTheory.EtC.RedUnit
