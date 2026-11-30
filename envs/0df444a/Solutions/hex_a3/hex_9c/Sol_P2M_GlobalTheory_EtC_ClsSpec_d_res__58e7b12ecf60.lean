-- Prove2me | solution 1 for P2M_GlobalTheory_EtC_ClsSpec_d_res__58e7b12ecf60
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:50:55.96678+00:00
-- url     : https://prove2.me/submissions/dd958b3d-df40-44c9-a722-183c8707ca6f

import Mathlib
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_e0.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafSectionsExtAndGlueStatement
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_ef.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNaturalStatement
import Definitions.hex_9d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValuesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_25.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCocycleFirstChernClassTateTwist
import Theorems.hex_5f.hex_cf.Thm_GlobalTheory_EtC_ClsSpec_map_comp
import Theorems.hex_6a.hex_c4.Thm_GlobalTheory_EtC_ClsSpec_map_zero_hom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
open GlobalTheory.EtC.ClsSpec
variable {R : Type} [CommRing R]
namespace GlobalTheory.EtC.ClsSpec
theorem _root_.solution (F : Shv R) {U : Scheme.{0}} (a : Sec F U) : Sec.map ((res R F).d 0 1) (Sec.map (resι R F) a) = 0 := by
  have h : resι R F ≫ (res R F).d 0 1 = 0 := by
    have h₁ : (resAug F).f 0 ≫ (res R F).d 0 1 = 0 := by
      rw [(resAug F).comm 0 1]
      have : (sgl F).d 0 1 = 0 := rfl
      rw [this, zero_comp]
    change (sglι F ≫ (resAug F).f 0) ≫ _ = 0
    rw [Category.assoc, h₁, comp_zero]
  rw [map_comp, h, map_zero_hom]
end GlobalTheory.EtC.ClsSpec
