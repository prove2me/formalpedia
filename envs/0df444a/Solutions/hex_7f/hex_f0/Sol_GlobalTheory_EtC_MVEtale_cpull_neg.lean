-- Prove2me | solution 1 for GlobalTheory.EtC.MVEtale.cpull_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T00:14:32.558069+00:00
-- url     : https://prove2.me/submissions/42dbf2ce-3d22-4998-b407-ce70e311cd68

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_45.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyLongExactFirstOfInjectiveStatement
import Definitions.hex_66.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafPropertiesStatement
import Definitions.hex_04.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSpaceChainsMayerVietorisShortExact
import Definitions.hex_55.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HypercohomologyPullbackBiprodInlInrBijective
import Definitions.hex_4a.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonoFreeEtaleMayerVietorisLeftMapStatement
import Definitions.hex_14.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeRightEpiStatement
import Definitions.hex_57.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMayerVietorisFreeSequenceExactStatement
import Definitions.hex_ee.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMayerVietorisConnectingExact
import Definitions.hex_4c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleSheafExcisionShortExact
import Definitions.hex_54.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsShortExact
import Theorems.hex_f4.hex_14.Thm_GlobalTheory_EtC_BiprodCls_cpull_add
import Theorems.hex_f1.hex_ab.Thm_GlobalTheory_EtC_BiprodCls_cpull_zero
import Theorems.hex_3c.hex_e1.Thm_GlobalTheory_EtC_MayerVietoris_cpull_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MVEtale
namespace GlobalTheory.EtC.MVEtale
theorem _root_.solution {R : Type} [CommRing R] {K L : Cx R} (g : K ⟶ L) (I : Cx R) (n : ℤ) (x : CohomologyClass L I n) :
    cpull (-g) I n x = -cpull g I n x := by
  have h := BiprodCls.cpull_add g (-g) I n x
  rw [add_neg_cancel, BiprodCls.cpull_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm
end GlobalTheory.EtC.MVEtale
