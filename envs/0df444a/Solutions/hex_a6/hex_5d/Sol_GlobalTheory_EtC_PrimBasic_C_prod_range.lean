-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.C_prod_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:29:43.104993+00:00
-- url     : https://prove2.me/submissions/6a2ce661-6436-4cd0-b8c9-698c9601ce1d

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Theorems.hex_d8.hex_7a.Thm_P2M_GlobalTheory_EtC_PrimBasic__c_prim_21642fd8fe18
import Theorems.hex_5a.hex_88.Thm_GlobalTheory_EtC_PrimBasic_nthRoots_eq
import Theorems.hex_e6.hex_1c.Thm_GlobalTheory_EtC_PrimBasic_injOn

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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.PrimBasic
open Polynomial
namespace GlobalTheory.EtC.PrimBasic
theorem _root_.solution (q : ℕ) [NeZero q] :
    ∏ a ∈ Finset.range q, (X - C (μc q ^ a)) = (X ^ q - 1 : ℂ[X]) := by
  rw [X_pow_sub_one_eq_prod (NeZero.pos q) (μc_prim q), nthRoots_eq,
    Finset.prod_image (injOn q _ (subset_refl _))]
end GlobalTheory.EtC.PrimBasic
