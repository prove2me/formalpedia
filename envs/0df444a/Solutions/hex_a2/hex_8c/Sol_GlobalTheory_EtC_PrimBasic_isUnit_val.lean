-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.isUnit_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:48.948007+00:00
-- url     : https://prove2.me/submissions/02609d9d-702a-4df4-8638-5f8b88d7c2b4

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Theorems.hex_07.hex_22.Thm_GlobalTheory_EtC_PrimBasic_prim_pow_q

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
theorem _root_.solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) : IsUnit ζ.1 := by
  refine isUnit_iff_exists_inv.2 ⟨ζ.1 ^ (q - 1), ?_⟩
  rw [← pow_succ', Nat.sub_add_cancel (NeZero.pos q), prim_pow_q ζ]
end GlobalTheory.EtC.PrimBasic
