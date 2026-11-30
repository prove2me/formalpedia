-- Prove2me | solution 1 for GlobalTheory.EtC.PrimBasic.isUnit_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:48:30.356276+00:00
-- url     : https://prove2.me/submissions/c50b5434-f004-4735-a324-3274ffae5fef

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bf.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdProperties
import Theorems.hex_07.hex_22.Thm_GlobalTheory_EtC_PrimBasic_prim_pow_q
import Theorems.hex_52.hex_b9.Thm_GlobalTheory_EtC_PrimBasic_prod_erase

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
theorem _root_.solution {q : ℕ} [NeZero q] {A : Type} [CommRing A] (ζ : Prim q A) (c : ℕ)
    (hc : c % q ≠ 0) : IsUnit (1 - ζ.1 ^ c) := by
  have hmem : c % q ∈ (Finset.range q).erase 0 :=
    Finset.mem_erase.2 ⟨hc, Finset.mem_range.2 (Nat.mod_lt _ (NeZero.pos q))⟩
  have hd : (1 - ζ.1 ^ (c % q)) ∣ (q : A) :=
    (Finset.dvd_prod_of_mem (fun a => 1 - ζ.1 ^ a) hmem).trans (dvd_of_eq (prod_erase ζ))
  rw [pow_eq_pow_mod c (prim_pow_q ζ)]
  exact isUnit_of_dvd_unit hd ζ.2.1
end GlobalTheory.EtC.PrimBasic
