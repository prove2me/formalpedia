-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.pow_primeToPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:57:49.344569+00:00
-- url     : https://prove2.me/submissions/2f333758-4815-4dbb-bd51-26b88ad2bd03

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
namespace GlobalTheory.MemN.GoodEx
theorem _root_.solution {M : Type*} [Monoid M] {l : ℕ} (hl : l.Prime) {x : M} (hx : IsOfFinOrder x) :
    ∃ a, primeToPart l x ^ l ^ a = x ^ l ^ a := by
  refine ⟨(orderOf x).factorization l, ?_⟩
  unfold primeToPart
  set n := orderOf x with hn
  set A := l ^ n.factorization l with hA
  have hn0 : n ≠ 0 := hx.orderOf_pos.ne'
  have hAm : A * (n / A) = n := Nat.ordProj_mul_ordCompl_eq_self n l
  have hcop : Nat.Coprime A (n / A) := (Nat.coprime_ordCompl hl hn0).pow_left _
  have h1 : A * ((A : ZMod (n / A))⁻¹).val ≡ 1 [MOD n / A] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one]
    exact ZMod.mul_val_inv hcop
  rw [← pow_mul, hx.pow_eq_pow_iff_modEq, ← hn]
  have h2 := h1.mul_left' A
  rw [hAm, mul_one] at h2
  rwa [mul_comm]
end GlobalTheory.MemN.GoodEx
