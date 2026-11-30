-- Prove2me | solution 1 for APSCounting893.Main.scaled_prime_rational_bit_polynomial_time
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:52.549515+00:00
-- url     : https://prove2.me/submissions/1b7c40e2-71a6-4f7a-b797-53c44554d05a

import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Theorems.hex_7e.hex_b9.Thm_APSCounting893_Main_scaled_odd_rational_bit_polynomial_time
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
noncomputable def crtScaledBitFunction : ℕ × (ℕ × (ℕ × ℕ)) → Bool :=
  Classical.choose scaled_odd_rational_bit_polynomial_time
noncomputable def scaledRationalBit (a p H q : ℕ) : Bool := crtScaledBitFunction (a,p,H,q)
lemma scaledRationalBit_correct (a p H q : ℕ) (hp : Odd p) :
    scaledRationalBit a p H q=(a*2^H/p).testBit q :=
  (Classical.choose_spec scaled_odd_rational_bit_polynomial_time).2 a p H q hp
lemma native_scaledRationalBit : ComputableTidilyInPolyTime
    (fun x : ℕ × (ℕ × (ℕ × ℕ)) => scaledRationalBit x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encNat (encPair encNat (encPair encNat encNat))) encBool :=
  (Classical.choose_spec scaled_odd_rational_bit_polynomial_time).1.tidy
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def scaledBinaryDenominatorBit (a H q : ℕ) : Bool :=
  if H=0 then (a/2).testBit q else if q<H-1 then false else a.testBit (q-(H-1))

lemma scaledBinaryDenominatorBit_correct (a H q : ℕ) :
    scaledBinaryDenominatorBit a H q=(a*2^H/2).testBit q := by
  cases H with
  | zero => simp only [scaledBinaryDenominatorBit,ite_true,pow_zero,mul_one]
  | succ h =>
    have he : a*2^(h+1)/2=a*2^h := by
      rw [pow_succ,←Nat.mul_assoc,Nat.mul_div_left _ (by decide : 0<2)]
    rw [he]
    simp only [scaledBinaryDenominatorBit,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false,Nat.testBit_mul_two_pow]
    by_cases hq : q<h <;> simp [hq,show (h≤q) ↔ ¬q<h by omega]

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_scaledBinaryDenominatorBit : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => scaledBinaryDenominatorBit q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encBool := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have ha := hi.fst'
  have hH := hi.snd'.fst'
  have hq := hi.snd'.snd'
  have hshift := binary_sub' hH (const 1)
  have hzero := native_binary_bit_read.comp ((binary_div' ha (const 2)).prod hq)
  have hhigh := native_binary_bit_read.comp (ha.prod (binary_sub' hq hshift))
  exact (ite_decide (decide_eq' hH (const 0)) hzero
    (ite_decide (binary_lt' hq hshift) (const false) hhigh)).of_enc_eq
      (fun q => by unfold scaledBinaryDenominatorBit;rfl)

noncomputable def scaledPrimeRationalBit (a p H q : ℕ) : Bool :=
  if p=2 then scaledBinaryDenominatorBit a H q else scaledRationalBit a p H q

lemma scaledPrimeRationalBit_correct (a p H q : ℕ) (hp : p.Prime) :
    scaledPrimeRationalBit a p H q=(a*2^H/p).testBit q := by
  unfold scaledPrimeRationalBit
  by_cases hp2 : p=2
  · rw [if_pos hp2,hp2]
    exact scaledBinaryDenominatorBit_correct a H q
  · rw [if_neg hp2]
    exact scaledRationalBit_correct a p H q (hp.odd_of_ne_two hp2)

lemma native_scaledPrimeRationalBit : ComputableTidilyInPolyTime
    (fun x : ℕ × (ℕ × (ℕ × ℕ)) => scaledPrimeRationalBit x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encNat (encPair encNat (encPair encNat encNat))) encBool := by
  have hi := id' (encIn:=encPair encNat (encPair encNat (encPair encNat encNat)))
  have ha := hi.fst'
  have hp := hi.snd'.fst'
  have hH := hi.snd'.snd'.fst'
  have hq := hi.snd'.snd'.snd'
  exact (ite_decide (decide_eq' hp (const 2))
    (native_scaledBinaryDenominatorBit.comp (ha.prod (hH.prod hq))) native_scaledRationalBit).of_enc_eq
      (fun _ => by unfold scaledPrimeRationalBit;rfl)

lemma scaled_prime_rational_bit_polynomial_time_proof :
    ∃ f : ℕ × (ℕ × (ℕ × ℕ)) → Bool,
      ComputableInPolyTime f (encPair encNat (encPair encNat (encPair encNat encNat))) encBool ∧
      ∀ a p H q : ℕ,p.Prime → f (a,p,H,q)=(a*2^H/p).testBit q := by
  exact ⟨_,native_scaledPrimeRationalBit.computableInPolyTime,scaledPrimeRationalBit_correct⟩

end APSCounting893.Main
end Component_3

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution :
    ∃ f : ℕ × (ℕ × (ℕ × ℕ)) → Bool,
      ComputableInPolyTime f (encPair encNat (encPair encNat (encPair encNat encNat))) encBool ∧
      ∀ a p H q : ℕ,p.Prime → f (a,p,H,q)=(a*2^H/p).testBit q := by
  exact scaled_prime_rational_bit_polynomial_time_proof
