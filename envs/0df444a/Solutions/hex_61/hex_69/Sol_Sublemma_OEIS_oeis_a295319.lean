-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a295319
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:32.552072+00:00
-- url     : https://prove2.me/submissions/dfe1e049-d230-455d-9da9-82765beca402

import Mathlib
import Definitions.hex_50.hex_05.Def_Sublemma_Rem_oeis_a295319

set_option autoImplicit false

open Problem

namespace A295319Proof
open Finset Problem

def wrap (d : ℕ) (w : List ℕ) : List ℕ := d :: (w ++ [d])

def W (D : Finset ℕ) (s : Finset (List ℕ)) := (D ×ˢ s).image fun p => wrap p.1 p.2

def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | 1 => (range 10).image ([·])
  | n+2 => W (range 10) (words n)

lemma wrap_injective : Function.Injective fun p : ℕ × List ℕ => wrap p.1 p.2 := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  simp_all [wrap]

lemma wrap_digits (d : ℕ) (w : List ℕ) : (∀ x ∈ wrap d w, x < 10) ↔ d < 10 ∧ ∀ x ∈ w, x < 10 := by
  simp [wrap, or_imp, forall_and]
  tauto

lemma split_palindrome {n : ℕ} {w : List ℕ} (hlen : w.length = n+2) (hp : w.reverse = w) :
    ∃ d v, v.length = n ∧ w = wrap d v := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < w.length)
  rcases List.eq_nil_or_concat' t with rfl | ⟨v,b,rfl⟩
  · simp at hlen
  simp at hp hlen
  exact ⟨a,v,hlen,by rw [hp.1]; rfl⟩

lemma mem_words (n : ℕ) (w : List ℕ) :
    w ∈ words n ↔ w.length = n ∧ (∀ x ∈ w, x < 10) ∧ w.reverse = w := by
  induction n using Nat.twoStepInduction generalizing w with
  | zero => cases w <;> simp [words]
  | one => rcases w with _|⟨d,_|_⟩ <;> simp [words]
  | more n ih _ =>
    simp only [words, W, mem_image, mem_product, mem_range, Prod.exists, ih]
    constructor
    · rintro ⟨d,v,⟨hd,hl,hv,hp⟩,rfl⟩
      simp_all [wrap, or_imp]
    · rintro ⟨hl,hd,hp⟩
      obtain ⟨d,v,rfl,rfl⟩ := split_palindrome hl hp
      simp_all [wrap]

lemma wrap_value (d : ℕ) (w : List ℕ) :
    Nat.ofDigits 10 (wrap d w) = d*(10^(w.length+1)+1) + 10*Nat.ofDigits 10 w := by
  simp only [wrap, Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_nil, pow_succ]
  ring

lemma digits_wrap {n d : ℕ} {w : List ℕ} (hd : d ∈ Icc 1 9) (hw : w ∈ words n) :
    Nat.digits 10 (Nat.ofDigits 10 (wrap d w)) = wrap d w := by
  rw [mem_words] at hw
  rw [mem_Icc] at hd
  exact Nat.digits_ofDigits 10 (by norm_num) _ (by simp_all [wrap, or_imp]; omega) (by simp [wrap]; omega)

lemma card_W (D : Finset ℕ) (n : ℕ) : (W D (words n)).card = D.card*(words n).card := by
  rw [W, card_image_of_injective _ wrap_injective, card_product]

lemma sum_W (D : Finset ℕ) (n : ℕ) :
    ∑ w ∈ W D (words n), Nat.ofDigits 10 w =
      (∑ d ∈ D, d) * (words n).card * (10^(n+1)+1) + D.card * 10 * ∑ w ∈ words n, Nat.ofDigits 10 w := by
  rw [W, sum_image wrap_injective.injOn, sum_product, sum_congr rfl fun d _ => sum_congr rfl fun w hw => by rw [wrap_value, ((mem_words n w).1 hw).1]]
  simp [sum_add_distrib, mul_sum, sum_mul]
  ring_nf

lemma words_card (n : ℕ) : (words n).card = 10^((n+1)/2) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => decide
  | more n ih _ =>
    rw [words, card_W, card_range, ih, show (n+3)/2 = (n+1)/2+1 by omega, pow_succ]
    ring

lemma words_sum (n : ℕ) :
    2*(∑ w ∈ words n, Nat.ofDigits 10 w) + (words n).card = (words n).card*10^n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => decide
  | more n ih _ =>
    rw [words, card_W, sum_W, card_range, show ∑ d ∈ range 10, d = 45 by rfl]
    simp only [pow_succ]
    nlinarith

lemma a_formula (n : ℕ) : a (n+2) = 495*10^(n+(n+1)/2) := by
  have e : (Ico (10^(n+1)) (10^(n+2))).filter IsPal = (W (Icc 1 9) (words n)).image (Nat.ofDigits 10) := by
    ext m
    simp only [mem_filter, mem_Ico, mem_image, W, mem_product, Prod.exists]
    constructor
    · rintro ⟨⟨hlo,hhi⟩,hpal⟩
      have hlen : (Nat.digits 10 m).length = n+2 := by
        have := (Nat.digits_length_le_iff (by decide) m).mpr hhi
        have := (Nat.lt_digits_length_iff (by decide) m).mpr hlo
        omega
      obtain ⟨d,w,hwlen,heq⟩ := split_palindrome hlen hpal
      have := Nat.getLast_digit_ne_zero 10 (hlo.trans_lt' (by positivity)).ne'
      have : ∀ x ∈ wrap d w, x < 10 := heq ▸ fun x => Nat.digits_lt_base (by decide)
      refine ⟨_,⟨d,w,⟨?_,(mem_words n w).2 ⟨hwlen,?_,?_⟩⟩,rfl⟩,by rw [← heq, Nat.ofDigits_digits]⟩
      all_goals simp_all [IsPal, wrap, or_imp, forall_and]
      omega
    · rintro ⟨_,⟨d,w,⟨hd,hw⟩,rfl⟩,rfl⟩
      have := (mem_words n w).1 hw
      have hlen : (Nat.digits 10 (Nat.ofDigits 10 (wrap d w))).length = n+2 := by rw [digits_wrap hd hw]; simp [wrap, this.1]
      refine ⟨⟨(Nat.lt_digits_length_iff (by decide) _).1 (by omega), (Nat.digits_length_le_iff (by decide) _).1 (by omega)⟩, ?_⟩
      unfold IsPal
      rw [digits_wrap hd hw]
      simp [wrap, this.2.2]
  have hi := words_sum n
  rw [a, show n+2-1 = n+1 by omega, e, sum_image, sum_W, show ∑ d ∈ Icc 1 9, d = 45 by rfl, show (Icc 1 9).card = 9 by rfl, pow_add 10 n ((n+1)/2), ← words_card, pow_succ]
  · nlinarith
  intro u hu v hv he
  simp only [W, coe_image, Set.mem_image, mem_coe, mem_product, Prod.exists] at hu hv
  obtain ⟨d,w,⟨hd,hw⟩,rfl⟩ := hu
  obtain ⟨e,z,⟨he',hz⟩,rfl⟩ := hv
  simpa only [digits_wrap hd hw, digits_wrap he' hz] using congrArg (Nat.digits 10) he

end A295319Proof

theorem solution : {x : ℕ | ∃ n, 2 ≤ n ∧ a n = x} = {x : ℕ | ∃ k, k % 3 ≠ 1 ∧ x = 495 * 10 ^ k} := by
  ext x
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨t,rfl⟩ : ∃ t, n = t+2 := ⟨n-2,by omega⟩
    exact ⟨t+(t+1)/2,by omega,A295319Proof.a_formula t⟩
  · rintro ⟨k,hk,rfl⟩
    refine ⟨2*k/3+2,by omega,?_⟩
    rw [A295319Proof.a_formula]
    congr 2
    omega
