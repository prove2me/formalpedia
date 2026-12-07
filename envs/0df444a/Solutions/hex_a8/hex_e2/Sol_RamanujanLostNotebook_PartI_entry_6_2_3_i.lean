-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_2_3_i
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:15:11.243315+00:00
-- url     : https://prove2.me/submissions/7630abad-5d72-4c91-b4d5-761f2288bef8

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_2_3_i`

Title: Switched-argument ratio recurrence.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.2.3, p. 148, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open scoped BigOperators

private theorem e623i_bridge (x q : ℂ) (n : ℕ) :
    qPoch x q n = Upstream.finiteQPoch x q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range x q n).symm

private theorem e623i_ne (b q : ℂ)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    Upstream.finiteQPoch (-b*q) q n ≠ 0 := by
  apply finiteQPoch_ne_zero_of_factors
  intro k
  change 1-(-b*q)*q^k ≠ 0
  rw [show 1-(-b*q)*q^k=1+b*q^(k+1) by rw [pow_succ]; ring]
  exact hb k

private theorem e623i_term (a b q : ℂ) (n : ℕ) :
    ch6Term a b 0 q n = eTerm q (-a) n / Upstream.finiteQPoch (-b*q) q n := by
  simp only [ch6Term, zero_mul, add_zero, Finset.prod_const, Finset.card_range,
    e623i_bridge, eTerm]
  rw [show (-a)^n = (-1 : ℂ)^n * a^n by
    rw [← mul_pow, neg_one_mul]]
  have hsign : (-1 : ℂ) ^ (n * 2) = 1 := by
    rw [Nat.mul_comm n 2, pow_mul]
    norm_num
  ring_nf <;> simp only [hsign, mul_one]

private theorem e623i_sum (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) : Summable (ch6Term a b 0 q) := by
  have hn := qPochhammerInfinity_ne_zero_of_finiteQPoch (-b*q) q hq
    (e623i_ne b q hb)
  obtain ⟨C,hC⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-b*q) q hq hn
  apply ((summable_eTerm q (-a) hq).norm.mul_left C).of_norm_bounded
  intro n
  rw [e623i_term, div_eq_mul_inv, norm_mul]
  calc
    _ ≤ ‖eTerm q (-a) n‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
    _ = _ := by ring

private noncomputable def e623i_K (a b q : ℂ) (n m : ℕ) : ℂ :=
  eTerm q (-a) n * eTerm q (-b) m * q^(n*m)

private theorem e623i_Ksum (a b q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => e623i_K a b q p.1 p.2) := by
  have ha := summable_eTerm q (-a) hq
  have hb := summable_eTerm q (-b) hq
  apply (ha.norm.mul_of_nonneg hb.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
  rintro ⟨n,m⟩
  rw [e623i_K,norm_mul,norm_mul,norm_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (pow_le_one₀ (norm_nonneg q) hq.le : ‖q‖^(n*m) ≤ 1)
    (mul_nonneg (norm_nonneg (eTerm q (-a) n)) (norm_nonneg (eTerm q (-b) m)))

private theorem e623i_row (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (n : ℕ) :
    (∑' m : ℕ, e623i_K a b q n m) =
      qPochhammerInfinity (-b*q) q * ch6Term a b 0 q n := by
  calc
    (∑' m : ℕ, e623i_K a b q n m) =
        eTerm q (-a) n * eSeries q (-b*q^n) := by
      unfold eSeries
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      unfold e623i_K eTerm
      rw [mul_pow, pow_mul]
      ring
    _ = _ := by
      rw [eSeries_eq q (-b*q^n) hq, e623i_term]
      rw [show (-b*q^n)*q=(-b*q)*q^n by ring]
      rw [qPochhammerInfinity_eq_finite_mul_shift (-b*q) q hq n]
      have hne : Upstream.finiteQPoch (-(b*q)) q n ≠ 0 := by
        simpa only [neg_mul] using e623i_ne b q hb n
      field_simp [e623i_ne b q hb n, hne] <;> ring

private theorem e623i_sym (a b q : ℂ) (hq : ‖q‖ < 1)
    (ha : ∀ k : ℕ, 1+a*q^(k+1) ≠ 0)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    qPochhammerInfinity (-b*q) q * ch6G a b 0 q =
      qPochhammerInfinity (-a*q) q * ch6G b a 0 q := by
  have hs := e623i_Ksum a b q hq
  have ht := e623i_Ksum b a q hq
  have hi := (hs.hasSum.prod_fiberwise fun n => (hs.prod_factor n).hasSum).tsum_eq
  have hj := (ht.hasSum.prod_fiberwise fun n => (ht.prod_factor n).hasSum).tsum_eq
  have hswap : (∑' p : ℕ × ℕ, e623i_K a b q p.1 p.2) =
      ∑' p : ℕ × ℕ, e623i_K b a q p.1 p.2 := by
    calc
      _ = ∑' p : ℕ × ℕ, e623i_K a b q p.2 p.1 :=
        ((Equiv.prodComm ℕ ℕ).tsum_eq (fun p : ℕ × ℕ => e623i_K a b q p.1 p.2)).symm
      _ = _ := by
        apply tsum_congr
        intro p
        unfold e623i_K
        rw [Nat.mul_comm p.2 p.1]
        ring
  unfold ch6G
  rw [← tsum_mul_left, ← tsum_mul_left]
  calc
    _ = ∑' n : ℕ, ∑' m : ℕ, e623i_K a b q n m :=
      tsum_congr fun n => (e623i_row a b q hq hb n).symm
    _ = _ := hi.trans (hswap.trans (hj.symm.trans
      (tsum_congr fun n => e623i_row b a q hq ha n)))

private theorem e623i_front (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q (n+1) =
      (1-x)*Upstream.finiteQPoch (x*q) q n := by
  induction n with
  | zero => simp [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ x q (n+1), ih,
      Upstream.finiteQPoch_succ (x*q) q n, pow_succ]
    ring

private theorem e623i_shift (b q : ℂ)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) (k : ℕ) :
    1+(b*q)*q^(k+1) ≠ 0 := by
  rw [show (b*q)*q^(k+1)=b*q^(k+1+1) by rw [pow_succ']; ring]
  exact hb (k+1)

private theorem e623i_rec (a b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1+b*q^(k+1) ≠ 0) :
    (1+b*q)*(ch6G a b 0 q-ch6G (a*q) b 0 q) =
      a*q*ch6G (a*q) (b*q) 0 q := by
  have hs := e623i_sum a b q hq hb
  have ht := e623i_sum (a*q) b q hq hb
  unfold ch6G
  rw [← hs.tsum_sub ht, (hs.sub ht).tsum_eq_zero_add]
  have hz : ch6Term a b 0 q 0-ch6Term (a*q) b 0 q 0=0 := by
    simp [ch6Term,qPoch]
  rw [hz, zero_add, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hqf := eulerPochhammerFactor_ne_zero q hq n
  have hfront := e623i_front (-b*q) q n
  rw [show 1-(-b*q)=1+b*q by ring,
    show (-b*q)*q=(-(b*q))*q by ring] at hfront
  have hneg (x : ℂ) (j : ℕ) : (-x)^j = (-1 : ℂ)^j * x^j := by
    rw [← mul_pow, neg_one_mul]
  have hb0 : 1+b*q ≠ 0 := by simpa using hb 0
  have hqf' : 1-q*q^n ≠ 0 := hqf
  have hB := e623i_ne (b*q) q (e623i_shift b q hb) n
  have hD := finiteEulerPochhammer_ne_zero q hq n
  simp only [e623i_term,eTerm,hneg a,hneg (a*q)]
  rw [tri_succ, pow_add, Upstream.finiteQPoch_succ q q n, hfront]
  simp only [mul_pow, pow_succ a, pow_succ q, pow_succ (-(1:ℂ))]
  field_simp [hD,hB,hb0,hqf'] <;> ring

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes
open RNotes.PartII.Chapter07.EulerExpansion
open scoped BigOperators
theorem solution (a b q : ℂ) (hq : ‖q‖ < 1) (ha : ∀ k : ℕ, 1 + a * q ^ (k + 1) ≠ 0) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hG : ch6G (a * q) b 0 q ≠ 0) (hB : ch6G b (a * q) 0 q ≠ 0) (hBshift : ch6G (b * q) (a * q) 0 q ≠ 0) :
    Summable (ch6Term a b 0 q) ∧
    ch6G a b 0 q / ch6G (a * q) b 0 q = 1 + a * q * ch6G (b * q) (a * q) 0 q / ch6G b (a * q) 0 q ∧
    ch6G a b 0 q / ch6G (a * q) b 0 q =
      1 + a * q / (ch6G b (a * q) 0 q / ch6G (b * q) (a * q) 0 q) := by
  have ha' := e623i_shift a q ha
  have hb' := e623i_shift b q hb
  have h1 := e623i_sym (a*q) b q hq ha' hb
  have h2 := e623i_sym (a*q) (b*q) q hq ha' hb'
  have hr := e623i_rec a b q hq hb
  have hp := qPochhammerInfinity_one_step (-b*q) q hq
  rw [show 1-(-b*q)=1+b*q by ring,
    show (-b*q)*q=(-(b*q))*q by ring] at hp
  have hn := qPochhammerInfinity_ne_zero_of_finiteQPoch (-(b*q)*q) q hq
    (e623i_ne (b*q) q hb')
  have he : (ch6G a b 0 q-ch6G (a*q) b 0 q)*ch6G b (a*q) 0 q =
      a*q*ch6G (b*q) (a*q) 0 q*ch6G (a*q) b 0 q := by
    have hb0 : 1+b*q ≠ 0 := by simpa using hb 0
    apply (mul_left_cancel₀ (mul_ne_zero hb0 hn))
    rw [hp] at h1
    linear_combination (qPochhammerInfinity (-(b*q)*q) q * ch6G b (a*q) 0 q) * hr -
      (a*q*ch6G (b*q) (a*q) 0 q) * h1 +
      (a*q*ch6G b (a*q) 0 q) * h2
  have hf : ch6G a b 0 q / ch6G (a*q) b 0 q =
      1+a*q*ch6G (b*q) (a*q) 0 q/ch6G b (a*q) 0 q := by
    field_simp [hG,hB] <;>
      (try rw [show q*b = b*q by ring]) <;> linear_combination he
  refine ⟨e623i_sum a b q hq hb,hf,?_⟩
  rw [hf]
  field_simp [hB,hBshift] <;>
    (try rw [show q*b = b*q by ring]) <;> ring
