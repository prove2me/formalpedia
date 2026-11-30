-- Prove2me | solution 1 for GRH.sifted_outer_semiprime_coefficients_and_exact_signed_selection
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:03:15.669005+00:00
-- url     : https://prove2.me/submissions/d41c990e-578c-45ca-bdc6-ad0b74af5602

import Definitions.hex_06.hex_d1.Def_GRH_SquareDivisorSieve
import Theorems.hex_4c.hex_9e.Thm_GRH_balanced_moebius_product_coefficients_on_rough_multiples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset GRH.BalancedMoebius GRH.RoughMoebiusPairs GRH.SquareDivisorSieve
open scoped Classical

private theorem survives {p V N n : ℕ} (lower : N/p < n) (upper : n ≤ N)
    (avoids : ¬p ∣ n) : n ∈ Ioc 0 N \ removed p V N := by
  apply mem_sdiff.mpr
  refine ⟨mem_Ioc.mpr ⟨(Nat.zero_le _).trans_lt lower, upper⟩, ?_⟩
  intro gone
  rcases mem_union.mp gone with base | image
  · exact (not_le.mpr lower) (mem_Ioc.mp (mem_filter.mp base).1).2
  · obtain ⟨m, _, hm⟩ := mem_image.mp image
    exact avoids ⟨m, hm.symm⟩

private theorem large_product {V r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (vr : V < r) (vs : V < s) : rough V (r*s) := by
  intro d hd h
  rcases hd.dvd_mul.mp h with h | h
  · simpa [(Nat.prime_dvd_prime_iff_eq hd hr).mp h] using vr
  · simpa [(Nat.prime_dvd_prime_iff_eq hd hs).mp h] using vs

private theorem outer_weight {q : ℕ} (a : ZMod q) {p V N b r s : ℕ} (P : List ℕ)
    (primes : ∀ d ∈ P, Nat.Prime d) (hp : p.Prime) (pv : p ≤ V)
    (good : Squarefree b) (bpos : 0 < b) (bv : b ≤ V) (pb : ¬p ∣ b)
    (hr : r.Prime) (hs : s.Prime) (rs : r ≠ s) (vr : V < r) (vs : V < s)
    (lo : N/p < b*(r*s)) (hi : b*(r*s) ≤ N) (hit : ((b*(r*s):ℕ):ZMod q)=a) :
    b*(r*s) ∈ Ioc 0 N \ removed p V N ∧ sift P (b*(r*s)) ∧ term a V (b*(r*s))=2*mu b := by
  have rsCop := (Nat.coprime_primes hr hs).mpr rs
  have bc : b.Coprime (r*s) := by
    apply Nat.Coprime.mul_right
    · exact (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bpos (bv.trans_lt vr))).symm
    · exact (hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt bpos (bv.trans_lt vs))).symm
  have roughRS := large_product hr hs vr vs
  have avoids : ¬p ∣ b*(r*s) := fun h => (hp.dvd_mul.mp h).elim pb
    (fun h' => (not_lt_of_ge pv) (roughRS p hp h'))
  have sf := (Nat.squarefree_mul bc).2 ⟨good, (Nat.squarefree_mul rsCop).2 ⟨hr.squarefree, hs.squarefree⟩⟩
  have big : V < b*(r*s) := by
    calc V < r := vr
         _ ≤ r*s := by simpa using Nat.mul_le_mul_left r hs.one_le
         _ ≤ b*(r*s) := by simpa using Nat.mul_le_mul_right (r*s) bpos
  have rad_le : rad b ≤ V := by simpa [rad, Nat.prod_primeFactors_of_squarefree good] using bv
  have coeff := GRH.balanced_moebius_product_coefficients_on_rough_multiples.2.1 V b (r*s)
    bpos.ne' roughRS bc rad_le big
  have m : mu (r*s) = 1 := by
    simp [mu, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime rsCop,
      ArithmeticFunction.moebius_apply_prime hr, ArithmeticFunction.moebius_apply_prime hs]
  refine ⟨survives lo hi avoids, ?_, ?_⟩
  · intro d hd
    simpa only [pow_two] using Nat.squarefree_iff_prime_squarefree.mp sf d (primes d hd)
  · rw [term, if_pos hit, coeff, m]
    ring

private theorem select_weight {β : Type*} [DecidableEq β] (A S T : Finset β)
    (w : β → ℝ) (m : ℕ) (hS : S ⊆ A) (hT : T ⊆ A) (apart : Disjoint S T)
    (mass : ∑ x ∈ S, w x = (m:ℝ)) (negative : ∀ x ∈ T, w x = -2)
    (enough : m/2 ≤ T.card) : ∃ U ⊆ T, U.card=m/2 ∧
      (∑ x ∈ A, w x) - (∑ x ∈ A \ (S ∪ U), w x) = ((m%2:ℕ):ℝ) := by
  obtain ⟨U, UT, hc⟩ := exists_subset_card_eq enough
  have su : Disjoint S U := apart.mono_right UT
  have sub : S ∪ U ⊆ A := union_subset hS (fun x hx => hT (UT hx))
  have split := sum_sdiff sub (f := w)
  rw [sum_union su, mass] at split
  have wu : ∑ x ∈ U, w x = (U.card:ℝ)*(-2) := by
    calc ∑ x ∈ U, w x = ∑ _x ∈ U, (-2:ℝ) := sum_congr rfl (fun x hx => negative x (UT hx))
         _ = _ := by simp
  rw [wu, hc] at split
  have parity : ((m%2:ℕ):ℝ) + 2*((m/2:ℕ):ℝ) = (m:ℝ) := by exact_mod_cast Nat.mod_add_div m 2
  exact ⟨U, UT, hc, by linarith⟩

theorem solution :
    (∀ {q : ℕ} (a : ZMod q) {p V N b r s : ℕ} (P : List ℕ),
      (∀ d ∈ P, Nat.Prime d) → p.Prime → p ≤ V → Squarefree b → 0 < b → b ≤ V → ¬p ∣ b →
      r.Prime → s.Prime → r ≠ s → V < r → V < s → N/p < b*(r*s) → b*(r*s) ≤ N →
      ((b*(r*s):ℕ):ZMod q)=a → b*(r*s) ∈ Ioc 0 N \ removed p V N ∧ sift P (b*(r*s)) ∧
      term a V (b*(r*s))=2*mu b) ∧
    (∀ (q : ℕ) [NeZero q] (a : ZMod q) (p V N : ℕ) (P : List ℕ) (S T : Finset ℕ) (m : ℕ),
      let A := Ioc 0 N \ removed p V N
      let w := fun n => if sift P n then term a V n else 0
      S ⊆ A → T ⊆ A → Disjoint S T → (∑ n ∈ S, w n) = (m:ℝ) →
      (∀ n ∈ T, w n = -2) → m/2 ≤ T.card → ∃ U ⊆ T, U.card=m/2 ∧
      siftRetained q a p V N P - ((∑ n ∈ A \ (S ∪ U), w n) -
        (mainTerm q N V V - rejectedMain q N V P)) = ((m%2:ℕ):ℝ)) := by
  refine ⟨@outer_weight, ?_⟩
  intro q _ a p V N P S T m A w hS hT apart mass negative enough
  obtain ⟨U, UT, hc, eq⟩ := select_weight A S T w m hS hT apart mass negative enough
  refine ⟨U, UT, hc, ?_⟩
  change ((∑ n ∈ A, w n) - _) - ((∑ n ∈ A \ (S ∪ U), w n) - _) = _
  linarith only [eq]
