-- Prove2me | solution 1 for erdos51_totient_deletion_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:34:01.104968+00:00
-- url     : https://prove2.me/submissions/ebdfcee0-107f-4558-84ea-d94bc72525c1

import Mathlib

open Filter
open scoped Nat

theorem solution
    (h1 : ∀ (K c : ℕ) (S : Finset ℕ), 0 < c → c.primeFactors ⊆ S →
      K * φ c ≤ c → K * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p)
    (h2 : ∀ K : ℕ, ∃ n : ℕ, K < φ n ∧
      ∀ c ∈ (φ n).divisors, c < K * φ c →
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p - 1 ∣ φ n) →
        c.primeFactors ⊆ S → c * (∏ p ∈ S, (p - 1)) = φ n →
        (∀ p ∈ S, ¬ (c * (p - 1)).primeFactors ⊆ S.erase p) →
        K * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p) :
    ∃ A : Set ℕ, ∃ n : A → ℕ,
      A.Infinite ∧
      (∀ a : A, IsLeast (Nat.totient ⁻¹' {(a : ℕ)}) (n a)) ∧
      Tendsto (fun a : A => (n a : ℝ) / (a : ℝ)) atTop atTop := by
  have realize : ∀ {c : ℕ} {S : Finset ℕ}, 0 < c →
      (∀ p ∈ S, Nat.Prime p) → c.primeFactors ⊆ S →
      φ (c * ∏ p ∈ S, p) = c * ∏ p ∈ S, (p - 1) := by
    intro c S hc hs hsub
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hs p hp).pos
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_mul hc.ne' hpos.ne',
      Nat.primeFactors_prod hs, Finset.union_eq_right.mpr hsub, Nat.mul_div_cancel _ hpos]
  have no_deletion : ∀ {c : ℕ} {S : Finset ℕ}, 0 < c →
      (∀ p ∈ S, Nat.Prime p) →
      (∀ m, φ m = c * (∏ p ∈ S, (p - 1)) → c * (∏ p ∈ S, p) ≤ m) →
      ∀ p ∈ S, ¬ (c * (p - 1)).primeFactors ⊆ S.erase p := by
    intro c S hc hs hmin p hp hsub
    have hp1 := (hs p hp).one_lt
    have ht : ∀ q ∈ S.erase p, Nat.Prime q :=
      fun q hq => hs q (Finset.mem_erase.mp hq).2
    have hpos : 0 < ∏ q ∈ S.erase p, q := Finset.prod_pos fun q hq => (ht q hq).pos
    have hle := hmin (c * (p - 1) * ∏ q ∈ S.erase p, q) (by
      rw [realize (Nat.mul_pos hc (by omega)) ht hsub, mul_assoc,
        Finset.mul_prod_erase S (fun q => q - 1) hp])
    rw [← Finset.mul_prod_erase S (fun q => q) hp, ← mul_assoc] at hle
    exact (Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left
      (Nat.sub_lt (hs p hp).pos Nat.one_pos) hc) hpos).not_ge hle
  have witness : ∀ K : ℕ, ∃ a m : ℕ, K < a ∧ IsLeast (φ ⁻¹' {a}) m ∧ K * a ≤ m := by
    intro K
    obtain ⟨n, hn, htest⟩ := h2 K
    have hex : ∃ m, φ m = φ n := ⟨n, rfl⟩
    let m := Nat.find hex
    have hm : φ m = φ n := Nat.find_spec hex
    have hleast : ∀ k, φ k = φ n → m ≤ k := fun _ hk => Nat.find_min' hex hk
    refine ⟨φ n, m, hn, ⟨hm, fun {_} hk => hleast _ hk⟩, ?_⟩
    have ha : 0 < φ n := Nat.zero_lt_of_lt hn
    have hmpos : 0 < m := Nat.totient_pos.mp (hm.symm ▸ ha)
    let S := m.primeFactors
    let c := m / ∏ p ∈ S, p
    have hfac : c * (∏ p ∈ S, p) = m := Nat.div_mul_cancel (Nat.prod_primeFactors_dvd m)
    have heq : c * (∏ p ∈ S, (p - 1)) = φ n :=
      (Nat.totient_eq_div_primeFactors_mul m).symm.trans hm
    have hc : 0 < c := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at heq; omega
    have hsub : c.primeFactors ⊆ S :=
      Nat.primeFactors_mono (dvd_of_mul_right_eq _ hfac) hmpos.ne'
    have hs : ∀ p ∈ S, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have hprod : K * (∏ p ∈ S, (p - 1)) ≤ ∏ p ∈ S, p := by
      rcases le_or_gt (K * φ c) c with hd | hd
      · exact h1 K c S hc hsub hd
      apply htest c (Nat.mem_divisors.mpr ⟨dvd_of_mul_right_eq _ heq, ha.ne'⟩) hd S
        (fun p hp => ⟨hs p hp, ?_⟩) hsub heq
      · apply no_deletion hc hs
        intro k hk
        rw [hfac]
        exact hleast k (hk.trans heq)
      · exact dvd_trans (Finset.dvd_prod_of_mem (fun q => q - 1) hp) (dvd_of_mul_left_eq _ heq)
    calc
      K * φ n = c * (K * ∏ p ∈ S, (p - 1)) := by rw [← heq, mul_left_comm]
      _ ≤ c * (∏ p ∈ S, p) := Nat.mul_le_mul_left _ hprod
      _ = m := hfac
  choose a m ha hleast hbound using witness
  have hinf : (Set.range a).Infinite :=
    Set.infinite_of_forall_exists_gt fun k => ⟨a k, ⟨k, rfl⟩, ha k⟩
  let i : Set.range a → ℕ := fun x => x.property.choose
  have hi : ∀ x : Set.range a, a (i x) = x.val := fun x => x.property.choose_spec
  refine ⟨Set.range a, fun x => m (i x), hinf, ?_, ?_⟩
  · intro x
    rw [← hi x]
    exact hleast (i x)
  rw [tendsto_atTop]
  intro b
  obtain ⟨K, hK⟩ := exists_nat_gt b
  obtain ⟨z, hz, hzbig⟩ := hinf.exists_gt (∑ j ∈ Finset.range K, a j)
  rw [eventually_atTop]
  refine ⟨⟨z, hz⟩, ?_⟩
  intro x hx
  have hix : K ≤ i x := by
    by_contra! h
    have hsum : a (i x) ≤ ∑ j ∈ Finset.range K, a j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    rw [hi x] at hsum
    exact hzbig.not_ge (le_trans (show z ≤ x.val from hx) hsum)
  have hpos : 0 < x.val := hi x ▸ Nat.zero_lt_of_lt (ha (i x))
  have hnat : K * x.val ≤ m (i x) := by
    rw [← hi x]
    exact (Nat.mul_le_mul_right _ hix).trans (hbound (i x))
  apply hK.le.trans
  rw [le_div_iff₀ (show (0 : ℝ) < x.val by exact_mod_cast hpos)]
  exact_mod_cast hnat
