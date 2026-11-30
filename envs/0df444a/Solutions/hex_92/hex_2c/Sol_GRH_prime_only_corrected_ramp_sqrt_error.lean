-- Prove2me | solution 1 for GRH.prime_only_corrected_ramp_sqrt_error
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:14:03.609954+00:00
-- url     : https://prove2.me/submissions/73c785a7-745a-428b-96ea-a09052d03476

import Mathlib

open Finset ArithmeticFunction Filter
open scoped Topology

private noncomputable def mass (u : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n + 1), u j

private noncomputable def moment (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range (n + 1), u j / (j : ℝ)

private lemma squareRootStep {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt x * (1 / x - 1 / y) ≤ 2 * (1 / Real.sqrt x - 1 / Real.sqrt y) := by
  have step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      a * (1 / a^2 - 1 / b^2) ≤ 2 * (1 / a - 1 / b) := by
    have h : 0 ≤ (b-a)^2 / (a*b^2) := by positivity
    have e : 2*(1/a-1/b)-a*(1/a^2-1/b^2) = (b-a)^2/(a*b^2) := by
      field_simp; ring
    linarith only [h, e]
  simpa only [Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] using
    step (Real.sqrt x) (Real.sqrt y) (Real.sqrt_pos.2 hx) (Real.sqrt_pos.2 hy)

private lemma finiteRampBound (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, mass u n ≤ C * Real.sqrt n) (k : ℕ) (hk : 1 ≤ k) :
    ∀ N, k ≤ N → mass u k + k * (moment u N - moment u k) ≤ 2*C*Real.sqrt k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have invariant (N : ℕ) (hkN : k ≤ N) :
      mass u k + k*(moment u N-moment u k) ≤
        k*(mass u N / N) + 2*C*k*(1/Real.sqrt k - 1/Real.sqrt N) := by
    induction N, hkN using Nat.le_induction with
    | base => simp; field_simp; exact le_rfl
    | succ n hkn ih =>
      have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hs : (0:ℝ) < (n+1:ℕ) := by positivity
      have hd : 0 ≤ 1/(n:ℝ) - 1/(n+1:ℕ) := by
        apply sub_nonneg.mpr
        exact one_div_le_one_div_of_le hn (by exact_mod_cast Nat.le_succ n)
      have hb := mul_le_mul_of_nonneg_right (hm n) hd
      have he := mul_le_mul_of_nonneg_left (squareRootStep hn hs) hC
      have hb' : mass u n * (1/(n:ℝ)-1/(n+1:ℕ)) ≤
          2*C*(1/Real.sqrt n-1/Real.sqrt (n+1:ℕ)) := by linarith only [hb, he]
      have scaled := mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg k)
      have mnext : mass u (n+1) = mass u n + u (n+1) := sum_range_succ _ _
      have hnext : moment u (n+1) = moment u n + u (n+1)/(n+1:ℕ) := sum_range_succ _ _
      rw [mnext, hnext]
      simp only [div_eq_mul_inv] at scaled ih ⊢
      linarith only [scaled, ih]
  intro N hkN
  have pos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hm N) pos.le) (Nat.cast_nonneg k)
  rw [mul_div_assoc, Real.sqrt_div_self'] at h
  have hkident : (k:ℝ)*(1/Real.sqrt k)=Real.sqrt k := by simpa [div_eq_mul_inv] using (Real.div_sqrt (x := (k:ℝ)))
  have hnon : 0 ≤ C*(k:ℝ)*(1/Real.sqrt N) := by positivity
  have hc := congrArg (fun z : ℝ => (2*C)*z) hkident
  linarith only [invariant N hkN, h, hnon, hc]

private lemma infiniteRampBound (u : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ n, mass u n ≤ C*Real.sqrt n) (hs : Summable (fun n : ℕ => u n/n))
    (k : ℕ) (hk : 1 ≤ k) :
    mass u k + k*((∑' n : ℕ, u n/n) - moment u k) ≤ 2*C*Real.sqrt k := by
  have lim : Tendsto (moment u) atTop (𝓝 (∑' n : ℕ, u n/n)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  apply le_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul (lim.sub_const (moment u k))))
  filter_upwards [eventually_ge_atTop k] with N hN using finiteRampBound u hC hm k hk N hN

private noncomputable def higherWeight (n : ℕ) : ℝ := if n.Prime then 0 else vonMangoldt n

private lemma weight_nonneg (n : ℕ) : 0 ≤ higherWeight n := by
  unfold higherWeight; split_ifs <;> simp [vonMangoldt_nonneg]

private lemma weight_sum (N : ℕ) : mass higherWeight N = Chebyshev.psi N - Chebyshev.theta N := by
  have hset : Icc 0 N = range (N+1) := by ext n; simp
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast,
    hset, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl; intro n _
  by_cases hp : n.Prime
  · simp [higherWeight, hp, vonMangoldt_apply_prime hp]
  · simp [higherWeight, hp]

private lemma weight_summable : Summable (fun n : ℕ => higherWeight n/n) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  apply h.congr; intro n
  simp [higherWeight, ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n:ZMod 1) 0]

theorem solution : ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℕ → ℝ), (∀ n, |b n| ≤ 1) →
    let u : ℕ → ℝ := fun n => (if n.Prime then 0 else vonMangoldt n) * b n
    Summable (fun n : ℕ => u n/n) ∧ ∀ (k : ℕ), 1 ≤ k → ∀ c : ℝ,
      |((∑ n ∈ range (k+1), vonMangoldt n * b n * max ((k:ℝ)/n-1) 0) + (k:ℝ)*c) -
        ((∑ n ∈ range (k+1) with n.Prime, vonMangoldt n * b n * max ((k:ℝ)/n-1) 0) +
          (k:ℝ)*(c + ∑' n : ℕ, u n/n))| ≤ K*Real.sqrt k := by
  obtain ⟨C, hmass⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let A := max C 0
  have hA : 0 ≤ A := le_max_right _ _
  refine ⟨2*A, by positivity, ?_⟩
  intro b hb
  let u := fun n : ℕ => higherWeight n * b n
  change Summable (fun n : ℕ => u n/n) ∧ _
  have hu (n : ℕ) : |u n| ≤ higherWeight n := by
    rw [show |u n| = higherWeight n * |b n| by simp [u, abs_mul, abs_of_nonneg (weight_nonneg n)]]
    simpa using mul_le_mul_of_nonneg_left (hb n) (weight_nonneg n)
  have hs : Summable (fun n : ℕ => u n/n) := by
    apply Summable.of_norm_bounded weight_summable
    intro n; simpa [Real.norm_eq_abs, abs_div] using div_le_div_of_nonneg_right (hu n) (Nat.cast_nonneg n)
  have prefixBound (N : ℕ) : |mass u N| ≤ A*Real.sqrt N := calc
    _ ≤ ∑ n ∈ range (N+1), |u n| := abs_sum_le_sum_abs _ _
    _ ≤ mass higherWeight N := sum_le_sum fun n _ => hu n
    _ = Chebyshev.psi N - Chebyshev.theta N := weight_sum N
    _ ≤ C*Real.sqrt N := hmass N
    _ ≤ A*Real.sqrt N := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  refine ⟨hs, ?_⟩; intro k hk c
  have positive := infiniteRampBound u hA (fun n => (abs_le.mp (prefixBound n)).2) hs k hk
  have hmneg (N : ℕ) : mass (fun n => -u n) N = -mass u N := by simp [mass]
  have hsneg : Summable (fun n : ℕ => -u n/n) := by simpa only [neg_div] using hs.neg
  have negative := infiniteRampBound (fun n => -u n) hA
    (fun n => by rw [hmneg]; linarith [(abs_le.mp (prefixBound n)).1]) hsneg k hk
  simp only [hmneg, moment, neg_div, tsum_neg, sum_neg_distrib] at negative
  change mass u k + k*((∑' n : ℕ, u n/n) - ∑ n ∈ range (k+1), u n/n) ≤ _ at positive
  have hzero : u 0 = 0 := by simp [u, higherWeight]
  have heq : (∑ n ∈ range (k+1), vonMangoldt n * b n * max ((k:ℝ)/n-1) 0) -
      (∑ n ∈ range (k+1) with n.Prime, vonMangoldt n * b n * max ((k:ℝ)/n-1) 0) =
      k*(∑ n ∈ range (k+1), u n/n) - mass u k := by
    rw [sum_filter, ← sum_sub_distrib, mul_sum, mass, ← sum_sub_distrib]
    apply sum_congr rfl; intro n hn
    by_cases hp : n.Prime
    · simp [hp, u, higherWeight]
    · by_cases hz : n=0
      · subst n; simp [hzero]
      · have hnk : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by simpa only [mem_range, Nat.lt_succ_iff] using hn)
        have hnpos : (0:ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hz)
        have hmax : 0 ≤ (k:ℝ)/n-1 := sub_nonneg.mpr ((one_le_div hnpos).mpr hnk)
        simp only [hp, ↓reduceIte, sub_zero, max_eq_left hmax, u, higherWeight]
        ring
  change |(_ + (k:ℝ)*c) - (_ + (k:ℝ)*(c + ∑' n : ℕ, u n/n))| ≤ _
  exact abs_le.mpr ⟨by linarith only [heq, positive], by linarith only [heq, negative]⟩
