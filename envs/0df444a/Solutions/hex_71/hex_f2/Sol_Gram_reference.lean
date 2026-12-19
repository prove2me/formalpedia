-- Prove2me | solution 1 for Gram.reference
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:51:19.324483+00:00
-- url     : https://prove2.me/submissions/fc20fd37-fee9-4674-9fe3-2e94b0d2004d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
import Theorems.hex_38.hex_3f.Thm_gauss_quadrature_moments
set_option autoImplicit false
open Gram Finset

theorem solution (I : Type) [Fintype I] [Nonempty I] (k : ℕ) (hk : 2 ≤ k) :
    ∃ (S : Type) (_ : Fintype S) (w : S → ℝ) (Z : S → I → ℝ),
      (∀ s, 0 ≤ w s) ∧ ∀ x, form (2*k) w Z x = (∑ i, x i ^ 2)^k := by
  classical
  -- Gaussian moment function
  let g : ℕ → ℝ := fun j => if j % 2 = 0 then ((j.factorial : ℝ) / (2 ^ (j / 2) * ((j / 2).factorial : ℝ))) else 0
  have g_odd : ∀ j, j % 2 = 1 → g j = 0 := by
    intro j hj
    have : ¬ (j % 2 = 0) := by omega
    simp [g, this]
  have g_even : ∀ p, g (2 * p) = ((2 * p).factorial : ℝ) / ((p.factorial : ℝ) * 2 ^ p) := by
    intro p
    have h1 : (2 * p) % 2 = 0 := by omega
    have h2 : (2 * p) / 2 = p := by omega
    simp only [g, h1, h2, if_true]
    rw [mul_comm ((2:ℝ)^p)]
  have g_pos : 0 < g (2 * k) := by
    rw [g_even]; positivity
  -- sum over even indices
  have even_sum : ∀ (n : ℕ) (t : ℕ → ℝ), (∀ j, j % 2 = 1 → t j = 0) →
      ∑ j ∈ range (2 * n + 1), t j = ∑ p ∈ range (n + 1), t (2 * p) := by
    intro n t ht
    induction n with
    | zero => simp
    | succ n ih =>
      have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
      rw [e, sum_range_succ, sum_range_succ, ih, sum_range_succ (fun p => t (2 * p)) (n+1)]
      have : t (2 * n + 1) = 0 := ht _ (by omega)
      rw [this]
      have e2 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
      rw [e2]; ring
  -- convolution identity
  have conv : ∀ (m : ℕ) (x0 r : ℝ),
      ∑ j ∈ range (m + 1), (x0 ^ j * g j) * (g (m - j) * r ^ ((m - j) / 2)) * (m.choose j : ℝ)
        = g m * (x0 ^ 2 + r) ^ (m / 2) := by
    intro m x0 r
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · rw [even_sum n (fun j => (x0 ^ j * g j) * (g (2 * n - j) * r ^ ((2 * n - j) / 2)) * ((2 * n).choose j : ℝ))]
      · have h2 : (2 * n) / 2 = n := by omega
        rw [h2, add_pow, mul_sum]
        refine sum_congr rfl ?_
        intro p hp
        have hpn : p ≤ n := by simpa [Nat.lt_succ_iff] using hp
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hpn
        have e1 : 2 * (p + q) - 2 * p = 2 * q := by omega
        have e2 : (2 * (p + q) - 2 * p) / 2 = q := by omega
        have e3 : p + q - p = q := by omega
        simp only [e1, e2, e3]
        rw [g_even p, g_even q, g_even (p + q)]
        have c1 : ((2 * (p + q)).choose (2 * p) : ℝ) * ((2 * p).factorial : ℝ) * ((2 * q).factorial : ℝ)
            = ((2 * (p + q)).factorial : ℝ) := by
          have := Nat.choose_mul_factorial_mul_factorial (show 2 * p ≤ 2 * (p + q) by omega)
          rw [e1] at this
          exact_mod_cast this
        have c2 : ((p + q).choose p : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ) = ((p + q).factorial : ℝ) := by
          have := Nat.choose_mul_factorial_mul_factorial (show p ≤ p + q by omega)
          rw [e3] at this
          exact_mod_cast this
        have hf1 : (0:ℝ) < (p.factorial : ℝ) := by positivity
        have hf2 : (0:ℝ) < (q.factorial : ℝ) := by positivity
        have hf3 : (0:ℝ) < ((2*p).factorial : ℝ) := by positivity
        have hf4 : (0:ℝ) < ((2*q).factorial : ℝ) := by positivity
        have hf5 : (0:ℝ) < ((p+q).factorial : ℝ) := by positivity
        have key : ((2 * (p + q)).choose (2 * p) : ℝ) = ((2 * (p + q)).factorial : ℝ) / (((2 * p).factorial : ℝ) * ((2 * q).factorial : ℝ)) := by
          rw [← c1]; field_simp
        have key2 : ((p + q).choose p : ℝ) = ((p + q).factorial : ℝ) / ((p.factorial : ℝ) * (q.factorial : ℝ)) := by
          rw [← c2]; field_simp
        rw [key, key2, pow_mul]
        field_simp
        rw [show 2 * q / 2 = q by omega]
        ring
      · intro j hj
        have : g j = 0 := g_odd j hj
        simp [this]
    · have h0 : g (2 * n + 1) = 0 := g_odd _ (by omega)
      rw [h0, zero_mul]
      refine sum_eq_zero ?_
      intro j hj
      by_cases hj2 : j % 2 = 1
      · simp [g_odd j hj2]
      · have hjl : j < 2 * n + 1 + 1 := by simpa using hj
        have : (2 * n + 1 - j) % 2 = 1 := by omega
        simp [g_odd _ this]
  -- one dimensional quadrature
  obtain ⟨S1, hS1, w1, a1, hw1, hmom⟩ := gauss_quadrature_moments k
  -- symmetrization
  let S2 : Type := Bool × S1
  let w2 : S2 → ℝ := fun c => w1 c.2 / 2
  let a2 : S2 → ℝ := fun c => if c.1 then a1 c.2 else - a1 c.2
  have hw2 : ∀ c, 0 ≤ w2 c := fun c => by have := hw1 c.2; simp only [w2]; positivity
  have mom2 : ∀ j, j ≤ 2 * k → ∑ c : S2, w2 c * a2 c ^ j = g j := by
    intro j hj
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w2, a2, if_true, Bool.false_eq_true, if_false]
    rcases Nat.even_or_odd' j with ⟨p, rfl | rfl⟩
    · rw [g_even]
      have hp : p ≤ k := by omega
      rw [← hmom p hp, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro s _
      rw [Even.neg_pow ⟨p, by ring⟩]; ring
    · rw [g_odd _ (by omega)]
      rw [← sum_add_distrib.symm.symm]
      refine sum_eq_zero ?_
      intro s _
      rw [Odd.neg_pow ⟨p, rfl⟩]; ring
  have main : ∀ (n : ℕ) (x : Fin n → ℝ) (m : ℕ), m ≤ 2 * k →
      ∑ s : Fin n → S2, (∏ i, w2 (s i)) * (∑ i, a2 (s i) * x i) ^ m
        = g m * (∑ i, x i ^ 2) ^ (m / 2) := by
    intro n
    induction n with
    | zero =>
      intro x m hm
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp [g]
      · rcases Nat.even_or_odd' m with ⟨p, rfl | rfl⟩
        · have hp : 0 < p := by omega
          have : 2 * p / 2 = p := by omega
          simp [this, hp.ne', zero_pow (show 2 * p ≠ 0 by omega)]
        · simp [g_odd _ (show (2 * p + 1) % 2 = 1 by omega)]
    | succ n ih =>
      intro x m hm
      have hsum : ∀ F : (Fin (n + 1) → S2) → ℝ,
          ∑ s : Fin (n + 1) → S2, F s = ∑ c : S2, ∑ t : Fin n → S2, F (Fin.cons c t) := by
        intro F
        rw [← Fintype.sum_prod_type']
        exact (Fintype.sum_equiv (Fin.consEquiv (fun _ => S2)) _ _ (fun _ => rfl)).symm
      rw [hsum]
      have step : ∀ (c : S2) (t : Fin n → S2),
          (∏ i, w2 ((Fin.cons c t : Fin (n + 1) → S2) i)) * (∑ i, a2 ((Fin.cons c t : Fin (n + 1) → S2) i) * x i) ^ m
          = ∑ j ∈ range (m + 1), (w2 c * (a2 c * x 0) ^ j) *
              ((∏ i, w2 (t i)) * (∑ i : Fin n, a2 (t i) * x i.succ) ^ (m - j)) * (m.choose j : ℝ) := by
        intro c t
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [add_pow, mul_sum]
        refine sum_congr rfl (fun j _ => by ring)
      simp_rw [step]
      have swap : ∀ F : S2 → (Fin n → S2) → ℕ → ℝ,
          ∑ c : S2, ∑ t : Fin n → S2, ∑ j ∈ range (m + 1), F c t j
            = ∑ j ∈ range (m + 1), ∑ c : S2, ∑ t : Fin n → S2, F c t j := by
        intro F
        rw [sum_congr rfl (fun c _ => (sum_comm : ∑ t : Fin n → S2, ∑ j ∈ range (m + 1), F c t j = ∑ j ∈ range (m + 1), ∑ t : Fin n → S2, F c t j))]
        exact sum_comm
      rw [swap]
      have hA : ∀ j, j ≤ m → ∑ c : S2, w2 c * (a2 c * x 0) ^ j = x 0 ^ j * g j := by
        intro j hj
        rw [← mom2 j (by omega), mul_sum]
        refine sum_congr rfl (fun c _ => by rw [mul_pow]; ring)
      have hB : ∀ j, j ≤ m → ∑ t : Fin n → S2, (∏ i, w2 (t i)) * (∑ i : Fin n, a2 (t i) * x i.succ) ^ (m - j)
          = g (m - j) * (∑ i : Fin n, x i.succ ^ 2) ^ ((m - j) / 2) :=
        fun j hj => ih (fun i : Fin n => x i.succ) (m - j) (by omega)
      have hfin : ∀ j ∈ range (m + 1),
          ∑ c : S2, ∑ t : Fin n → S2, (w2 c * (a2 c * x 0) ^ j) *
              ((∏ i, w2 (t i)) * (∑ i : Fin n, a2 (t i) * x i.succ) ^ (m - j)) * (m.choose j : ℝ)
          = (x 0 ^ j * g j) * (g (m - j) * (∑ i : Fin n, x i.succ ^ 2) ^ ((m - j) / 2)) * (m.choose j : ℝ) := by
        intro j hj
        have hjm : j ≤ m := by simpa [Nat.lt_succ_iff] using hj
        rw [← hA j hjm, ← hB j hjm, sum_mul_sum, sum_mul]
        refine sum_congr rfl (fun c _ => ?_)
        rw [sum_mul]
      rw [sum_congr rfl hfin, conv, Fin.sum_univ_succ]
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  refine ⟨Fin (Fintype.card I) → S2, inferInstance, fun s => (∏ i, w2 (s i)) / g (2 * k),
    fun s i => a2 (s (e i)), ?_, ?_⟩
  · intro s
    exact div_nonneg (prod_nonneg (fun i _ => hw2 _)) g_pos.le
  · intro x
    have hm := main (Fintype.card I) (fun j => x (e.symm j)) (2 * k) le_rfl
    have h2k : 2 * k / 2 = k := by omega
    rw [h2k] at hm
    have hsq : ∑ j, x (e.symm j) ^ 2 = ∑ i, x i ^ 2 := Equiv.sum_comp e.symm (fun i => x i ^ 2)
    rw [hsq] at hm
    have hin : ∀ s : Fin (Fintype.card I) → S2,
        dot (fun i => a2 (s (e i))) x = ∑ j, a2 (s j) * x (e.symm j) := by
      intro s
      unfold dot
      have := Equiv.sum_comp e (fun j => a2 (s j) * x (e.symm j))
      simpa using this
    unfold form
    simp_rw [hin]
    have : ∀ s : Fin (Fintype.card I) → S2, (∏ i, w2 (s i)) / g (2 * k) * (∑ j, a2 (s j) * x (e.symm j)) ^ (2 * k)
        = (1 / g (2 * k)) * ((∏ i, w2 (s i)) * (∑ j, a2 (s j) * x (e.symm j)) ^ (2 * k)) := by
      intro s; ring
    simp_rw [this]
    rw [← mul_sum, hm]
    field_simp
