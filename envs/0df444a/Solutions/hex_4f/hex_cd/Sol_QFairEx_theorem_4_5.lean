-- Prove2me | solution 1 for QFairEx.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:05:14.403657+00:00
-- url     : https://prove2.me/submissions/c32d6451-7395-48ac-9bf8-764471236ee5

import Mathlib
import Definitions.hex_7f.hex_54.Def_QFairEx_IsCPInstrument
import Definitions.hex_23.hex_2f.Def_QFairEx_bb84
import Definitions.hex_ca.hex_59.Def_QFairEx_winProb

namespace QFairEx

open Matrix

namespace Thm45Aux

/-- Single qubit: for either basis, the two BB84 states resolve the identity. -/
theorem bb84_resolution (t : Bool) (p q : Fin 2) :
    ∑ c : Bool, bb84 t c p * star (bb84 t c q) = if p = q then 1 else 0 := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases t <;> fin_cases p <;> fin_cases q <;>
    simp [bb84, hadamard, pauliX, ket0, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, hs] <;>
    norm_num

/-- For every basis string `θ`, the `2^n` challenge states resolve the identity. -/
theorem sum_pureDensity {n : ℕ} (θ : Fin n → Bool) :
    ∑ x : Fin n → Bool, pureDensity (bb84Vec θ x) = 1 := by
  ext a b
  rw [Matrix.sum_apply]
  have h2 := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Bool))
    (fun i c => bb84 (θ i) c (a i) * star (bb84 (θ i) c (b i)))
  rw [Fintype.piFinset_univ] at h2
  have h1 : ∀ x : Fin n → Bool, pureDensity (bb84Vec θ x) a b =
      ∏ i, (bb84 (θ i) (x i) (a i) * star (bb84 (θ i) (x i) (b i))) := by
    intro x
    simp [pureDensity, Matrix.vecMulVec_apply, bb84Vec, Finset.prod_mul_distrib]
  simp only [h1]
  rw [← h2]
  simp only [bb84_resolution, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- A completely positive map is additive over finite sums. -/
theorem cp_sum {Q R ι : Type} [Fintype Q] [Fintype R] [Fintype ι]
    (Φ : Matrix Q Q ℂ → Matrix R R ℂ) (h : IsCPMap Φ) (ρ : ι → Matrix Q Q ℂ) :
    Φ (∑ x, ρ x) = ∑ x, Φ (ρ x) := by
  obtain ⟨m, E, hE⟩ := h
  simp only [hE, Matrix.mul_sum, Matrix.sum_mul]
  rw [Finset.sum_comm]

/-- Averaging over a single coordinate of a uniformly random bit string. -/
theorem sum_coord {n : ℕ} (j : Fin n) (g : Bool → ℝ) :
    2 * ∑ θ : Fin n → Bool, g (θ j) = 2 ^ n * (g true + g false) := by
  have hinv : Function.Involutive (fun θ : Fin n → Bool => Function.update θ j (!θ j)) := by
    intro θ
    simp
  have h1 : ∑ θ : Fin n → Bool, g (θ j) = ∑ θ : Fin n → Bool, g (!θ j) := by
    rw [← Equiv.sum_comp hinv.toPerm]
    simp [Function.Involutive.toPerm]
  have h2 : ∀ b : Bool, g b + g (!b) = g true + g false := by
    intro b; cases b <;> simp [add_comm]
  calc 2 * ∑ θ : Fin n → Bool, g (θ j)
      = ∑ θ : Fin n → Bool, g (θ j) + ∑ θ : Fin n → Bool, g (!θ j) := by rw [← h1]; ring
    _ = ∑ θ : Fin n → Bool, (g true + g false) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun θ _ => h2 _
    _ = 2 ^ n * (g true + g false) := by simp [mul_add]

end Thm45Aux

end QFairEx

open QFairEx Matrix in
theorem solution (n : ℕ) (hn : 1 ≤ n)
    (A : Unit → Fin n × Bool → Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ → Matrix Unit Unit ℂ)
    (hA : IsCPInstrument A) : winProb A ≤ 1 / 2 := by
  obtain ⟨hcp, htr⟩ := hA
  set f : Fin n × Bool → ℝ := fun y => (A () y 1 () ()).re with hf
  -- total probability on the maximally mixed (unnormalised) input
  have htot : ∑ y, f y = 2 ^ n := by
    have h := (htr () 1).unique (hasSum_fintype _)
    have h' := congrArg Complex.re h
    simp only [Matrix.trace_one, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Complex.re_sum] at h'
    rw [hf]
    simp only [Matrix.trace, Matrix.diag_apply, Finset.univ_unique, Finset.sum_singleton] at h'
    rw [← h', Complex.natCast_re]
    norm_cast
  have hx : ∀ (θ : Fin n → Bool) (j : Fin n),
      ∑ x : Fin n → Bool, (A () (j, θ j) (pureDensity (bb84Vec θ x)) () ()).re = f (j, θ j) := by
    intro θ j
    rw [hf]
    simp only
    rw [← Thm45Aux.sum_pureDensity θ, Thm45Aux.cp_sum _ (hcp () (j, θ j)), Matrix.sum_apply,
      Complex.re_sum]
  have hsum : ∑ x : Fin n → Bool, ∑ θ : Fin n → Bool, ∑ j : Fin n,
      (A () (j, θ j) (pureDensity (bb84Vec θ x)) () ()).re =
      ∑ j : Fin n, ∑ θ : Fin n → Bool, f (j, θ j) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun θ _ => Finset.sum_comm]
    simp only [hx]
    rw [Finset.sum_comm]
  have h2 : 2 * ∑ j : Fin n, ∑ θ : Fin n → Bool, f (j, θ j) = 2 ^ n * 2 ^ n := by
    rw [Finset.mul_sum]
    have hc : ∀ j : Fin n, 2 * ∑ θ : Fin n → Bool, f (j, θ j) =
        2 ^ n * (f (j, true) + f (j, false)) := fun j =>
      Thm45Aux.sum_coord j (fun b => f (j, b))
    rw [Finset.sum_congr rfl fun j _ => hc j]
    rw [← Finset.mul_sum, ← htot, Fintype.sum_prod_type]
    simp
  unfold winProb
  rw [hsum]
  have h4 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 ^ n := by positivity
  have : ∑ j : Fin n, ∑ θ : Fin n → Bool, f (j, θ j) = 2 ^ n * 2 ^ n / 2 := by linarith
  rw [this, h4]
  apply le_of_eq
  field_simp
