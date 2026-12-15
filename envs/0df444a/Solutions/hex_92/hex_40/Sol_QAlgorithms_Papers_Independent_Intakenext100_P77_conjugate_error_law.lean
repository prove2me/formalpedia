-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.conjugate_error_law
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:33:01.924579+00:00
-- url     : https://prove2.me/submissions/8d491e4f-e343-4c0d-a2d9-5d6ca924b13a

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq


namespace H24

theorem add_self_q {n : ℕ} (a : Qubits n) : a + a = 0 := by
  funext x; show a x + a x = false; cases a x <;> rfl

theorem dot_add_left {n : ℕ} (a b c : Qubits n) :
    dotBits (a + b) c = dotBits a c + dotBits b c := by
  unfold dotBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  show ((a k + b k) && c k) = (a k && c k) + (b k && c k)
  cases a k <;> cases b k <;> cases c k <;> rfl

theorem dot_comm {n : ℕ} (a b : Qubits n) : dotBits a b = dotBits b a := by
  unfold dotBits
  refine Finset.sum_congr rfl fun k _ => ?_
  cases a k <;> cases b k <;> rfl

theorem char_comm {n : ℕ} (a b : Qubits n) : character a b = character b a := by
  unfold character; rw [dot_comm]

theorem char_add_left {n : ℕ} (a b c : Qubits n) :
    character (a + b) c = character a c * character b c := by
  simp only [character, dot_add_left]
  have h1 : (false + false : Bool) = false := rfl
  have h2 : (false + true : Bool) = true := rfl
  have h3 : (true + false : Bool) = true := rfl
  have h4 : (true + true : Bool) = false := rfl
  cases dotBits a c <;> cases dotBits b c <;> simp [h1, h2, h3, h4]

theorem char_add_right {n : ℕ} (a b c : Qubits n) :
    character c (a + b) = character c a * character c b := by
  rw [char_comm, char_add_left, char_comm a, char_comm b]

theorem char_sq {n : ℕ} (a b : Qubits n) : character a b * character a b = 1 := by
  unfold character; split_ifs <;> simp

theorem char_conj {n : ℕ} (a b : Qubits n) : conj (character a b) = character a b := by
  unfold character; split_ifs <;> simp

theorem char_zero_left {n : ℕ} (b : Qubits n) : character 0 b = 1 := by
  have : dotBits 0 b = false := by
    unfold dotBits
    exact Finset.sum_eq_zero fun k _ => rfl
  simp [character, this]

theorem char_sum {n : ℕ} (a : Qubits n) :
    ∑ k : Qubits n, character a k = if a = 0 then (2 : ℂ) ^ n else 0 := by
  split_ifs with h
  · subst h; simp [char_zero_left]
  · have : ∃ x, a x = true := by
      by_contra hc
      push_neg at hc
      exact h (funext fun x => by show a x = false; simpa using hc x)
    obtain ⟨x, hx⟩ := this
    set δ : Qubits n := fun y => decide (y = x) with hδ
    have hd : character a δ = -1 := by
      have : dotBits a δ = true := by
        unfold dotBits
        rw [Finset.sum_eq_single x]
        · simp [hδ, hx]
        · intro b _ hb; show (a b && decide (b = x)) = false; simp [hb]
        · simp
      simp [character, this]
    have e : ∑ k : Qubits n, character a k = ∑ k : Qubits n, character a (k + δ) :=
      (Fintype.sum_equiv (Equiv.addRight δ) (fun k => character a (k + δ))
        (fun k => character a k) fun k => rfl).symm
    simp only [char_add_right, hd, mul_neg, mul_one, Finset.sum_neg_distrib] at e
    have : (2 : ℂ) * ∑ k : Qubits n, character a k = 0 := by linear_combination e
    simpa using this

theorem parseval {n : ℕ} (b : Qubits n → ℂ) :
    ∑ k : Qubits n, ‖∑ e, character e k * b e‖ ^ 2 = (2 : ℝ) ^ n * ∑ e, ‖b e‖ ^ 2 := by
  have key : ∑ k : Qubits n, (∑ e, character e k * b e) * conj (∑ e, character e k * b e)
      = (2 : ℂ) ^ n * ∑ e, b e * conj (b e) := by
    have expand : ∀ k : Qubits n, (∑ e, character e k * b e) * conj (∑ e, character e k * b e)
        = ∑ e, ∑ e', character e k * b e * (character e' k * conj (b e')) := by
      intro k
      simp only [map_sum, map_mul, char_conj]
      exact Finset.sum_mul_sum _ _ _ _
    simp only [expand]
    rw [Finset.sum_comm (f := fun k e => ∑ e', character e k * b e * (character e' k * conj (b e')))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_comm (f := fun k e' => character e k * b e * (character e' k * conj (b e')))]
    have : ∀ e' : Qubits n, ∑ k : Qubits n, character e k * b e * (character e' k * conj (b e'))
        = (if e + e' = 0 then (2 : ℂ) ^ n else 0) * (b e * conj (b e')) := by
      intro e'
      rw [← char_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [char_add_left]; ring
    simp only [this]
    rw [Finset.sum_eq_single e]
    · simp [add_self_q]
    · intro e' _ he
      have : e + e' ≠ 0 := by
        intro h0
        apply he
        have : e + (e + e') = e + 0 := by rw [h0]
        rw [← add_assoc, add_self_q, zero_add, add_zero] at this
        exact this
      simp [this]
    · simp
  have hr : (2 : ℂ) ^ n * ∑ e, b e * conj (b e) = (((2 : ℝ) ^ n * ∑ e, ‖b e‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp [Complex.mul_conj']
  have hl : ∑ k : Qubits n, (∑ e, character e k * b e) * conj (∑ e, character e k * b e)
      = ((∑ k : Qubits n, ‖∑ e, character e k * b e‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
  exact Complex.ofReal_injective (hl.symm.trans (key.trans hr))

theorem conj_err {n : ℕ} {Q : Type} [Fintype Q] (E : Probes n Q) (c : Qubits n) :
    probeErrorProbability (conjugateProbes E) c = fourierWeight E c := by
  set A : Qubits n → Q → ℂ := fun e q => ∑ i, character c i * E i (i + e) q with hA
  have hR : ∀ q e, probeFourierComponent E c (q, e) = (((2 : ℝ) ^ n)⁻¹ : ℂ) * A e q := by
    intro q e
    simp [probeFourierComponent, errorPurification, hA]
  have hL : ∀ k q, conjugateProbes E k (k + c) q =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ e, character e (k + c) * A e q := by
    intro k q
    have hc : conjugateProbes E k (k + c) q = (((2 : ℝ) ^ n)⁻¹ : ℂ) *
        ∑ i, ∑ j, character i k * character j (k + c) * E i j q := by
      simp [conjugateProbes]
    rw [hc]
    congr 1
    simp only [hA, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun e i => character e (k + c) * (character c i * E i (i + e) q))]
    have : ∀ i : Qubits n, ∑ j, character i k * character j (k + c) * E i j q
        = ∑ e, character i k * character (i + e) (k + c) * E i (i + e) q :=
      fun i => (Fintype.sum_equiv (Equiv.addLeft i)
        (fun e => character i k * character (i + e) (k + c) * E i (i + e) q)
        (fun j => character i k * character j (k + c) * E i j q) fun e => rfl).symm
    simp only [this]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    rw [char_add_left, char_add_right k c i, char_comm c i]
    linear_combination (character i c * character e (k + c) * E i (i + e) q) * char_sq i k
  have hn2 : ‖(((2 : ℝ) ^ n)⁻¹ : ℂ)‖ = ((2 : ℝ) ^ n)⁻¹ := by
    simp
  unfold probeErrorProbability fourierWeight
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [EuclideanSpace.norm_sq_eq, hR, hL, norm_mul, hn2, mul_pow]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  have e1 : ∑ k : Qubits n, ‖∑ e, character e (k + c) * A e q‖ ^ 2
      = ∑ k : Qubits n, ‖∑ e, character e k * A e q‖ ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight c) (fun k => ‖∑ e, character e (k + c) * A e q‖ ^ 2)
      (fun k => ‖∑ e, character e k * A e q‖ ^ 2) fun k => rfl
  rw [e1, parseval]
  have : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp

end H24

theorem solution {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n)
    (hpos : 0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false))
    (c : Qubits n) :
    probeErrorProbability (conjugateProbes (conditionedSymmetric U e0 iT jT)) c =
      fourierWeight (conditionedSymmetric U e0 iT jT) c :=
  H24.conj_err _ c
