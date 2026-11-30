-- Prove2me | solution 1 for NullConeLastCut.two_area_signed_swap_amplitude
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T02:11:06.934609+00:00
-- url     : https://prove2.me/submissions/ab73ba65-372b-459a-89b5-78ae16612ce2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic
import Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap

open Finset NullCone.WeightedSwap
open scoped BigOperators ComplexConjugate

private theorem diag_sum {I : Type*} [Fintype I] [DecidableEq I]
    (f : I × I → ℂ) :
    (∑ p : I × I, if p.1 = p.2 then f p else 0) = ∑ i : I, f (i,i) := by
  rw [Fintype.sum_prod_type]
  simp

private theorem supported_matrix {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℂ) (K : I × I → I × I → ℂ) :
    (∑ p : I × I, ∑ q : I × I, star (if p.1 = p.2 then a else 0) *
      K p q * (if q.1 = q.2 then a else 0)) =
      ∑ i : I, ∑ j : I, star a * K (i,i) (j,j) * a := by
  calc
    _ = ∑ p : I × I, if p.1 = p.2 then
          (∑ q : I × I, if q.1 = q.2 then star a * K p q * a else 0) else 0 := by
      apply sum_congr rfl
      intro p _
      by_cases h : p.1 = p.2
      · simp only [if_pos h]
        apply sum_congr rfl
        intro q _
        split_ifs <;> simp_all
      · simp [h]
    _ = _ := by rw [diag_sum]; simp_rw [diag_sum]

private def pairMatch {r n : ℕ} : Fin r ⊕ Fin n → Fin r ⊕ Fin n → Bool
  | .inl i, .inr j => decide (i.val = j.val)
  | .inr j, .inl i => decide (i.val = j.val)
  | _, _ => false

private def bandPhase {r n : ℕ} (z : ℂ) : Fin r ⊕ Fin n → ℂ
  | .inl _ => 1
  | .inr _ => z

private theorem matched_sum {r n : ℕ} (hr : n ≤ r) (a : ℂ) :
    (∑ i : Fin r, ∑ j : Fin n, if i.val = j.val then a else 0) = (n : ℂ) * a := by
  rw [sum_comm]
  have inner (j : Fin n) : (∑ i : Fin r, if i.val = j.val then a else 0) = a := by
    let k : Fin r := ⟨j.val,lt_of_lt_of_le j.isLt hr⟩
    have h (i : Fin r) : i.val = j.val ↔ i = k := by
      change i.val = k.val ↔ i = k
      exact ⟨Fin.ext, congrArg Fin.val⟩
    simp_rw [h]
    simp
  simp [inner,nsmul_eq_mul]

private theorem swap_part {r n : ℕ} (hr : n ≤ r) (z a : ℂ) :
    (∑ i : Fin r ⊕ Fin n, ∑ j : Fin r ⊕ Fin n, star a *
      ((star (bandPhase z i) * bandPhase z j - 1) *
        (if pairMatch i j = true then (-1 : ℂ) else 0)) * a) =
      (n : ℂ) * (star a * (1-z) * a) + (n : ℂ) * (star a * (1-star z) * a) := by
  have hn (q : ℂ) : (∑ i : Fin n, ∑ j : Fin r, if j.val = i.val then q else 0) = (n : ℂ)*q := by
    rw [sum_comm]
    exact matched_sum hr q
  simp only [Fintype.sum_sum_type, pairMatch, bandPhase, Bool.false_eq_true, if_false,
    mul_zero, zero_mul, sum_const_zero, star_one, one_mul, mul_one, decide_eq_true_eq,
    mul_ite, ite_mul, mul_neg, mul_one, neg_sub, zero_add, add_zero]
  simp_rw [matched_sum hr, hn]

private theorem scalar_part {I : Type*} [Fintype I] [DecidableEq I] (q a : ℂ) :
    (∑ i : I, ∑ j : I, star a * (if i = j then q else 0) * a) =
      (Fintype.card I : ℂ) * (star a * q * a) := by
  simp [mul_ite, ite_mul, nsmul_eq_mul]

private theorem matrix_value {r n : ℕ} (hr : n ≤ r) (w : ℝ) (hw : 0 < w) (z : ℂ) :
    let δ := referenceResponse w w z
    let a := (Real.sqrt w : ℂ)
    (∑ i : Fin r ⊕ Fin n, ∑ j : Fin r ⊕ Fin n, star a *
        ((star (bandPhase z i) * bandPhase z j - 1) *
          (if pairMatch i j = true then (-1 : ℂ) else 0) -
          (if i = j then (δ : ℂ)/2 else 0)) * a).re =
      signedAmplitude w w z (range r) (range n) := by
  dsimp only
  obtain ⟨ref, cuts⟩ := signed_amplitude_eq_overlap w w z (range r) (range n) hw hw
  have sqrt_sq := Real.mul_self_sqrt hw.le
  have normRef : referenceResponse w w z = 1 - z.re := by
    rw [ref]
    apply (div_eq_iff (ne_of_gt (add_pos hw hw))).mpr
    calc
      _ = (Real.sqrt w * Real.sqrt w) * (2 * (1 - z.re)) := by ring
      _ = _ := by rw [sqrt_sq]; ring
  have split_entry (b x y : ℂ) : star b * (x-y) * b = star b * x * b - star b * y * b := by ring
  simp_rw [split_entry, sum_sub_distrib]
  rw [swap_part hr, scalar_part, cuts, inter_eq_right.mpr (range_mono hr), normRef]
  simp only [card_range,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Complex.sub_re,
    Complex.add_re,Complex.star_def,Complex.conj_re,Complex.conj_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.natCast_re,Complex.natCast_im, Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.one_re,Complex.one_im]
  ring_nf
  rw [Real.sq_sqrt hw.le]
  ring


theorem solution
    (r n : ℕ) (hn : 0 < n) (hr : n ≤ r) :
    let Label := Sum (Fin r) (Fin n)
    let weight : ℝ := Real.exp (-3)
    let delta : ℝ := 1 - Real.cos 1
    let matched : Label → Label → Bool := fun i j =>
      match i, j with
      | .inl a, .inr b => decide (a.val = b.val)
      | .inr b, .inl a => decide (a.val = b.val)
      | _, _ => false
    let phase : Label → ℂ := fun i =>
      match i with
      | .inl _ => 1
      | .inr _ => Complex.exp Complex.I
    let v : Label × Label → ℂ := fun p =>
      if p.1 = p.2 then (Real.sqrt weight : ℂ) else 0
    let O : (Label × Label) → (Label × Label) → ℂ := fun p q =>
      if matched p.1 q.1 && matched p.2 q.2 then -1 else 0
    let X : (Label × Label) → (Label × Label) → ℂ := fun p q =>
      (star (phase p.2) * phase q.2 - 1) * O p q -
        (if p = q then (delta : ℂ) / 2 else 0)
    (∑ p : Label × Label, ∑ q : Label × Label, star (v p) * X p q * v q).re =
      weight * delta * (3 * (n : ℝ) - (r : ℝ)) / 2 := by
  classical
  let w : ℝ := Real.exp (-3)
  let z : ℂ := Complex.exp Complex.I
  let δ : ℝ := 1 - Real.cos 1
  let a := (Real.sqrt w : ℂ)
  let K (p q : (Fin r ⊕ Fin n) × (Fin r ⊕ Fin n)) :=
    (star (bandPhase z p.2) * bandPhase z q.2 - 1) *
      (if pairMatch p.1 q.1 && pairMatch p.2 q.2 then (-1 : ℂ) else 0) -
      (if p = q then (δ : ℂ) / 2 else 0)
  change (∑ p, ∑ q, star (if p.1 = p.2 then a else 0) * K p q *
     (if q.1 = q.2 then a else 0)).re = w * δ * (3 * (n : ℝ) - r) / 2
  rw [supported_matrix]
  have hw : 0 < w := Real.exp_pos _
  obtain ⟨hRef, hCut⟩ := signed_amplitude_eq_overlap w w z (range r) (range n) hw hw
  have hz : z.re = Real.cos 1 := by
    simpa [z] using Complex.exp_ofReal_mul_I_re 1
  have hδ : referenceResponse w w z = δ := by
    rw [hRef, hz, div_eq_iff (ne_of_gt (add_pos hw hw))]
    dsimp [δ]
    calc
      _ = (Real.sqrt w * Real.sqrt w) * (2 * (1 - Real.cos 1)) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hw.le]; ring
  calc
    _ = signedAmplitude w w z (range r) (range n) := by
      simpa only [K, a, Bool.and_self, Prod.mk.injEq, and_self, hδ] using matrix_value hr w hw z
    _ = _ := by
      rw [hCut,hδ,inter_eq_right.mpr (range_mono hr)]
      simp only [card_range]
      ring
