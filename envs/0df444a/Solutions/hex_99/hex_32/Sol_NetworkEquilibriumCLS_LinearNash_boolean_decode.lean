-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.boolean_decode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:45:40.231678+00:00
-- url     : https://prove2.me/submissions/7c760f23-4045-4737-a548-8bd707f63f3b

import Mathlib
import Theorems.hex_05.hex_b4.Thm_NetworkEquilibriumCLS_LinearNash_potential_derivatives

open Finset NetworkEquilibriumCLS.LinearNash

namespace PDBool

theorem pairsum {n : ℕ} (w : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    ∑ q, ∑ r ∈ univ.filter (q < ·), w q r * (a q * b r + b q * a r) =
      ∑ q, a q * ∑ r ∈ univ.filter (· ≠ q), (if q < r then w q r else w r q) * b r := by
  simp only [Finset.sum_filter, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : ∑ q, ∑ r, (if q < r then w q r * (b q * a r) else 0) =
      ∑ q, ∑ r, (if r < q then w r q * (b r * a q) else 0) := Finset.sum_comm
  rw [h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases lt_trichotomy q r with h | h | h
  · simp [h, h.ne', not_lt.2 h.le]; ring
  · subst h; simp
  · simp [h, h.ne, not_lt.2 h.le]; ring

theorem bv_hasDeriv {n : ℕ} (h : BooleanPolynomial n) (a : ℝ → Fin n → ℝ) (a' : Fin n → ℝ)
    (t0 : ℝ) (ha : ∀ q, HasDerivAt (fun t => a t q) (a' q) t0) :
    HasDerivAt (fun t => booleanValue h (a t))
      (∑ q, a' q * booleanGradient h (a t0) q) t0 := by
  unfold booleanValue
  have H1 : HasDerivAt (fun t => ∑ q, (h.beta q : ℝ) * a t q) (∑ q, (h.beta q : ℝ) * a' q) t0 :=
    HasDerivAt.fun_sum (fun q _ => (ha q).const_mul _)
  have H2 : HasDerivAt (fun t => ∑ q, ∑ r ∈ univ.filter (q < ·), (h.weight q r : ℝ) * a t q * a t r)
      (∑ q, ∑ r ∈ univ.filter (q < ·), (h.weight q r : ℝ) * (a' q * a t0 r + a t0 q * a' r)) t0 := by
    refine HasDerivAt.fun_sum (fun q _ => HasDerivAt.fun_sum (fun r _ => ?_))
    exact (((ha q).const_mul (h.weight q r : ℝ)).mul (ha r)).congr_deriv (by ring)
  refine (H1.add H2).congr_deriv ?_
  rw [pairsum (fun q r => (h.weight q r : ℝ)) a' (a t0)]
  unfold booleanGradient
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_add]
  congr 1
  · ring


theorem tau_pos {m n : ℕ} (hm : 0 < m) (h : BooleanPolynomial n) : 0 < tau m h := by
  unfold tau
  have : (0 : ℝ) < rowBound h := by unfold rowBound; positivity
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

theorem ctrl {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (p : Quadratic m) (h : BooleanPolynomial n)
    (v : Coordinate m n → ℝ) (hN : IsNormalized p) (hK : FunctionKKT (potential p h) v) (q : Fin n) :
    v (sIndex q) = v (tIndex q) := by
  obtain ⟨hcube, hk⟩ := hK
  have d := potential_derivatives m n hm hn p h v hN hcube q ⟨0, hm⟩
  have gs := d.2.2.1
  have gt := d.2.2.2
  have hS := hk (sIndex q)
  have hT := hk (tIndex q)
  have cs := hcube (sIndex q)
  have ct := hcube (tIndex q)
  simp only [controlS, controlT] at gs gt
  rw [gs] at hS; rw [gt] at hT
  rcases lt_trichotomy (v (sIndex q)) (v (tIndex q)) with hlt | heq | hgt
  · have h1 := hS.2 (by linarith)
    have h2 := hT.1 (by linarith)
    linarith
  · exact heq
  · have h1 := hS.1 (by linarith)
    have h2 := hT.2 (by linarith)
    linarith


theorem grad_update {n : ℕ} (h : BooleanPolynomial n) (u : Fin n → ℝ) (q : Fin n) (t : ℝ) :
    booleanGradient h (Function.update u q t) q = booleanGradient h u q := by
  unfold booleanGradient
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Function.update_of_ne (Finset.mem_filter.1 hr).2]

theorem bv_update {n : ℕ} (h : BooleanPolynomial n) (u : Fin n → ℝ) (q : Fin n) (t : ℝ) :
    booleanValue h (Function.update u q t) =
      booleanValue h u + (t - u q) * booleanGradient h u q := by
  set g := booleanGradient h u q
  have hd : ∀ s, HasDerivAt (fun t => booleanValue h (Function.update u q t) - t * g) 0 s := by
    intro s
    have H := bv_hasDeriv h (fun t => Function.update u q t) (fun r => if r = q then 1 else 0) s
      (fun r => by
        by_cases hr : r = q
        · subst hr; simp only [Function.update_self, if_true]; exact hasDerivAt_id' _
        · simp only [Function.update_of_ne hr, hr, if_false]; exact hasDerivAt_const _ _)
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      grad_update] at H
    exact (H.sub ((hasDerivAt_id' s).mul_const g)).congr_deriv (by simp [g])
  have hc := is_const_of_deriv_eq_zero (f := fun t => booleanValue h (Function.update u q t) - t * g)
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t (u q)
  simp only [Function.update_eq_self] at hc
  linarith

theorem grad_int {n : ℕ} (h : BooleanPolynomial n) (b : Fin n → ℝ) (hb : ∀ r, b r = 0 ∨ b r = 1)
    (q : Fin n) : ∃ z : ℤ, booleanGradient h b q = z := by
  let bz : Fin n → ℤ := fun r => if b r = 0 then 0 else 1
  have hbz : ∀ r, (bz r : ℝ) = b r := by
    intro r; rcases hb r with h0 | h1
    · simp [bz, h0]
    · simp [bz, h1]
  refine ⟨h.beta q + ∑ r ∈ univ.filter (· ≠ q), (if q < r then h.weight q r else h.weight r q) * bz r, ?_⟩
  unfold booleanGradient
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hbz r]

theorem weight_sum_le {n : ℕ} (h : BooleanPolynomial n) (q : Fin n) :
    ∑ r ∈ univ.filter (· ≠ q), |((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ)| ≤
      (rowBound h : ℝ) - 1 := by
  have h1 : ∑ r ∈ univ.filter (· ≠ q), |((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ)| =
      ((∑ r, (symmetricWeight h q r).natAbs : ℕ) : ℝ) := by
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold symmetricWeight
    by_cases hr : r = q
    · subst hr; simp
    · have : q ≠ r := fun e => hr e.symm
      simp only [this, if_false]
      rw [if_pos hr]
      split_ifs <;> simp
  rw [h1]
  have h2 : (∑ r, (symmetricWeight h q r).natAbs) ≤ univ.sup fun q => ∑ r, (symmetricWeight h q r).natAbs :=
    Finset.le_sup (f := fun q => ∑ r, (symmetricWeight h q r).natAbs) (Finset.mem_univ q)
  unfold rowBound
  push_cast
  have : ((∑ r, (symmetricWeight h q r).natAbs : ℕ) : ℝ) ≤
      ((univ.sup fun q => ∑ r, (symmetricWeight h q r).natAbs : ℕ) : ℝ) := by exact_mod_cast h2
  push_cast at this
  linarith

end PDBool

open PDBool in
theorem solution :
    ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (p : Quadratic m) (h : BooleanPolynomial n) (v : Coordinate m n → ℝ),
      IsNormalized p → FunctionKKT (potential p h) v →
      (∀ q, controlAverage v q = 0 ∨ controlAverage v q = 1) →
      BooleanLocalMin h (controlAverage v) := by
  intro m n hm hn p h v hN hK hb
  refine ⟨hb, fun q => ?_⟩
  have hst := ctrl hm hn p h v hN hK q
  obtain ⟨hcube, hk⟩ := hK
  set b := controlAverage v with hbdef
  have hsb : ∀ r, v (sIndex r) = b r := by
    intro r; have := ctrl hm hn p h v hN ⟨hcube, hk⟩ r
    simp only [hbdef, controlAverage, controlS, controlT]; rw [this]; ring
  -- constants
  have hW : (1 : ℝ) ≤ rowBound h := by unfold rowBound; push_cast; have := Nat.cast_nonneg (α := ℝ) (univ.sup fun q => ∑ r, (symmetricWeight h q r).natAbs); linarith
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have htm : tau m h * m = 1 / (4 * rowBound h) := by unfold tau; field_simp
  have htau := tau_pos hm h
  -- |b̃_r - b_r| ≤ τ m
  have hdev : ∀ r, |shiftedB h v r - b r| ≤ tau m h * m := by
    intro r
    have e : shiftedB h v r - b r = -(tau m h * ∑ j, differenceD v r j) := by
      simp only [shiftedB, hbdef]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos htau]
    refine mul_le_mul_of_nonneg_left ?_ htau.le
    calc |∑ j, differenceD v r j| ≤ ∑ j, |differenceD v r j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
          have := hcube (xIndex r j); have := hcube (yIndex r j)
          unfold differenceD copyX copyY; rw [abs_le]; constructor <;> linarith
      _ = m := by simp
  -- gradient perturbation
  have hgrad : |booleanGradient h (shiftedB h v) q - booleanGradient h b q| ≤ 1 / 4 := by
    have e : booleanGradient h (shiftedB h v) q - booleanGradient h b q =
        ∑ r ∈ univ.filter (· ≠ q), ((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ) *
          (shiftedB h v r - b r) := by
      unfold booleanGradient
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [e]
    calc _ ≤ ∑ r ∈ univ.filter (· ≠ q), |((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ) *
          (shiftedB h v r - b r)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r ∈ univ.filter (· ≠ q), |((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ)| *
          (tau m h * m) := Finset.sum_le_sum fun r _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdev r) (abs_nonneg _)
      _ = (∑ r ∈ univ.filter (· ≠ q), |((if q < r then h.weight q r else h.weight r q : ℤ) : ℝ)|) *
          (1 / (4 * rowBound h)) := by rw [Finset.sum_mul, htm]
      _ ≤ ((rowBound h : ℝ) - 1) * (1 / (4 * rowBound h)) :=
          mul_le_mul_of_nonneg_right (weight_sum_le h q) (by positivity)
      _ ≤ 1 / 4 := by
          rw [show ((rowBound h : ℝ) - 1) * (1 / (4 * rowBound h)) = 1/4 - 1 / (4 * rowBound h) by
            field_simp]
          have : 0 < 1 / (4 * (rowBound h : ℝ)) := by positivity
          linarith
  have hbq : |shiftedB h v q| ≤ 5 / 4 := by
    have h1 := hdev q
    rw [htm] at h1
    have h2 : 1 / (4 * (rowBound h : ℝ)) ≤ 1 / 4 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
    have h3 : |b q| ≤ 1 := by rcases hb q with h0 | h0 <;> rw [h0] <;> norm_num
    calc |shiftedB h v q| = |(shiftedB h v q - b q) + b q| := by ring_nf
      _ ≤ |shiftedB h v q - b q| + |b q| := abs_add_le _ _
      _ ≤ 5 / 4 := by linarith
  have hRg : |residual h v q - booleanGradient h b q| < 1 := by
    have e : residual h v q - booleanGradient h b q =
        (booleanGradient h (shiftedB h v) q - booleanGradient h b q) - shiftedB h v q / 4 := by
      unfold NetworkEquilibriumCLS.LinearNash.residual; ring
    rw [e]
    calc _ ≤ |booleanGradient h (shiftedB h v) q - booleanGradient h b q| + |shiftedB h v q / 4| :=
          abs_sub _ _
      _ < 1 := by rw [abs_div]; norm_num; linarith
  obtain ⟨g, hg⟩ := grad_int h b hb q
  rw [hg] at hRg
  have d := potential_derivatives m n hm hn p h v hN hcube q ⟨0, hm⟩
  have gs := d.2.2.1
  have hS := hk (sIndex q)
  simp only [controlS, controlT] at gs
  rw [gs, ← hst] at hS
  simp only [sub_self, zero_div, add_zero] at hS
  rw [bv_update, hg]
  rcases hb q with h0 | h1
  · have hs : v (sIndex q) < 1 := by rw [hsb]; rw [h0]; norm_num
    have hR := hS.2 hs
    have : (-1 : ℝ) < g := by have := (abs_lt.1 hRg).2; linarith
    have : (0 : ℤ) ≤ g := by
      have : (-1 : ℤ) < g := by exact_mod_cast this
      omega
    have : (0 : ℝ) ≤ g := by exact_mod_cast this
    rw [h0]; nlinarith
  · have hs : 0 < v (sIndex q) := by rw [hsb]; rw [h1]; norm_num
    have hR := hS.1 hs
    have : (g : ℝ) < 1 := by have := (abs_lt.1 hRg).1; linarith
    have : g ≤ (0 : ℤ) := by
      have : g < (1 : ℤ) := by exact_mod_cast this
      omega
    have : (g : ℝ) ≤ 0 := by exact_mod_cast this
    rw [h1]; nlinarith
