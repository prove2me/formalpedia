-- Prove2me | solution 1 for LeeYangTensors.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:54:04.340188+00:00
-- url     : https://prove2.me/submissions/5828a731-b350-4a8b-9bfc-0b84a7e5eb14

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Theorems.hex_1b.hex_03.Thm_LeeYangTensors_lemma_6

open Module
open Filter Topology
open Matrix

open LeeYangTensors

namespace LYT4

def consEquiv2 (k : ℕ) : Fin 2 × (Fin k → Fin 2) ≃ (Fin (k + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun v := (v 0, Fin.tail v)
  left_inv p := by
    rcases p with ⟨b, x⟩
    simp
  right_inv v := by
    simp

lemma genPoly_cons {k : ℕ} (ψ : Tensor (k + 1)) (z : Fin (k + 1) → ℂ) :
    genPoly ψ z = genPoly (slice ψ 0) (Fin.tail z) + z 0 * genPoly (slice ψ 1) (Fin.tail z) := by
  unfold genPoly slice
  rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    rw [if_neg (by decide), one_mul]
  · refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [consEquiv2, Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, if_true]
    ring

lemma genPoly_const_mul {k : ℕ} (a : ℂ) (φ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => a * φ x) z = a * genPoly φ z := by
  unfold genPoly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma asano {a b c d : ℂ} {r1 r2 : ℝ} (hr1 : 0 < r1) (hr2 : 0 < r2)
    (h : ∀ z1 z2 : ℂ, ‖z1‖ < r1 → ‖z2‖ < r2 → a + z1 * b + z2 * c + z1 * z2 * d ≠ 0) :
    r1 * r2 * ‖d‖ ≤ ‖a‖ := by
  -- for fixed `z₂`, the affine function of `z₁` has no zero in `|z₁| < r₁`
  have h1 : ∀ z2 : ℂ, ‖z2‖ < r2 → r1 * ‖b + z2 * d‖ ≤ ‖a + z2 * c‖ := by
    intro z2 hz2
    by_contra hlt
    push Not at hlt
    have hne : b + z2 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z1 : ℂ := -(a + z2 * c) / (b + z2 * d) with hz1
    have hz1n : ‖z1‖ < r1 := by
      rw [hz1, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1n hz2
    rw [hz1]
    field_simp
    ring
  have h2 : ∀ z1 : ℂ, ‖z1‖ < r1 → r2 * ‖c + z1 * d‖ ≤ ‖a + z1 * b‖ := by
    intro z1 hz1
    by_contra hlt
    push Not at hlt
    have hne : c + z1 * d ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.mpr (norm_nonneg _))
    set z2 : ℂ := -(a + z1 * b) / (c + z1 * d) with hz2
    have hz2n : ‖z2‖ < r2 := by
      rw [hz2, norm_div, norm_neg, div_lt_iff₀ (norm_pos_iff.mpr hne)]
      linarith
    apply h z1 z2 hz1 hz2n
    rw [hz2]
    field_simp
    ring
  by_contra hlt
  push Not at hlt
  have hd : 0 < ‖d‖ := by
    by_contra hd0
    push Not at hd0
    have : ‖d‖ = 0 := le_antisymm hd0 (norm_nonneg _)
    rw [this, mul_zero] at hlt
    exact absurd hlt (not_lt.mpr (norm_nonneg _))
  -- choose `t < 1` with `|a| < t r₁ r₂ |d|`
  set q : ℝ := ‖a‖ / (r1 * r2 * ‖d‖) with hq
  have hR : 0 < r1 * r2 * ‖d‖ := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by rw [hq, div_lt_one hR]; exact hlt
  set t : ℝ := (1 + q) / 2 with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by rw [ht]; linarith
  have hqt : ‖a‖ < t * (r1 * r2 * ‖d‖) := by
    have : ‖a‖ = q * (r1 * r2 * ‖d‖) := by rw [hq]; field_simp
    rw [this]
    exact mul_lt_mul_of_pos_right (by rw [ht]; linarith) hR
  -- evaluate at `z₂ = ± t r₂` and `z₁ = ± t r₁`, and use the parallelogram law
  obtain ⟨T2, hT2⟩ : ∃ T2 : ℂ, T2 = ((t * r2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℂ, T1 = ((t * r1 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hs2 : ‖T2‖ = t * r2 := by
    rw [hT2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hs1 : ‖T1‖ = t * r1 := by
    rw [hT1, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt2 : t * r2 < r2 := by nlinarith
  have hlt1 : t * r1 < r1 := by nlinarith
  have e1 : r1 * ‖b + T2 * d‖ ≤ ‖a + T2 * c‖ := h1 T2 (by rw [hs2]; exact hlt2)
  have e2 : r1 * ‖b - T2 * d‖ ≤ ‖a - T2 * c‖ := by
    have := h1 (-T2) (by rw [norm_neg, hs2]; exact hlt2)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have e3 : r2 * ‖c + T1 * d‖ ≤ ‖a + T1 * b‖ := h2 T1 (by rw [hs1]; exact hlt1)
  have e4 : r2 * ‖c - T1 * d‖ ≤ ‖a - T1 * b‖ := by
    have := h2 (-T1) (by rw [norm_neg, hs1]; exact hlt1)
    rwa [neg_mul, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
  have p1 := parallelogram_law_with_norm ℂ b (T2 * d)
  have p2 := parallelogram_law_with_norm ℂ a (T2 * c)
  have p3 := parallelogram_law_with_norm ℂ c (T1 * d)
  have p4 := parallelogram_law_with_norm ℂ a (T1 * b)
  rw [norm_mul, hs2] at p1 p2
  rw [norm_mul, hs1] at p3 p4
  have q1 : (r1 * ‖b + T2 * d‖) ^ 2 ≤ ‖a + T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e1 2
  have q2 : (r1 * ‖b - T2 * d‖) ^ 2 ≤ ‖a - T2 * c‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e2 2
  have q3 : (r2 * ‖c + T1 * d‖) ^ 2 ≤ ‖a + T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e3 2
  have q4 : (r2 * ‖c - T1 * d‖) ^ 2 ≤ ‖a - T1 * b‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) e4 2
  have s1 : r1 ^ 2 * (2 * (‖b‖ ^ 2 + (t * r2 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r2 * ‖c‖) ^ 2) := by
    rw [← p1, ← p2]
    calc r1 ^ 2 * (‖b + T2 * d‖ ^ 2 + ‖b - T2 * d‖ ^ 2)
        = (r1 * ‖b + T2 * d‖) ^ 2 + (r1 * ‖b - T2 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T2 * c‖ ^ 2 + ‖a - T2 * c‖ ^ 2 := add_le_add q1 q2
  have s2 : r2 ^ 2 * (2 * (‖c‖ ^ 2 + (t * r1 * ‖d‖) ^ 2)) ≤ 2 * (‖a‖ ^ 2 + (t * r1 * ‖b‖) ^ 2) := by
    rw [← p3, ← p4]
    calc r2 ^ 2 * (‖c + T1 * d‖ ^ 2 + ‖c - T1 * d‖ ^ 2)
        = (r2 * ‖c + T1 * d‖) ^ 2 + (r2 * ‖c - T1 * d‖) ^ 2 := by ring
      _ ≤ ‖a + T1 * b‖ ^ 2 + ‖a - T1 * b‖ ^ 2 := add_le_add q3 q4
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hint : 0 ≤ (1 - t ^ 2) * (r1 ^ 2 * ‖b‖ ^ 2 + r2 ^ 2 * ‖c‖ ^ 2) :=
    mul_nonneg (sub_nonneg.mpr ht2) (by positivity)
  have key : (t * (r1 * r2 * ‖d‖)) ^ 2 ≤ ‖a‖ ^ 2 := by linarith [s1, s2, hint]
  have key' : t * (r1 * r2 * ‖d‖) ≤ ‖a‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp key
  linarith

lemma genPoly_add {k : ℕ} (φ₁ φ₂ : Tensor k) (z : Fin k → ℂ) :
    genPoly (fun x => φ₁ x + φ₂ x) z = genPoly φ₁ z + genPoly φ₂ z := by
  unfold genPoly
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

lemma genPoly_opTensor {n : ℕ} (P : QubitMatrix n) (w : Fin (n + n) → ℂ) :
    genPoly (opTensor P) w =
      ∑ a : Fin n → Fin 2, ∑ b : Fin n → Fin 2, P a b *
        ((∏ i : Fin n, if a i = 1 then w (Fin.castAdd n i) else 1) *
          ∏ i : Fin n, if b i = 1 then w (Fin.natAdd n i) else 1) := by
  unfold genPoly
  rw [← (appEquiv n).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [Fin.prod_univ_add]
  simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]

lemma genPoly_zero {m : ℕ} (ψ : Tensor m) : genPoly ψ (fun _ => 0) = ψ (fun _ => 0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun _ => (0 : Fin 2))]
  · rw [Finset.prod_eq_one]
    · ring
    · intro a _
      simp
  · intro v _ hv
    have : ∃ a, v a ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨a, ha⟩ := this
    have ha1 : v a = 1 := by
      revert ha
      generalize v a = u
      fin_cases u <;> simp
    rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simp [ha1]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

noncomputable def G2 {N : ℕ} (θ : (Fin N → Fin 2) → Tensor N) (z w : Fin N → ℂ) : ℂ :=
  genPoly (fun x => genPoly (θ x) w) z

lemma G2_cons {k : ℕ} (θ : (Fin (k + 1) → Fin 2) → Tensor (k + 1)) (z1 w1 : ℂ)
    (z w : Fin k → ℂ) :
    G2 θ (Fin.cons z1 z) (Fin.cons w1 w) =
      G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
      + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
      + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
      + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
  unfold G2
  rw [genPoly_cons]
  simp only [Fin.tail_cons, Fin.cons_zero]
  have h : ∀ b : Fin 2, slice (fun x => genPoly (θ x) (Fin.cons w1 w)) b =
      fun x => genPoly (fun y => θ (Fin.cons b x) (Fin.cons 0 y)) w
        + w1 * genPoly (fun y => θ (Fin.cons b x) (Fin.cons 1 y)) w := by
    intro b
    funext x
    simp only [slice]
    rw [genPoly_cons]
    simp only [Fin.tail_cons, Fin.cons_zero]
    rfl
  rw [h 0, h 1, genPoly_add, genPoly_add, genPoly_const_mul, genPoly_const_mul]
  ring

lemma genPoly_fin0 (φ : Tensor 0) (z : Fin 0 → ℂ) : genPoly φ z = φ (fun a => a.elim0) := by
  unfold genPoly
  rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

theorem full_contract : ∀ (N : ℕ) (θ : (Fin N → Fin 2) → Tensor N) (r r' : ℝ), 0 < r → 0 < r' →
    1 < r * r' →
    (∀ z w : Fin N → ℂ, (∀ a, ‖z a‖ < r) → (∀ a, ‖w a‖ < r') → G2 θ z w ≠ 0) →
    ∑ x, θ x x ≠ 0
  | 0, θ, r, r', _, _, _, h => by
      have h0 := h (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0) (fun a => a.elim0)
      unfold G2 at h0
      rw [genPoly_fin0, genPoly_fin0] at h0
      rw [Finset.sum_eq_single (fun a => a.elim0) (fun y _ hy => absurd (Subsingleton.elim y _) hy)
        (fun h => absurd (Finset.mem_univ _) h)]
      exact h0
  | k + 1, θ, r, r', hr, hr', hrr, h => by
      have hsum : ∑ x, θ x x = ∑ x : Fin k → Fin 2,
          (θ (Fin.cons 0 x) (Fin.cons 0 x) + θ (Fin.cons 1 x) (Fin.cons 1 x)) := by
        rw [← (consEquiv2 k).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two,
          ← Finset.sum_add_distrib]
        rfl
      rw [hsum]
      apply full_contract k (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
        θ (Fin.cons 1 x) (Fin.cons 1 y)) r r' hr hr' hrr
      intro z w hz hw
      have hG' : G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y) +
          θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w +
            G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w := by
        unfold G2
        rw [← genPoly_add]
        congr 1
        funext x
        rw [genPoly_add]
      have hF : ∀ z1 w1 : ℂ, ‖z1‖ < r → ‖w1‖ < r' →
          G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w
          + z1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 0 y)) z w
          + w1 * G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 1 y)) z w
          + z1 * w1 * G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w ≠ 0 := by
        intro z1 w1 hz1 hw1
        rw [← G2_cons]
        apply h
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hz1
          · simpa using hz i
        · intro a
          refine Fin.cases ?_ (fun i => ?_) a
          · simpa using hw1
          · simpa using hw i
      have hA := hF 0 0 (by rw [norm_zero]; exact hr) (by rw [norm_zero]; exact hr')
      simp only [zero_mul, add_zero] at hA
      have hineq := asano hr hr' hF
      rw [hG']
      intro hzero
      have hda : G2 (fun x y => θ (Fin.cons 1 x) (Fin.cons 1 y)) z w =
          -G2 (fun x y => θ (Fin.cons 0 x) (Fin.cons 0 y)) z w := by
        linear_combination hzero
      rw [hda, norm_neg] at hineq
      have hpos := norm_pos_iff.mpr hA
      nlinarith

lemma eq_zero_of_genPoly : ∀ {m : ℕ} (ψ : Tensor m), (∀ z, genPoly ψ z = 0) → ψ = 0
  | 0, ψ, h => by
      funext x
      have h0 := h (fun _ => 0)
      unfold genPoly at h0
      rw [Finset.sum_eq_single x (fun y _ hy => absurd (Subsingleton.elim y x) hy)
        (fun hx => absurd (Finset.mem_univ x) hx)] at h0
      simpa using h0
  | k + 1, ψ, h => by
      have h0 : ∀ z', genPoly (slice ψ 0) z' = 0 := by
        intro z'
        have := h (Fin.cons 0 z')
        rw [genPoly_cons] at this
        simpa using this
      have h1 : ∀ z', genPoly (slice ψ 1) z' = 0 := by
        intro z'
        have := h (Fin.cons 1 z')
        rw [genPoly_cons, h0] at this
        simpa using this
      have e0 := eq_zero_of_genPoly (slice ψ 0) h0
      have e1 := eq_zero_of_genPoly (slice ψ 1) h1
      funext x
      rw [← Fin.cons_self_tail x]
      have hb : ∀ b : Fin 2, ψ (Fin.cons b (Fin.tail x)) = 0 := by
        intro b
        fin_cases b
        · exact congrFun e0 (Fin.tail x)
        · exact congrFun e1 (Fin.tail x)
      exact hb _

noncomputable def restr {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) (t : ℂ) : ℂ :=
  genPoly φ (fun a => z0 a + t * d a)

lemma restr_differentiable {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) :
    Differentiable ℂ (restr φ z0 d) := by
  unfold restr genPoly
  apply Differentiable.fun_sum
  intro x _
  apply Differentiable.mul (differentiable_const _)
  apply Differentiable.fun_finsetProd
  intro a _
  by_cases h : x a = 1
  · simp only [h, if_true]
    fun_prop
  · simp only [h, if_false]
    fun_prop

lemma restr_zero {n : ℕ} (φ : Tensor n) (z0 d : Fin n → ℂ) : restr φ z0 d 0 = genPoly φ z0 := by
  simp [restr]

lemma restr_sub_le {n : ℕ} (φ ψ : Tensor n) (z0 d : Fin n → ℂ) (ρ : ℝ) (t : ℂ) (ht : ‖t‖ ≤ ρ) :
    ‖restr φ z0 d t - restr ψ z0 d t‖ ≤
      (∑ x, ‖φ x - ψ x‖) * ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) := by
  unfold restr genPoly
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => ?_))
  rw [← sub_mul, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_prod]
  apply Finset.prod_le_prod
  · intro a _
    exact norm_nonneg _
  · intro a _
    have hρ : 0 ≤ ρ := le_trans (norm_nonneg _) ht
    split_ifs
    · calc ‖z0 a + t * d a‖ ≤ ‖z0 a‖ + ‖t * d a‖ := norm_add_le _ _
        _ = ‖z0 a‖ + ‖t‖ * ‖d a‖ := by rw [norm_mul]
        _ ≤ 1 + ‖z0 a‖ + ρ * ‖d a‖ := by
          nlinarith [norm_nonneg (d a), norm_nonneg (z0 a)]
    · rw [norm_one]
      have := norm_nonneg (z0 a)
      have := norm_nonneg (d a)
      nlinarith

theorem lyn_of_tendsto {n : ℕ} (r : Fin n → ℝ) (ψs : ℕ → Tensor n) (ψ : Tensor n)
    (hlim : ∀ x, Tendsto (fun j => ψs j x) atTop (𝓝 (ψ x)))
    (hLY : ∀ j, 1 ≤ j → IsLYn r (ψs j)) (hψ : ψ ≠ 0) :
    IsLYn r ψ := by
  refine ⟨(hLY 1 le_rfl).1, ?_⟩
  intro z0 hz0 hzero
  -- a point where the generating polynomial of `ψ` does not vanish
  obtain ⟨w, hw⟩ : ∃ w, genPoly ψ w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (eq_zero_of_genPoly ψ hcon)
  set d : Fin n → ℂ := w - z0 with hd
  have hF1 : restr ψ z0 d 1 = genPoly ψ w := by
    unfold restr
    congr 1
    funext a
    simp [hd]
  -- isolated zeros of the one-variable restriction of `f_ψ`
  have hana : AnalyticAt ℂ (restr ψ z0 d) 0 := (restr_differentiable ψ z0 d).analyticAt 0
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with hev | hev
  · have hon : AnalyticOnNhd ℂ (restr ψ z0 d) Set.univ :=
      fun t _ => (restr_differentiable ψ z0 d).analyticAt t
    have heq := hon.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) hev
    have h1 : restr ψ z0 d 1 = 0 := heq (Set.mem_univ 1)
    rw [hF1] at h1
    exact hw h1
  · -- the line stays in the polydisk near `t = 0`
    have hUopen : IsOpen {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      have hset : {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} =
          ⋂ a, {t : ℂ | ‖z0 a + t * d a‖ < r a} := by
        ext t
        simp
      rw [hset]
      apply isOpen_iInter_of_finite
      intro a
      exact isOpen_lt (by fun_prop) continuous_const
    have hU0 : (0 : ℂ) ∈ {t : ℂ | ∀ a, ‖z0 a + t * d a‖ < r a} := by
      simpa using hz0
    obtain ⟨ε', hε'pos, hε'⟩ := Metric.isOpen_iff.mp hUopen 0 hU0
    obtain ⟨ε, hεpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp hev
    set ρ : ℝ := min ε ε' / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρε : ρ < ε := by
      have := min_le_left ε ε'
      linarith
    have hρε' : ρ < ε' := by
      have := min_le_right ε ε'
      linarith
    -- the minimum `m > 0` of `|f_ψ|` on the circle `|t| = ρ`
    have hsph : IsCompact (Metric.sphere (0 : ℂ) ρ) := isCompact_sphere 0 ρ
    have hne : (Metric.sphere (0 : ℂ) ρ).Nonempty := by
      refine ⟨(ρ : ℂ), ?_⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
    obtain ⟨t0, ht0, hmin⟩ :=
      hsph.exists_isMinOn hne (restr_differentiable ψ z0 d).continuous.norm.continuousOn
    set m : ℝ := ‖restr ψ z0 d t0‖ with hm
    have hmpos : 0 < m := by
      have ht0n : ‖t0‖ = ρ := by simpa using ht0
      have hmem : t0 ∈ Metric.ball (0 : ℂ) ε ∩ {(0 : ℂ)}ᶜ := by
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, dist_zero_right, ht0n]
          exact hρε
        · intro h0
          rw [Set.mem_singleton_iff] at h0
          rw [h0, norm_zero] at ht0n
          linarith
      exact norm_pos_iff.mpr (hε hmem)
    -- uniform convergence on the closed disk and convergence at the centre
    set M : ℝ := ∏ a, (1 + ‖z0 a‖ + ρ * ‖d a‖) with hM
    have hS : Tendsto (fun j => ∑ x, ‖ψs j x - ψ x‖) atTop (𝓝 0) := by
      have h := tendsto_finsetSum (Finset.univ : Finset (Fin n → Fin 2))
        (fun x _ => ((hlim x).sub_const (ψ x)).norm)
      simpa using h
    have hg0 : Tendsto (fun j => restr (ψs j) z0 d 0) atTop (𝓝 0) := by
      have h : Tendsto (fun j => genPoly (ψs j) z0) atTop (𝓝 (genPoly ψ z0)) := by
        unfold genPoly
        exact tendsto_finsetSum _ (fun x _ => (hlim x).mul tendsto_const_nhds)
      rw [hzero] at h
      simpa [restr_zero] using h
    have hev1 : ∀ᶠ j in atTop, (∑ x, ‖ψs j x - ψ x‖) * M < m / 2 := by
      have h := hS.mul_const M
      rw [zero_mul] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ j in atTop, ‖restr (ψs j) z0 d 0‖ < m / 2 := by
      have h := hg0.norm
      rw [norm_zero] at h
      exact h.eventually (gt_mem_nhds (by positivity))
    obtain ⟨j, ⟨hj1, hj2⟩, hj3⟩ := (((eventually_ge_atTop 1).and hev1).and hev2).exists
    -- the restriction of `f_{ψ_j}` has no zero on the closed disk of radius `ρ`
    have hnz : ∀ t : ℂ, ‖t‖ ≤ ρ → restr (ψs j) z0 d t ≠ 0 := by
      intro t ht
      apply (hLY j hj1).2
      intro a
      have hmem : t ∈ Metric.ball (0 : ℂ) ε' := by
        rw [Metric.mem_ball, dist_zero_right]
        linarith
      exact hε' hmem a
    -- on the circle, `|f_{ψ_j}| > m/2`
    have hsphere : ∀ t ∈ Metric.sphere (0 : ℂ) ρ,
        ‖(fun t => (restr (ψs j) z0 d t)⁻¹) t‖ ≤ (m / 2)⁻¹ := by
      intro t ht
      have htn : ‖t‖ = ρ := by simpa using ht
      have h1 : m ≤ ‖restr ψ z0 d t‖ := isMinOn_iff.mp hmin t ht
      have h2 : ‖restr (ψs j) z0 d t - restr ψ z0 d t‖ < m / 2 :=
        lt_of_le_of_lt (restr_sub_le (ψs j) ψ z0 d ρ t htn.le) hj2
      have h3 : m / 2 < ‖restr (ψs j) z0 d t‖ := by
        have := norm_sub_norm_le (restr ψ z0 d t) (restr (ψs j) z0 d t)
        rw [norm_sub_rev] at this
        linarith
      show ‖(restr (ψs j) z0 d t)⁻¹‖ ≤ (m / 2)⁻¹
      rw [norm_inv]
      exact inv_anti₀ (by positivity) h3.le
    -- maximum modulus principle for `1 / f_{ψ_j}` on the disk
    have hdc : DiffContOnCl ℂ (fun t => (restr (ψs j) z0 d t)⁻¹) (Metric.ball (0 : ℂ) ρ) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball (0 : ℂ) hρpos.ne']
      intro t ht
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.inv ((restr_differentiable (ψs j) z0 d) t)
      apply hnz t
      simpa using ht
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
      (fun t ht => hsphere t (by rwa [frontier_ball (0 : ℂ) hρpos.ne'] at ht))
      (subset_closure (Metric.mem_ball_self hρpos))
    have hne0 : restr (ψs j) z0 d 0 ≠ 0 := hnz 0 (by rw [norm_zero]; exact hρpos.le)
    have hpos : 0 < ‖restr (ψs j) z0 d 0‖ := norm_pos_iff.mpr hne0
    have hmax' : ‖restr (ψs j) z0 d 0‖⁻¹ ≤ (m / 2)⁻¹ := by
      have := hmax
      simp only [norm_inv] at this
      exact this
    rw [inv_le_inv₀ hpos (by positivity)] at hmax'
    linarith

/-- The monomial `s^x = ∏_{a : x_a = 1} s_a`. -/
def mono {n : ℕ} (s : Fin n → ℂ) (x : Fin n → Fin 2) : ℂ := ∏ a, if x a = 1 then s a else 1

lemma genPoly_eq_mono {n : ℕ} (φ : Tensor n) (s : Fin n → ℂ) :
    genPoly φ s = ∑ x, φ x * mono s x := rfl

lemma genPoly_opTensor_append {n : ℕ} (M : QubitMatrix n) (s t : Fin n → ℂ) :
    genPoly (opTensor M) (Fin.append s t) = ∑ x, ∑ y, M x y * (mono s x * mono t y) := by
  rw [genPoly_opTensor]
  simp only [Fin.append_left, Fin.append_right]
  rfl

lemma append_split {n : ℕ} (Z : Fin (n + n) → ℂ) :
    Z = Fin.append (fun i => Z (Fin.castAdd n i)) (fun i => Z (Fin.natAdd n i)) := by
  funext c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
  · rw [Fin.append_right]

lemma norm_append_lt {n : ℕ} (s t : Fin n → ℂ) (r : ℝ) (hs : ∀ a, ‖s a‖ < r)
    (ht : ∀ a, ‖t a‖ < r) : ∀ c, ‖Fin.append s t c‖ < r := by
  intro c
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c
  · rw [Fin.append_left]
    exact hs i
  · rw [Fin.append_right]
    exact ht i

/-- `LY(r)` operators with `r > 1` are closed under multiplication. -/
theorem mul_LY {n : ℕ} (r : ℝ) (hr : 1 < r) (A B : QubitMatrix n) (hA : IsLY r (opTensor A))
    (hB : IsLY r (opTensor B)) : IsLY r (opTensor (A * B)) := by
  have hr0 : 0 < r := by linarith
  refine ⟨hr0, fun _ => hr0, ?_⟩
  intro Z hZ
  rw [append_split Z, genPoly_opTensor_append]
  set s : Fin n → ℂ := fun i => Z (Fin.castAdd n i) with hs
  set t : Fin n → ℂ := fun i => Z (Fin.natAdd n i) with ht
  have hs' : ∀ a, ‖s a‖ < r := fun a => hZ _
  have ht' : ∀ a, ‖t a‖ < r := fun a => hZ _
  have hsum : ∑ x, ∑ y, (A * B) x y * (mono s x * mono t y) =
      ∑ y, (∑ x, A x y * mono s x) * (∑ z, B y z * mono t z) := by
    simp only [Finset.sum_mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring
  rw [hsum]
  apply full_contract n (fun y y' => (∑ x, A x y * mono s x) * (∑ z, B y' z * mono t z))
    r r hr0 hr0 (by nlinarith)
  intro w w' hw hw'
  unfold G2
  have h1 : (fun y => genPoly (fun y' => (∑ x, A x y * mono s x) * (∑ z, B y' z * mono t z)) w') =
      fun y => (∑ x, A x y * mono s x) * genPoly (fun y' => ∑ z, B y' z * mono t z) w' := by
    funext y
    exact genPoly_const_mul _ _ _
  rw [h1]
  have hA' : genPoly (fun y => ∑ x, A x y * mono s x) w = genPoly (opTensor A) (Fin.append s w) := by
    rw [genPoly_opTensor_append, genPoly_eq_mono, Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    ring
  have hB' : genPoly (fun y' => ∑ z, B y' z * mono t z) w' =
      genPoly (opTensor B) (Fin.append w' t) := by
    rw [genPoly_opTensor_append, genPoly_eq_mono]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    ring
  have h2 : genPoly (fun y => (∑ x, A x y * mono s x) *
      genPoly (fun y' => ∑ z, B y' z * mono t z) w') w =
      genPoly (fun y => ∑ x, A x y * mono s x) w *
        genPoly (fun y' => ∑ z, B y' z * mono t z) w' := by
    rw [genPoly_eq_mono, genPoly_eq_mono (fun y => ∑ x, A x y * mono s x), Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  rw [h2, hA', hB']
  exact mul_ne_zero (hA.2.2 _ (norm_append_lt s w r hs' hw))
    (hB.2.2 _ (norm_append_lt w' t r hw' ht'))

/-- Powers of an `LY(r)` operator with `r > 1` stay in `LY(r)`. -/
theorem pow_LY {n : ℕ} (r : ℝ) (hr : 1 < r) (A : QubitMatrix n) (hA : IsLY r (opTensor A)) :
    ∀ k : ℕ, 1 ≤ k → IsLY r (opTensor (A ^ k))
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simpa using hA
  | k + 2, _ => by
      rw [pow_succ]
      exact mul_LY r hr _ _ (pow_LY r hr A hA (k + 1) (by omega)) hA

lemma isLY_smul_op {n : ℕ} (r : ℝ) (c : ℂ) (hc : c ≠ 0) (A : QubitMatrix n)
    (hA : IsLY r (opTensor A)) : IsLY r (opTensor (c • A)) := by
  refine ⟨hA.1, hA.2.1, ?_⟩
  intro z hz
  have : opTensor (c • A) = fun X => c * opTensor A X := rfl
  rw [this, genPoly_const_mul]
  exact mul_ne_zero hc (hA.2.2 z hz)

/-- Conjugation by a unitary commutes with powers. -/
lemma conj_pow {X : Type*} [Fintype X] [DecidableEq X] (U E : Matrix X X ℂ)
    (hUU : star U * U = 1) (hUU' : U * star U = 1) :
    ∀ k : ℕ, (U * E * star U) ^ k = U * E ^ k * star U
  | 0 => by simp [hUU']
  | k + 1 => by
      rw [pow_succ, conj_pow U E hUU hUU' k, pow_succ]
      calc U * E ^ k * star U * (U * E * star U)
          = U * E ^ k * (star U * U) * E * star U := by simp only [Matrix.mul_assoc]
        _ = U * (E ^ k * E) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma conj_apply {X : Type*} [Fintype X] [DecidableEq X] (U : Matrix X X ℂ) (v : X → ℂ)
    (x y : X) : (U * diagonal v * star U) x y = ∑ i, U x i * v i * star U i y := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.mul_diagonal]

lemma rank_conj {X : Type*} [Fintype X] [DecidableEq X] (U : Matrix X X ℂ)
    (hUU : star U * U = 1) (hUU' : U * star U = 1) (v : X → ℂ) :
    (U * diagonal v * star U).rank = Fintype.card {i // v i ≠ 0} := by
  have h1 : IsUnit (star U).det :=
    IsUnit.of_mul_eq_one U.det (by rw [← Matrix.det_mul, hUU, Matrix.det_one])
  have h2 : IsUnit U.det :=
    IsUnit.of_mul_eq_one (star U).det (by rw [← Matrix.det_mul, hUU', Matrix.det_one])
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ h1, Matrix.rank_mul_eq_right_of_isUnit_det _ _ h2,
    Matrix.rank_diagonal]

end LYT4

open LYT4 in
theorem solution {n : ℕ} (r : ℝ) (hr : 1 < r) (H : QubitMatrix n) (hH : H.IsHermitian)
    (hLY : IsLY r (opTensor H)) :
    ∃ μ : ℂ, End.HasEigenvalue (Matrix.toLin' H) μ ∧
      finrank ℂ (End.eigenspace (Matrix.toLin' H) μ) = 1 ∧
      ∀ ν : ℂ, End.HasEigenvalue (Matrix.toLin' H) ν → ν ≠ μ → ‖ν‖ < ‖μ‖ := by
  classical
  have hr0 : 0 < r := by linarith
  -- spectral decomposition `H = U diag(μ) U*`
  set μ : (Fin n → Fin 2) → ℝ := hH.eigenvalues with hμ
  set U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
    (hH.eigenvectorUnitary : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) with hU
  have hUU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hUU' : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : H = U * diagonal (fun i => ((μ i : ℝ) : ℂ)) * star U := by
    conv_lhs => rw [hH.spectral_theorem]
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  -- `H ≠ 0`
  have hH0 : H ≠ 0 := by
    intro h0
    have := hLY.2.2 (fun _ => 0) (fun _ => by simp; exact hr0)
    rw [genPoly_zero] at this
    apply this
    simp [opTensor, h0]
  -- the largest modulus `λ` of an eigenvalue
  have hne : (Finset.univ : Finset (Fin n → Fin 2)).Nonempty := Finset.univ_nonempty
  set lam : ℝ := Finset.univ.sup' hne (fun i => |μ i|) with hlam
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' hne (fun i => |μ i|)
  have hle : ∀ i, |μ i| ≤ lam := fun i => Finset.le_sup' (fun i => |μ i|) (Finset.mem_univ i)
  have hlampos : 0 < lam := by
    by_contra h
    push Not at h
    apply hH0
    rw [← hH.eigenvalues_eq_zero_iff]
    funext i
    exact abs_nonpos_iff.mp ((hle i).trans h)
  -- the powers `(H/λ)^k`
  set c : ℂ := ((lam⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by
    rw [hc, Complex.ofReal_ne_zero]
    exact inv_ne_zero hlampos.ne'
  have hcH : c • H = U * diagonal (fun i => ((μ i / lam : ℝ) : ℂ)) * star U := by
    ext x y
    rw [Matrix.smul_apply, hspec, conj_apply, conj_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hc]
    push_cast
    ring
  have hpowk : ∀ k : ℕ, (c • H) ^ k =
      U * diagonal (fun i => ((μ i / lam : ℝ) : ℂ) ^ k) * star U := by
    intro k
    rw [hcH, conj_pow U _ hUU hUU' k, Matrix.diagonal_pow]
    rfl
  -- the spectral projector onto the eigenvalues of largest modulus
  set d : (Fin n → Fin 2) → ℂ := fun i => if |μ i| = lam then 1 else 0 with hd
  set Pr : QubitMatrix n := U * diagonal d * star U with hPr
  have hPr_herm : Pr.IsHermitian := by
    ext x y
    rw [Matrix.conjTranspose_apply, hPr, conj_apply, conj_apply, star_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [star_mul', Matrix.star_apply, star_star]
    have : star (d i) = d i := by
      simp only [hd]
      split_ifs <;> simp
    rw [this]
    ring
  have hPr_idem : Pr * Pr = Pr := by
    have h1 : Pr * Pr = U * (diagonal d * diagonal d) * star U := by
      rw [hPr]
      calc U * diagonal d * star U * (U * diagonal d * star U)
          = U * diagonal d * (star U * U) * diagonal d * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * (diagonal d * diagonal d) * star U := by
            rw [hUU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    have hdd : (fun i => d i * d i) = d := by
      funext i
      simp only [hd]
      split_ifs <;> simp
    rw [h1, Matrix.diagonal_mul_diagonal, hdd]
  have hdi : ∀ i, d i ≠ 0 ↔ |μ i| = lam := by
    intro i
    simp only [hd]
    split_ifs with h <;> simp [h]
  have hPr_ne : Pr ≠ 0 := by
    intro h0
    have hrk := rank_conj U hUU hUU' d
    rw [← hPr, h0, Matrix.rank_zero] at hrk
    have hpos : 0 < Fintype.card {i // d i ≠ 0} :=
      Fintype.card_pos_iff.mpr ⟨⟨i0, (hdi i0).mpr hi0.symm⟩⟩
    omega
  -- `(H/λ)^{2m} → Pr` entrywise
  have hconv : ∀ i, Tendsto (fun m : ℕ => ((μ i / lam : ℝ) : ℂ) ^ (2 * m)) atTop (𝓝 (d i)) := by
    intro i
    have hq0 : 0 ≤ (μ i / lam) ^ 2 := sq_nonneg _
    have heq : (fun m : ℕ => ((μ i / lam : ℝ) : ℂ) ^ (2 * m)) =
        fun m : ℕ => ((((μ i / lam) ^ 2) ^ m : ℝ) : ℂ) := by
      funext m
      push_cast
      rw [pow_mul]
    rw [heq]
    by_cases hi : |μ i| = lam
    · have hq1 : (μ i / lam) ^ 2 = 1 := by
        rw [div_pow, ← sq_abs, hi, div_self (pow_ne_zero 2 hlampos.ne')]
      have hdi1 : d i = 1 := by simp [hd, hi]
      rw [hq1, hdi1]
      simp
    · have hlt : |μ i| < lam := lt_of_le_of_ne (hle i) hi
      have hq1 : (μ i / lam) ^ 2 < 1 := by
        rw [div_pow, ← sq_abs, div_lt_one (pow_pos hlampos 2)]
        exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      have hdi0 : d i = 0 := by simp [hd, hi]
      rw [hdi0]
      have h := (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
      rw [Complex.ofReal_zero] at h
      exact h
  have hlim : ∀ X, Tendsto (fun m : ℕ => opTensor ((c • H) ^ (2 * m)) X) atTop
      (𝓝 (opTensor Pr X)) := by
    intro X
    simp only [opTensor]
    simp only [hpowk, hPr, conj_apply]
    apply tendsto_finsetSum
    intro i _
    exact (tendsto_const_nhds.mul (hconv i)).mul tendsto_const_nhds
  have hLYm : ∀ m : ℕ, 1 ≤ m → IsLYn (fun _ => r) (opTensor ((c • H) ^ (2 * m))) := by
    intro m hm
    exact (pow_LY r hr (c • H) (isLY_smul_op r c hc0 H hLY) (2 * m) (by omega)).2
  have hopne : opTensor Pr ≠ 0 := by
    intro h0
    apply hPr_ne
    ext x y
    have := congrFun h0 (Fin.append x y)
    simp only [opTensor, Fin.append_left, Fin.append_right, Pi.zero_apply] at this
    simpa using this
  have hPrLY : IsLY r (opTensor Pr) :=
    ⟨hr0, lyn_of_tendsto (fun _ => r) (fun m => opTensor ((c • H) ^ (2 * m))) (opTensor Pr)
      hlim hLYm hopne⟩
  -- Lemma 6: the projector has rank at most one
  have hcard : Fintype.card {i // d i ≠ 0} ≤ 1 := by
    have h := LeeYangTensors.lemma_6 r hr Pr hPr_herm hPr_idem hPrLY
    rw [hPr, rank_conj U hUU hUU' d] at h
    omega
  have huniq : ∀ j, |μ j| = lam → j = i0 := by
    intro j hj
    have h1 : d j ≠ 0 := (hdi j).mpr hj
    have h2 : d i0 ≠ 0 := (hdi i0).mpr hi0.symm
    have := Fintype.card_le_one_iff.mp hcard ⟨j, h1⟩ ⟨i0, h2⟩
    exact congrArg Subtype.val this
  -- conclusion
  refine ⟨((μ i0 : ℝ) : ℂ), ?_, ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      hH.spectrum_eq_image_range]
    exact ⟨μ i0, Set.mem_range_self i0, rfl⟩
  · rw [Module.End.eigenspace_def]
    have hlin : Matrix.toLin' H - ((μ i0 : ℝ) : ℂ) • (1 : End ℂ ((Fin n → Fin 2) → ℂ)) =
        Matrix.toLin' (H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n)) := by
      rw [map_sub, map_smul, Matrix.toLin'_one]
      rfl
    rw [hlin]
    have hrn := LinearMap.finrank_range_add_finrank_ker
      (Matrix.toLin' (H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n)))
    rw [Module.finrank_fintype_fun_eq_card] at hrn
    have hshift : H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n) =
        U * diagonal (fun i => ((μ i : ℝ) : ℂ) - ((μ i0 : ℝ) : ℂ)) * star U := by
      have h1 : ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n) =
          U * diagonal (fun _ => ((μ i0 : ℝ) : ℂ)) * star U := by
        rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
      rw [h1]
      conv_lhs => rw [hspec]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    have hrank : Module.finrank ℂ (LinearMap.range
        (Matrix.toLin' (H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n)))) =
        Fintype.card {i // ¬ μ i = μ i0} := by
      rw [Matrix.toLin'_apply']
      have := rank_conj U hUU hUU' (fun i => ((μ i : ℝ) : ℂ) - ((μ i0 : ℝ) : ℂ))
      rw [← hshift] at this
      rw [show Module.finrank ℂ (LinearMap.range
          (H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n)).mulVecLin) =
          (H - ((μ i0 : ℝ) : ℂ) • (1 : QubitMatrix n)).rank from rfl, this]
      apply Fintype.card_congr
      apply Equiv.subtypeEquivRight
      intro i
      rw [sub_ne_zero, Ne, Complex.ofReal_inj]
    have hone : Fintype.card {i // μ i = μ i0} = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨i0, rfl⟩, fun ⟨j, hj⟩ => Subtype.ext ?_⟩
      exact huniq j (by rw [hj, ← hi0])
    have hcompl := Fintype.card_subtype_compl (fun i => μ i = μ i0)
    have hpos : 0 < Fintype.card (Fin n → Fin 2) := Fintype.card_pos
    rw [hrank, hcompl, hone] at hrn
    omega
  · intro ν hν hne'
    rw [Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
      hH.spectrum_eq_image_range] at hν
    obtain ⟨t, ⟨j, rfl⟩, rfl⟩ := hν
    have hj : j ≠ i0 := fun h => hne' (by rw [h]; rfl)
    have hlt : |μ j| < lam := lt_of_le_of_ne (hle j) (fun h => hj (huniq j h))
    show ‖((μ j : ℝ) : ℂ)‖ < ‖((μ i0 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, ← hi0]
    exact hlt
