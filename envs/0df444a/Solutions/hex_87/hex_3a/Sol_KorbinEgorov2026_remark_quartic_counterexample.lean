-- Prove2me | solution 1 for KorbinEgorov2026.remark_quartic_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:04:25.20847+00:00
-- url     : https://prove2.me/submissions/9092fb1e-ac71-4d68-b423-6137075ac439

import Definitions.hex_5f.hex_f0.Def_KorbinEgorov2026_Defs
import Mathlib
set_option autoImplicit false

set_option autoImplicit false

namespace KorbinEgorov2026

open Polynomial Finset

theorem evalP_two (q : Fin 2 → ℝ) (z : ℂ) :
    evalP q z = z ^ 2 + (q 0 : ℂ) * z + (q 1 : ℂ) := by
  simp [evalP, Fin.sum_univ_two]
  ring

/-- A complex root of `w² + b₁ w + b₂` with `b₁, b₂ > 0` has negative real part. -/
theorem quad_re_neg (b1 b2 : ℝ) (h1 : 0 < b1) (h2 : 0 < b2) (w : ℂ)
    (hw : w ^ 2 + (b1 : ℂ) * w + (b2 : ℂ) = 0) : w.re < 0 := by
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  simp [sq, Complex.mul_re, Complex.mul_im] at hre him
  by_contra hx
  rw [not_lt] at hx
  have hy : w.im * (2 * w.re + b1) = 0 := by linarith
  rcases mul_eq_zero.mp hy with hy0 | hy0
  · rw [hy0] at hre
    nlinarith
  · linarith

/-- Necessity half for one quadratic: roots left of `-δ` force `a₁ > 2δ` and `p(-δ) > 0`. -/
theorem quad_nec (a1 a2 δ : ℝ)
    (h : ∀ z : ℂ, z ^ 2 + (a1 : ℂ) * z + (a2 : ℂ) = 0 → z.re < -δ) :
    2 * δ < a1 ∧ 0 < a2 - a1 * δ + δ ^ 2 := by
  set D := a1 ^ 2 - 4 * a2 with hD
  rcases le_or_gt 0 D with hD0 | hD0
  · set s := Real.sqrt D with hs
    have hss : s * s = D := Real.mul_self_sqrt hD0
    have hroot : ∀ r : ℝ, r ^ 2 + a1 * r + a2 = 0 → r < -δ := by
      intro r hr
      have := h (r : ℂ) (by exact_mod_cast hr)
      simpa using this
    have hp := hroot ((-a1 + s) / 2) (by nlinarith)
    have hm := hroot ((-a1 - s) / 2) (by nlinarith)
    refine ⟨by linarith, ?_⟩
    have hid : a2 - a1 * δ + δ ^ 2 = (-δ - (-a1 + s) / 2) * (-δ - (-a1 - s) / 2) := by
      nlinarith
    rw [hid]
    apply mul_pos <;> linarith
  · set s := Real.sqrt (-D) with hs
    have hss : s * s = -D := Real.mul_self_sqrt (by linarith)
    have hz := h ⟨-a1 / 2, s / 2⟩ (by
      apply Complex.ext
      · simp [sq, Complex.mul_re]
        nlinarith
      · simp [sq, Complex.mul_im]
        ring)
    simp at hz
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (δ - a1 / 2)]

/-- Sufficiency for one quadratic: `a₁ ≥ 2ε` and `a₂ ≥ ε a₁` put every root left of `-ε/2`. -/
theorem quad_suff (a1 a2 ε : ℝ) (hε : 0 < ε) (h1 : 2 * ε ≤ a1) (h2 : ε * a1 ≤ a2) (z : ℂ)
    (hz : z ^ 2 + (a1 : ℂ) * z + (a2 : ℂ) = 0) : z.re < -(ε / 2) := by
  have hw : (z + ((ε / 2 : ℝ) : ℂ)) ^ 2 + ((a1 - 2 * (ε / 2) : ℝ) : ℂ) *
      (z + ((ε / 2 : ℝ) : ℂ)) + ((a2 - a1 * (ε / 2) + (ε / 2) ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination hz
  have := quad_re_neg _ _ (by linarith) (by nlinarith) _ hw
  simp at this
  linarith

/-- Lemma 1 (quadratic case): `{x² + a₁x + a₂ : (a₁, a₂) ∈ Q}` is uniformly Hurwitz stable iff
`inf_Q a₁/2 > 0` and `inf_Q a₂/a₁ > 0`. -/
theorem lemma_1 (Q : Set (Fin 2 → ℝ)) :
    IsUniformlyHurwitz Q ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Q, ε ≤ q 0 / 2 ∧ ε ≤ q 1 / q 0 := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ / 2, by linarith, fun q hq => ?_⟩
    obtain ⟨ha1, hb2⟩ := quad_nec (q 0) (q 1) δ (fun z hz => h q hq z (by rw [evalP_two]; exact hz))
    have ha1p : 0 < q 0 := by linarith
    refine ⟨by linarith, ?_⟩
    rw [le_div_iff₀ ha1p]
    nlinarith
  · rintro ⟨ε, hε, h⟩
    refine ⟨ε / 2, by linarith, fun q hq z hz => ?_⟩
    obtain ⟨h1, h2⟩ := h q hq
    have ha1p : 0 < q 0 := by linarith
    rw [le_div_iff₀ ha1p] at h2
    exact quad_suff (q 0) (q 1) ε hε (by linarith) (by linarith) z (by rw [evalP_two] at hz; exact hz)

theorem hurwitzMinor_one {n : ℕ} (q : Fin n → ℝ) (hn : 1 ≤ n) :
    hurwitzMinor q 1 = q ⟨0, by omega⟩ := by
  rw [hurwitzMinor, Matrix.det_fin_one]
  simp [coeffA, hn]

theorem shiftCoeff_two_zero (q : Fin 2 → ℝ) (δ : ℝ) : shiftCoeff q δ 0 = q 0 - 2 * δ := by
  simp [shiftCoeff, Finset.sum_range_succ, coeffA]
  ring

theorem dMinor_two (q : Fin 2 → ℝ) : dMinor q 1 = 2 := by
  have h : (fun δ : ℝ => hurwitzMinor (shiftCoeff q δ) 1) = fun δ => q 0 - 2 * δ := by
    funext δ
    rw [hurwitzMinor_one _ (by norm_num)]
    exact shiftCoeff_two_zero q δ
  rw [dMinor, h]
  have hd : HasDerivAt (fun δ : ℝ => q 0 - 2 * δ) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub (q 0)
  rw [hd.deriv]
  norm_num

theorem uniform_imp_stable {n : ℕ} (Q : Set (Fin n → ℝ)) (h : IsUniformlyHurwitz Q) :
    ∀ q ∈ Q, IsHurwitzStable q := by
  obtain ⟨δ, hδ, h⟩ := h
  intro q hq z hz
  have := h q hq z hz
  linarith

/-- Theorem 1 in the case `n = 2`, stated with the general Hurwitz-determinant definitions. -/
theorem theorem_main_two (Q : Set (Fin 2 → ℝ)) :
    IsUniformlyHurwitz Q ↔ (∀ q ∈ Q, IsHurwitzStable q) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ q ∈ Q,
      ε ≤ hurwitzMinor q 1 / dMinor q 1 ∧ ε ≤ q 1 / q 0 := by
  have hm : ∀ q : Fin 2 → ℝ, hurwitzMinor q 1 / dMinor q 1 = q 0 / 2 := by
    intro q
    rw [hurwitzMinor_one q (by norm_num), dMinor_two]
    rfl
  simp only [hm]
  constructor
  · intro h
    exact ⟨uniform_imp_stable Q h, (lemma_1 Q).mp h⟩
  · rintro ⟨-, h⟩
    exact (lemma_1 Q).mpr h

theorem gc0_eq {l : ℕ} (ρ : Fin l → ℂ) : gc0 ρ = ∏ i, ρ i := by
  simp [gc0, eval_prod]

theorem gc1_eq {l : ℕ} (ρ : Fin l → ℂ) : gc1 ρ = ∑ i, ∏ j ∈ univ.erase i, ρ j := by
  simp [gc1, derivative_prod_finset, eval_finsetSum, eval_prod]

theorem gc1_eq_mul {l : ℕ} (ρ : Fin l → ℂ) (hρ : ∀ i, ρ i ≠ 0) :
    gc1 ρ = gc0 ρ * ∑ i, (ρ i)⁻¹ := by
  rw [gc1_eq, gc0_eq, mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← prod_erase_mul univ ρ (mem_univ i), mul_assoc, mul_inv_cancel₀ (hρ i), mul_one]

theorem gc_ratio {l : ℕ} (ρ : Fin l → ℂ) (hρ : ∀ i, ρ i ≠ 0) :
    gc0 ρ / gc1 ρ = (∑ i, (ρ i)⁻¹)⁻¹ := by
  have h0 : gc0 ρ ≠ 0 := by
    rw [gc0_eq]
    exact prod_ne_zero_iff.mpr fun i _ => hρ i
  rw [gc1_eq_mul ρ hρ, div_mul_eq_div_div, div_self h0, one_div]

theorem re_inv_le (z : ℂ) (δ : ℝ) (hδ : 0 < δ) (hz : δ ≤ z.re) : (z⁻¹).re ≤ 1 / δ := by
  have hre : 0 < z.re := by linarith
  have hn : z.re * z.re ≤ Complex.normSq z := Complex.re_sq_le_normSq z
  have hnp : 0 < Complex.normSq z := by nlinarith
  rw [Complex.inv_re, div_le_div_iff₀ hnp hδ]
  nlinarith

theorem re_inv_pos (z : ℂ) (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hn : z.re * z.re ≤ Complex.normSq z := Complex.re_sq_le_normSq z
  rw [Complex.inv_re]
  exact div_pos hz (by nlinarith)

/-- If `S` is real with positive real part, then `S⁻¹` has real part `1 / S.re`. -/
theorem inv_re_of_real (S : ℂ) (hS : 0 < S.re) (him : (S⁻¹).im = 0) : (S⁻¹).re = 1 / S.re := by
  have hn : 0 < Complex.normSq S := by
    have := Complex.re_sq_le_normSq S
    nlinarith
  have hSim : S.im = 0 := by
    rw [Complex.inv_im, div_eq_zero_iff] at him
    rcases him with h | h
    · linarith
    · linarith
  rw [Complex.inv_re, Complex.normSq_apply, hSim]
  field_simp
  ring

/-- Lemma 4: for `g(x) = ∏ (ρ_i - x) = c₀ - c₁x + ...` of degree `l > 0` with real `c₀ / c₁`
and `Re ρ_i ≥ δ > 0` for all roots, `c₀ / c₁ ≥ δ / l`. -/
theorem lemma_ness {l : ℕ} (ρ : Fin l → ℂ) (δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hρ : ∀ i, δ ≤ (ρ i).re) (hreal : (gc0 ρ / gc1 ρ).im = 0) :
    δ / l ≤ (gc0 ρ / gc1 ρ).re := by
  have hne : ∀ i, ρ i ≠ 0 := fun i h => by
    have := hρ i
    rw [h, Complex.zero_re] at this
    linarith
  rw [gc_ratio ρ hne] at hreal ⊢
  set S := ∑ i, (ρ i)⁻¹ with hSdef
  have hSre : S.re = ∑ i, ((ρ i)⁻¹).re := by rw [hSdef, Complex.re_sum]
  have hpos : 0 < S.re := by
    rw [hSre]
    have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
    exact Finset.sum_pos (fun i _ => re_inv_pos _ (by linarith [hρ i])) univ_nonempty
  have hle : S.re ≤ l / δ := by
    rw [hSre]
    calc ∑ i, ((ρ i)⁻¹).re ≤ ∑ _i : Fin l, 1 / δ :=
          Finset.sum_le_sum fun i _ => re_inv_le _ δ hδ (hρ i)
      _ = l / δ := by simp [div_eq_mul_inv]
  rw [inv_re_of_real S hpos hreal]
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  rw [div_le_div_iff₀ hlpos hpos]
  rw [le_div_iff₀ hδ] at hle
  linarith

/-- Lemma 5: for `g(x) = ∏ (ρ_i - x)` with real `c₀ / c₁ ≥ δ`, all `Re ρ_i > 0` and a real
root `x`, the root satisfies `x ≥ δ`. -/
theorem lemma_suff {l : ℕ} (ρ : Fin l → ℂ) (δ : ℝ)
    (hρ : ∀ i, 0 < (ρ i).re) (x : ℝ) (k : Fin l) (hk : ρ k = x)
    (hreal : (gc0 ρ / gc1 ρ).im = 0) (hc : δ ≤ (gc0 ρ / gc1 ρ).re) : δ ≤ x := by
  have hne : ∀ i, ρ i ≠ 0 := fun i h => by
    have := hρ i
    rw [h, Complex.zero_re] at this
    linarith
  rw [gc_ratio ρ hne] at hreal hc
  set S := ∑ i, (ρ i)⁻¹ with hSdef
  have hx : 0 < x := by simpa [hk] using hρ k
  have hSre : S.re = ∑ i, ((ρ i)⁻¹).re := by rw [hSdef, Complex.re_sum]
  have hge : 1 / x ≤ S.re := by
    rw [hSre]
    have h1 : ((ρ k)⁻¹).re = 1 / x := by
      rw [hk, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => ((ρ i)⁻¹).re)
      (fun i _ => (re_inv_pos _ (hρ i)).le) (mem_univ k)
  have hpos : 0 < S.re := lt_of_lt_of_le (by positivity) hge
  rw [inv_re_of_real S hpos hreal] at hc
  have : 1 / S.re ≤ x := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hx] at hge
    linarith
  linarith

theorem lam_one : lam 1 = Real.pi ^ 2 := by simp [lam]

theorem lam_one_pos : 0 < lam 1 := by
  rw [lam_one]
  exact pow_pos Real.pi_pos 2

theorem lam_ge_one (k : ℕ) (hk : 1 ≤ k) : lam 1 ≤ lam k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [lam, Nat.cast_one, one_pow, mul_one]
  have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith [pow_pos Real.pi_pos 2]

theorem lam_ge_nat (k : ℕ) : (k : ℝ) ≤ lam k := by
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  simp only [lam]
  rcases eq_or_lt_of_le hk with h | h
  · rw [← h]; simp
  · have : (k : ℝ) ≤ (k : ℝ) ^ 2 ∨ (k : ℝ) < 1 := by
      by_cases h1 : (1 : ℝ) ≤ k
      · left; nlinarith
      · right; linarith
    rcases this with h2 | h2
    · nlinarith
    · have : (k : ℝ) = 0 := by
        have hk0 : k = 0 := by
          by_contra hne
          have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
          linarith
        simp [hk0]
      rw [this]; simp

/-- Section 6.1 (heat equation with kernel `β e^{αt}`): the family
`s² + (λ_k - α)s - (β + λ_k α)`, `k ≥ 1`, is uniformly Hurwitz stable iff `α < 0` and
`λ₁ α + β < 0`, matching Li et al. (2024), Theorem 1.1. -/
theorem heat_exponential (α β : ℝ) :
    IsUniformlyHurwitz (heatFamily α β) ↔ α < 0 ∧ lam 1 * α + β < 0 := by
  rw [lemma_1]
  have hmem : ∀ (P : (Fin 2 → ℝ) → Prop),
      (∀ q ∈ heatFamily α β, P q) ↔ ∀ k : ℕ, 1 ≤ k → P ![lam k - α, -(β + lam k * α)] := by
    intro P
    constructor
    · intro h k hk
      exact h _ ⟨k, hk, rfl⟩
    · rintro h q ⟨k, hk, rfl⟩
      exact h k hk
  constructor
  · rintro ⟨ε, hε, h⟩
    rw [hmem] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    obtain ⟨h1a, h1b⟩ := h 1 le_rfl
    have hd1 : 0 < lam 1 - α := by linarith
    rw [le_div_iff₀ hd1] at h1b
    refine ⟨?_, by nlinarith⟩
    by_contra hα
    rw [not_lt] at hα
    have hpos : 0 < α + ε := by linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((ε * α - β) / (α + ε))
    obtain ⟨hka, hkb⟩ := h (N + 1) (by omega)
    have hdk : 0 < lam (N + 1) - α := by linarith
    rw [le_div_iff₀ hdk] at hkb
    have hlk : (N : ℝ) < lam (N + 1) := by
      have := lam_ge_nat (N + 1)
      push_cast at this
      linarith
    rw [div_lt_iff₀ hpos] at hN
    nlinarith
  · rintro ⟨hα, hβ⟩
    have hl1 := lam_one_pos
    have hd1 : 0 < lam 1 - α := by linarith
    set f1 := -(β + lam 1 * α) / (lam 1 - α) with hf1
    have hf1pos : 0 < f1 := div_pos (by linarith) hd1
    set m := min f1 (-α) with hm
    have hmpos : 0 < m := lt_min hf1pos (by linarith)
    refine ⟨min (lam 1 / 2) m, lt_min (by linarith) hmpos, ?_⟩
    rw [hmem]
    intro k hk
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hlk := lam_ge_one k hk
    have hdk : 0 < lam k - α := by linarith
    refine ⟨?_, ?_⟩
    · have := min_le_left (lam 1 / 2) m
      linarith
    · have h1 := min_le_right (lam 1 / 2) m
      have hmf : m ≤ f1 := min_le_left _ _
      have hma : m ≤ -α := min_le_right _ _
      rw [hf1, le_div_iff₀ hd1] at hmf
      have : m ≤ -(β + lam k * α) / (lam k - α) := by
        rw [le_div_iff₀ hdk]
        nlinarith
      linarith

theorem evalP_four (q : Fin 4 → ℝ) (z : ℂ) :
    evalP q z = z ^ 4 + (q 0 : ℂ) * z ^ 3 + (q 1 : ℂ) * z ^ 2 + (q 2 : ℂ) * z + (q 3 : ℂ) := by
  simp [evalP, Fin.sum_univ_four]
  ring

theorem quartic_minor2 : hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 0 := by
  simp [hurwitzMinor, Matrix.det_fin_two, coeffA]

theorem quartic_minor3 : hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -1 := by
  simp [hurwitzMinor, Matrix.det_fin_three, coeffA]

theorem quartic_shift (δ : ℝ) : hurwitzMinor (shiftCoeff (![1, 1, 1, 1] : Fin 4 → ℝ) δ) 3 =
    -1 + 4 * δ - 40 * δ ^ 3 + 80 * δ ^ 4 - 96 * δ ^ 5 + 64 * δ ^ 6 := by
  simp [hurwitzMinor, Matrix.det_fin_three, coeffA, shiftCoeff, Finset.sum_range_succ,
    Nat.choose_two_right]
  ring

theorem quartic_dMinor : dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -4 := by
  rw [dMinor, funext quartic_shift]
  have hd : HasDerivAt (fun δ : ℝ => -1 + 4 * δ - 40 * δ ^ 3 + 80 * δ ^ 4 - 96 * δ ^ 5
      + 64 * δ ^ 6) 4 0 := by
    have h1 := hasDerivAt_id (0 : ℝ)
    have hp : ∀ m : ℕ, HasDerivAt (fun δ : ℝ => δ ^ m) ((m : ℝ) * 0 ^ (m - 1)) 0 :=
      fun m => by simpa using hasDerivAt_pow m (0 : ℝ)
    have := ((((((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add (h1.const_mul 4)).sub
      ((hp 3).const_mul 40)).add ((hp 4).const_mul 80)).sub ((hp 5).const_mul 96)).add
      ((hp 6).const_mul 64))
    refine (this.congr_deriv (by norm_num)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    simp
  rw [hd.deriv]

theorem quartic_root : ∃ z : ℂ, evalP (![1, 1, 1, 1] : Fin 4 → ℝ) z = 0 ∧ 0 < z.re := by
  set x : ℝ := 2 * Real.pi / 5 with hx
  have hxpos : 0 < x := by positivity
  have hxlt : x < Real.pi / 2 := by rw [hx]; linarith [Real.pi_pos]
  refine ⟨Complex.exp (x * Complex.I), ?_, ?_⟩
  · set z := Complex.exp (x * Complex.I) with hz
    have h5 : z ^ 5 = 1 := by
      rw [hz, ← Complex.exp_nat_mul, ← Complex.exp_two_pi_mul_I, hx]
      congr 1
      push_cast
      ring
    have hne : z - 1 ≠ 0 := by
      intro h
      have him : z.im = 0 := by
        have : z = 1 := by linear_combination h
        rw [this, Complex.one_im]
      rw [hz, Complex.exp_ofReal_mul_I_im] at him
      have := Real.sin_pos_of_pos_of_lt_pi hxpos (by linarith [Real.pi_pos])
      linarith
    rw [evalP_four]
    simp
    have : (z - 1) * (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = 0 := by linear_combination h5
    exact (mul_eq_zero.mp this).resolve_left hne
  · rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxlt⟩

/-- Remark 2 (`n = 4`): for `Q = {(1, 1, 1, 1)}` both ratios of Theorem 1 are positive
(`Δ₃ / Δ'₃ = 1/4`, `a₄ / a₃ = 1`) with `Δ₂ = 0`, `Δ₃ = -1`, `Δ'₃ = -4`, yet
`x⁴ + x³ + x² + x + 1` has a root in the open right half-plane, so it is not Hurwitz stable. -/
theorem remark_quartic_counterexample_arch :
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 0 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -1 ∧
    dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -4 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 / 4 ∧
    (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 ∧
    ¬ IsHurwitzStable (![1, 1, 1, 1] : Fin 4 → ℝ) := by
  refine ⟨quartic_minor2, quartic_minor3, quartic_dMinor, ?_, by simp, ?_⟩
  · rw [quartic_minor3, quartic_dMinor]
    norm_num
  · intro h
    obtain ⟨z, hz, hre⟩ := quartic_root
    have := h z hz
    linarith

/-- Section 6.4: for the kernel `-e^{-2t} - 3e^{-4t}` every characteristic polynomial
`s⁴ + 6s³ + (8 + λ_k)s² + 2λ_k s - 2λ_k`, `k ≥ 1`, has a positive real root, so no member is
Hurwitz stable (although each exponential alone satisfies `α < β < 0`). -/
theorem sums_do_not_decouple (k : ℕ) (hk : 1 ≤ k) :
    ∃ z : ℂ, evalP (sumExpPoly k) z = 0 ∧ 0 < z.re := by
  have hl : 0 < lam k := lt_of_lt_of_le lam_one_pos (lam_ge_one k hk)
  set L := lam k with hL
  let f : ℝ → ℝ := fun x => x ^ 4 + 6 * x ^ 3 + (8 + L) * x ^ 2 + 2 * L * x - 2 * L
  have hc : ContinuousOn f (Set.Icc 0 1) := by fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    constructor
    · simp only [f]; nlinarith
    · simp only [f]; nlinarith
  obtain ⟨x, ⟨hx0, -⟩, hfx⟩ := intermediate_value_Icc (zero_le_one) hc hmem
  have hxne : x ≠ 0 := by
    rintro rfl
    simp only [f] at hfx
    nlinarith
  refine ⟨(x : ℂ), ?_, ?_⟩
  · rw [evalP_four]
    simp [sumExpPoly]
    have : ((x ^ 4 + 6 * x ^ 3 + (8 + L) * x ^ 2 + 2 * L * x - 2 * L : ℝ) : ℂ) = 0 := by
      exact_mod_cast hfx
    push_cast at this ⊢
    linear_combination this
  · simpa using lt_of_le_of_ne hx0 (Ne.symm hxne)

/-! Non-vacuity, edge and negative tests. -/

-- Lemma 1 accepts a stable family: `x² + 2x + 2` (roots `-1 ± i`).
example : IsUniformlyHurwitz ({![2, 2]} : Set (Fin 2 → ℝ)) := by
  rw [lemma_1]
  refine ⟨1, one_pos, ?_⟩
  intro q hq
  rw [Set.mem_singleton_iff] at hq
  subst hq
  norm_num

-- Negative: `x² + 1` (roots `± i` on the axis) is rejected.
example : ¬ IsUniformlyHurwitz ({![0, 1]} : Set (Fin 2 → ℝ)) := by
  rw [lemma_1]
  rintro ⟨ε, hε, h⟩
  have := (h ![0, 1] rfl).1
  norm_num at this
  linarith

-- Negative: `x² + t x + 1`, `t ≥ 1`: each member is stable but `a₂ / a₁ = 1/t → 0`.
example : ¬ IsUniformlyHurwitz {q : Fin 2 → ℝ | ∃ t : ℕ, 1 ≤ t ∧ q = ![(t : ℝ), 1]} := by
  rw [lemma_1]
  rintro ⟨ε, hε, h⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN1 : 1 ≤ N + 1 := by omega
  have := (h ![((N + 1 : ℕ) : ℝ), 1] ⟨N + 1, hN1, rfl⟩).2
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
  have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hpos] at this
  rw [div_lt_iff₀ hε] at hN
  push_cast at this
  nlinarith

-- Heat application: a stable instance and an unstable instance.
example : IsUniformlyHurwitz (heatFamily (-1) (-5)) := by
  rw [heat_exponential, lam_one]
  constructor
  · norm_num
  · nlinarith [pow_pos Real.pi_pos 2]

example : ¬ IsUniformlyHurwitz (heatFamily 1 (-20)) := by
  rw [heat_exponential]
  norm_num

-- Lemma 3 and Lemma 4 hypotheses are satisfiable (`ρ = (1)`, `g(x) = 1 - x`).
example : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ (gc0 ![(1 : ℂ)] / gc1 ![(1 : ℂ)]).re := by
  refine lemma_ness ![(1 : ℂ)] 1 one_pos one_pos (fun i => by fin_cases i; simp) ?_
  rw [gc_ratio _ (fun i => by fin_cases i; simp)]
  simp

example : (1 : ℝ) ≤ 1 := by
  refine lemma_suff ![(1 : ℂ)] 1 (fun i => by fin_cases i; simp) 1 0 (by simp) ?_ ?_
  · rw [gc_ratio _ (fun i => by fin_cases i; simp)]
    simp
  · rw [gc_ratio _ (fun i => by fin_cases i; simp)]
    simp

-- Section 6.4 at `k = 1`.
example : ¬ IsHurwitzStable (sumExpPoly 1) := by
  intro h
  obtain ⟨z, hz, hre⟩ := sums_do_not_decouple 1 le_rfl
  have := h z hz
  linarith

end KorbinEgorov2026

open Polynomial Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open KorbinEgorov2026 in
theorem solution :
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 0 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -1 ∧
    dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = -4 ∧
    hurwitzMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / dMinor (![1, 1, 1, 1] : Fin 4 → ℝ) 3 = 1 / 4 ∧
    (![1, 1, 1, 1] : Fin 4 → ℝ) 3 / (![1, 1, 1, 1] : Fin 4 → ℝ) 2 = 1 ∧
    ¬ IsHurwitzStable (![1, 1, 1, 1] : Fin 4 → ℝ) := by
  apply KorbinEgorov2026.remark_quartic_counterexample_arch <;> assumption
