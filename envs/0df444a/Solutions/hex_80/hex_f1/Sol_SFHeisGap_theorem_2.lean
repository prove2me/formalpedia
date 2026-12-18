-- Prove2me | solution 1 for SFHeisGap.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:08:47.196912+00:00
-- url     : https://prove2.me/submissions/7d6955e4-03a8-4758-9827-d6c8f14ed292

import Mathlib
import Definitions.hex_4f.hex_10.Def_SFHeisGap_Basic
import Theorems.hex_3c.hex_45.Thm_SFHeisGap_eq_16

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix
open scoped ComplexOrder

open SFHeisGap

namespace L1S

/-! ### Asano's two-variable contraction lemma -/

lemma key_one (a b : ℂ) (ρ : ℝ) (h : ∀ u : ℂ, ‖u‖ < ρ → a + b * u ≠ 0) : ρ * ‖b‖ ≤ ‖a‖ := by
  by_contra hcon
  push Not at hcon
  have hb : b ≠ 0 := by
    intro hb; rw [hb, norm_zero, mul_zero] at hcon; linarith [norm_nonneg a]
  have hbn : 0 < ‖b‖ := norm_pos_iff.mpr hb
  apply h (-a / b)
  · rw [norm_div, norm_neg, div_lt_iff₀ hbn]; linarith
  · field_simp; ring

lemma asano2 (A B C D : ℂ)
    (h : ∀ u t : ℂ, ‖u‖ < 1 → ‖t‖ < 1 → A + B * u + C * t + D * u * t ≠ 0) :
    ∀ y : ℂ, ‖y‖ < 1 → A + D * y ≠ 0 := by
  intro y hy
  set ρ := (‖y‖ + 1) / 2 with hρ
  have hρ1 : ρ < 1 := by rw [hρ]; linarith
  have hyρ : ‖y‖ < ρ := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := lt_of_le_of_lt (norm_nonneg y) hyρ
  have hA : A ≠ 0 := by
    have := h 0 0 (by simp) (by simp)
    simpa using this
  -- the one-variable consequences on the circle of radius `ρ`
  have k1 : ∀ t : ℂ, ‖t‖ < 1 → ‖B + D * t‖ ≤ ‖A + C * t‖ := by
    intro t ht
    have := key_one (A + C * t) (B + D * t) 1 (fun u hu => by
      have := h u t hu ht
      intro h0; apply this; linear_combination h0)
    linarith
  have k2 : ∀ u : ℂ, ‖u‖ < 1 → ‖C + D * u‖ ≤ ‖A + B * u‖ := by
    intro u hu
    have := key_one (A + B * u) (C + D * u) 1 (fun t ht => by
      have := h u t hu ht
      intro h0; apply this; linear_combination h0)
    linarith
  have hρc : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have hρc' : ‖(-(ρ : ℂ))‖ = ρ := by rw [norm_neg, hρc]
  have e1 := k1 (ρ : ℂ) (by rw [hρc]; exact hρ1)
  have e2 := k1 (-(ρ : ℂ)) (by rw [hρc']; exact hρ1)
  have e3 := k2 (ρ : ℂ) (by rw [hρc]; exact hρ1)
  have e4 := k2 (-(ρ : ℂ)) (by rw [hρc']; exact hρ1)
  have par : ∀ a b : ℂ, ‖a + b * ρ‖ ^ 2 + ‖a + b * (-(ρ : ℂ))‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ρ ^ 2 * ‖b‖ ^ 2 := by
    intro a b
    have := parallelogram_law_with_norm ℂ a (b * ρ)
    rw [show a + b * (-(ρ : ℂ)) = a - b * ρ by ring]
    rw [norm_mul, hρc] at this
    nlinarith [this]
  have sq1 : ‖B + D * ρ‖ ^ 2 ≤ ‖A + C * ρ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
  have sq2 : ‖B + D * (-(ρ : ℂ))‖ ^ 2 ≤ ‖A + C * (-(ρ : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e2 2
  have sq3 : ‖C + D * ρ‖ ^ 2 ≤ ‖A + B * ρ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e3 2
  have sq4 : ‖C + D * (-(ρ : ℂ))‖ ^ 2 ≤ ‖A + B * (-(ρ : ℂ))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e4 2
  have E1 : ‖B‖ ^ 2 + ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 + ρ ^ 2 * ‖C‖ ^ 2 := by
    have := par A C; have := par B D; nlinarith
  have E2 : ‖C‖ ^ 2 + ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 + ρ ^ 2 * ‖B‖ ^ 2 := by
    have := par A B; have := par C D; nlinarith
  have hAD : ρ ^ 2 * ‖D‖ ^ 2 ≤ ‖A‖ ^ 2 := by
    have : 0 ≤ (1 - ρ ^ 2) * (‖B‖ ^ 2 + ‖C‖ ^ 2) := by
      apply mul_nonneg _ (by positivity); nlinarith
    nlinarith
  have hAD' : ρ * ‖D‖ ≤ ‖A‖ := by
    have h1 : (ρ * ‖D‖) ^ 2 ≤ ‖A‖ ^ 2 := by rw [mul_pow]; exact hAD
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h1
  intro h0
  have hDy : ‖A‖ = ‖D‖ * ‖y‖ := by
    rw [show A = -(D * y) by linear_combination h0, norm_neg, norm_mul]
  have hD : D ≠ 0 := by
    intro hD; rw [hD, zero_mul, add_zero] at h0; exact hA h0
  have hDn : 0 < ‖D‖ := norm_pos_iff.mpr hD
  have : ‖D‖ * ‖y‖ < ρ * ‖D‖ := by nlinarith
  linarith


/-! ### Multi-variable contraction -/

/-- the monomial `z^x` -/
def mon {n : ℕ} (z : Fin n → ℂ) (x : Fin n → Fin 2) : ℂ := ∏ j, z j ^ (x j).val

lemma genPoly_eq {n : ℕ} (ψ : Tensor n) (z : Fin n → ℂ) : genPoly ψ z = ∑ x, ψ x * mon z x := rfl

lemma mon_cons {n : ℕ} (a : ℂ) (z : Fin n → ℂ) (b : Fin 2) (x : Fin n → Fin 2) :
    mon (Fin.cons a z : Fin (n + 1) → ℂ) (Fin.cons b x : Fin (n + 1) → Fin 2) = a ^ b.val * mon z x := by
  unfold mon
  rw [Fin.prod_univ_succ]
  simp

lemma sum_cons {X : Type*} [Fintype X] {S : ℕ} {M : Type*} [AddCommMonoid M]
    (F : (Fin (S + 1) → X) → M) :
    ∑ x, F x = ∑ a, ∑ x' : Fin S → X, F (Fin.cons a x') := by
  rw [← (Fin.consEquiv (fun _ : Fin (S + 1) => X)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem contract (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s) :
    ∀ (n : ℕ) (c : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ),
      (∀ u t : Fin n → ℂ, (∀ j, ‖u j‖ < r) → (∀ j, ‖t j‖ < s) →
        ∑ y, ∑ y', c y y' * mon u y * mon t y' ≠ 0) →
      ∑ y, c y y ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro c h
    have := h (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    simp only [mon, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    rw [Fintype.sum_unique] at this ⊢
    rwa [Fintype.sum_unique] at this
  | succ n ih =>
    intro c h
    set c' : (Fin n → Fin 2) → (Fin n → Fin 2) → ℂ := fun y y' =>
      c (Fin.cons 0 y) (Fin.cons 0 y') + c (Fin.cons 1 y) (Fin.cons 1 y') with hc'
    have hsum : ∑ y, c y y = ∑ y, c' y y := by
      rw [sum_cons, Fin.sum_univ_two, ← Finset.sum_add_distrib]
    rw [hsum]
    apply ih c'
    intro u t hu ht
    -- the four coefficients
    set A := ∑ y, ∑ y', c (Fin.cons 0 y) (Fin.cons 0 y') * mon u y * mon t y'
    set B := ∑ y, ∑ y', c (Fin.cons 1 y) (Fin.cons 0 y') * mon u y * mon t y'
    set C := ∑ y, ∑ y', c (Fin.cons 0 y) (Fin.cons 1 y') * mon u y * mon t y'
    set D := ∑ y, ∑ y', c (Fin.cons 1 y) (Fin.cons 1 y') * mon u y * mon t y'
    have hexp : ∀ a b : ℂ, ∑ y, ∑ y', c y y' * mon (Fin.cons a u) y * mon (Fin.cons b t) y' =
        A + B * a + C * b + D * a * b := by
      intro a b
      rw [sum_cons, Fin.sum_univ_two]
      simp only [sum_cons (fun y' => _), Fin.sum_univ_two, mon_cons]
      simp only [A, B, C, D, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      have e : ∀ (p : ℂ) (x y : ℂ), True := fun _ _ _ => trivial
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y' _
      ring
    have hasano := asano2 A (B * r) (C * s) (D * (r * s)) (fun u' t' hu' ht' => by
      have hu0 : ∀ j, ‖(Fin.cons ((r : ℂ) * u') u : Fin (n + 1) → ℂ) j‖ < r := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
          nlinarith [norm_nonneg u']
        · simp only [Fin.cons_succ]; exact hu i
      have ht0 : ∀ j, ‖(Fin.cons ((s : ℂ) * t') t : Fin (n + 1) → ℂ) j‖ < s := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [Fin.cons_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
          nlinarith [norm_nonneg t']
        · simp only [Fin.cons_succ]; exact ht i
      have := h _ _ hu0 ht0
      rw [hexp] at this
      intro h0; apply this
      push_cast
      linear_combination h0)
    have hy : ‖((1 / (r * s) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_one (by positivity)]
      exact hrs
    have := hasano _ hy
    have e2 : A + D * (r * s : ℂ) * ((1 / (r * s) : ℝ) : ℂ) = A + D := by
      push_cast
      field_simp
    rw [e2] at this
    have e3 : ∑ y, ∑ y', c' y y' * mon u y * mon t y' = A + D := by
      simp only [hc', A, D, add_mul, Finset.sum_add_distrib]
    rw [e3]
    exact this


/-! ### LY operators map `LY(s)` into `LY(r)` -/

lemma mon_append {n : ℕ} (z u : Fin n → ℂ) (x y : Fin n → Fin 2) :
    mon (Fin.append z u) (Fin.append x y) = mon z x * mon u y := by
  unfold mon
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma genPoly_flatten {n : ℕ} (K : QOp n) (z u : Fin n → ℂ) :
    genPoly (flatten K) (Fin.append z u) = ∑ x, ∑ y, K x y * mon z x * mon u y := by
  rw [genPoly_eq]
  rw [← (Fin.appendEquiv n n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have e1 : (Fin.appendEquiv n n) (x, y) = Fin.append x y := rfl
  rw [e1, mon_append]
  simp only [flatten, Fin.append_left, Fin.append_right]
  ring

lemma append_lt {n : ℕ} (z u : Fin n → ℂ) (r : ℝ) (hz : ∀ j, ‖z j‖ < r) (hu : ∀ j, ‖u j‖ < r) :
    ∀ j, ‖(Fin.append z u) j‖ < r := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]; exact hz i
  · rw [Fin.append_right]; exact hu i

theorem ly_apply {n : ℕ} (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : 1 < r * s) (K : QOp n)
    (hK : IsLY r (flatten K)) (w : Tensor n) (hw : IsLY s w) : IsLY r (K *ᵥ w) := by
  intro z hz
  have hc := contract r s hr hs hrs n (fun y y' => (∑ x, K x y * mon z x) * w y') (fun u t hu ht => by
    have h1 := hK (Fin.append z u) (append_lt z u r hz hu)
    have h2 := hw t ht
    rw [genPoly_flatten] at h1
    rw [genPoly_eq] at h2
    have e : ∑ y, ∑ y', (∑ x, K x y * mon z x) * w y' * mon u y * mon t y' =
        (∑ x, ∑ y, K x y * mon z x * mon u y) * (∑ y', w y' * mon t y') := by
      calc ∑ y, ∑ y', (∑ x, K x y * mon z x) * w y' * mon u y * mon t y'
          = ∑ y, ((∑ x, K x y * mon z x) * mon u y) * (∑ y', w y' * mon t y') := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y' _
            ring
        _ = (∑ y, (∑ x, K x y * mon z x) * mon u y) * (∑ y', w y' * mon t y') := by
            rw [Finset.sum_mul]
        _ = (∑ x, ∑ y, K x y * mon z x * mon u y) * (∑ y', w y' * mon t y') := by
            congr 1
            simp only [Finset.sum_mul]
            exact Finset.sum_comm
    rw [e]
    exact mul_ne_zero h1 h2)
  have e2 : genPoly (K *ᵥ w) z = ∑ y, (∑ x, K x y * mon z x) * w y := by
    rw [genPoly_eq]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [e2]
  exact hc

end L1S


namespace L1S

theorem squeeze_all {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi)
    (s : ℝ) (hs1 : 1 / r < s) (hs2 : s ≤ r) (v : Fin n → ℂ) (hvj : ∀ j, ‖v j‖ < r) :
    ∃ z : Fin n → ℂ, (∀ j, ‖z j‖ < s) ∧
      genPoly ϕ z / genPoly ψ z = ((lphi / lstar : ℝ) : ℂ) * (genPoly ϕ v / genPoly ψ v) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs1
  have hrs : 1 < r * s := by
    have := hs1
    rw [div_lt_iff₀ hr0] at this
    linarith
  have hψv : genPoly ψ v ≠ 0 := hψLY v hvj
  have hgen_lin : ∀ (a b : Tensor n) (k : ℂ) (z : Fin n → ℂ),
      genPoly (a - k • b) z = genPoly a z - k * genPoly b z := by
    intro a b k z
    simp only [genPoly_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_assoc]
  have hgen_smul : ∀ (a : Tensor n) (k : ℂ) (z : Fin n → ℂ), genPoly (k • a) z = k * genPoly a z := by
    intro a k z
    simp only [genPoly_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  have hαc : (α : ℂ) ≠ 0 := by exact_mod_cast hα0.ne'
  by_cases hϕv : genPoly ϕ v = 0
  · -- `ϕ` itself vanishes somewhere in the smaller polydisk
    have hzero : genPoly (K *ᵥ ϕ) v = 0 := by rw [hϕ, hgen_smul, hϕv, mul_zero]
    have hnotLY : ¬ IsLY s ϕ := fun hLY => ly_apply r s hr0 hs0 hrs K hKLY ϕ hLY v hvj hzero
    unfold IsLY IsLYn at hnotLY
    push Not at hnotLY
    obtain ⟨z, hz, hϕz⟩ := hnotLY
    exact ⟨z, hz, by rw [hϕz, hϕv]; simp⟩
  · set g := genPoly ϕ v / genPoly ψ v with hgdef
    have hg : g ≠ 0 := div_ne_zero hϕv hψv
    set c : ℂ := 1 / ((α : ℂ) * g) with hc
    set w : Tensor n := ψ - c • ϕ with hw
    have hKw : K *ᵥ w = (lstar : ℂ) • (ψ - (1 / g) • ϕ) := by
      rw [hw, Matrix.mulVec_sub, Matrix.mulVec_smul, hψ, hϕ, smul_sub, smul_smul, smul_smul]
      congr 2
      rw [hc, hα]
      have hl : (lstar : ℂ) ≠ 0 := by exact_mod_cast hlstar.ne'
      push_cast
      field_simp
    have hzero : genPoly (K *ᵥ w) v = 0 := by
      rw [hKw, hgen_smul, hgen_lin, hgdef]
      field_simp
      ring
    have hnotLY : ¬ IsLY s w := fun hwLY => ly_apply r s hr0 hs0 hrs K hKLY w hwLY v hvj hzero
    unfold IsLY IsLYn at hnotLY
    push Not at hnotLY
    obtain ⟨z, hz, hwz⟩ := hnotLY
    refine ⟨z, hz, ?_⟩
    have hzr : ∀ j, ‖z j‖ < r := fun j => lt_of_lt_of_le (hz j) hs2
    have hψz : genPoly ψ z ≠ 0 := hψLY z hzr
    rw [hw, hgen_lin] at hwz
    have h1 : genPoly ϕ z = (α : ℂ) * g * genPoly ψ z := by
      rw [hc] at hwz
      have hag : (α : ℂ) * g ≠ 0 := mul_ne_zero hαc hg
      field_simp at hwz
      linear_combination -hwz
    rw [h1]
    field_simp

lemma genPoly_cont {n : ℕ} (ψ : Tensor n) : Continuous (genPoly ψ) := by
  unfold genPoly
  apply continuous_finset_sum
  intro x _
  exact continuous_const.mul (continuous_finset_prod _ fun j _ => (continuous_apply j).pow _)

end L1S


namespace L1S

lemma genPoly_cons {n : ℕ} (χ : Tensor (n + 1)) (a : ℂ) (z : Fin n → ℂ) :
    genPoly χ (Fin.cons a z) = genPoly (fun x => χ (Fin.cons 0 x)) z +
      a * genPoly (fun x => χ (Fin.cons 1 x)) z := by
  rw [genPoly_eq, sum_cons, Fin.sum_univ_two]
  simp only [mon_cons, genPoly_eq, Finset.mul_sum, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem poly_zero (t : ℝ) (ht : 0 < t) :
    ∀ (n : ℕ) (χ : Tensor n), (∀ z : Fin n → ℂ, (∀ j, ‖z j‖ ≤ t) → genPoly χ z = 0) → χ = 0 := by
  intro n
  induction n with
  | zero =>
    intro χ h
    funext x
    have := h (fun i => i.elim0) (fun i => i.elim0)
    rw [genPoly_eq, Fintype.sum_eq_single x (fun y hy => absurd (Subsingleton.elim y x) hy)] at this
    simp only [mon, Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    exact this
  | succ n ih =>
    intro χ h
    have h0 : (fun x => χ (Fin.cons 0 x)) = 0 := by
      apply ih
      intro z hz
      have := h (Fin.cons 0 z) (fun j => Fin.cases (by simp; exact ht.le) (fun i => by simpa using hz i) j)
      rw [genPoly_cons, zero_mul, add_zero] at this
      exact this
    have h1 : (fun x => χ (Fin.cons 1 x)) = 0 := by
      apply ih
      intro z hz
      have hz0 : ∀ j, ‖(Fin.cons (0 : ℂ) z : Fin (n + 1) → ℂ) j‖ ≤ t :=
        fun j => Fin.cases (by simp; exact ht.le) (fun i => by simpa using hz i) j
      have hzt : ∀ j, ‖(Fin.cons (t : ℂ) z : Fin (n + 1) → ℂ) j‖ ≤ t :=
        fun j => Fin.cases (by simp [abs_of_pos ht]) (fun i => by simpa using hz i) j
      have a0 := h _ hz0
      have a1 := h _ hzt
      rw [genPoly_cons] at a0 a1
      rw [zero_mul, add_zero] at a0
      rw [a0, zero_add] at a1
      have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      exact (mul_eq_zero.mp a1).resolve_left htc
    funext x
    rw [← Fin.cons_self_tail x]
    have hx0 := x 0
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h' | h'
    · rw [h']; exact congrFun h0 (Fin.tail x)
    · rw [h']; exact congrFun h1 (Fin.tail x)

lemma genPoly_diff {n : ℕ} (ψ : Tensor n) : Differentiable ℂ (genPoly ψ) := by
  unfold genPoly
  fun_prop

end L1S


namespace L1S

lemma mon_zero {n : ℕ} (x : Fin n → Fin 2) : mon (0 : Fin n → ℂ) x = if x = 0 then 1 else 0 := by
  unfold mon
  split_ifs with h
  · subst h; simp
  · have : ∃ j, x j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    obtain ⟨j, hj⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    have : (x j).val = 1 := by
      have := (x j).2
      have h0 : (x j).val ≠ 0 := fun h' => hj (Fin.ext h')
      omega
    simp [this]

lemma genPoly_flatten_zero {n : ℕ} (K : QOp n) : genPoly (flatten K) 0 = K 0 0 := by
  have h0 : (0 : Fin (n + n) → ℂ) = Fin.append (0 : Fin n → ℂ) 0 := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · rw [Fin.append_left]; rfl
    · rw [Fin.append_right]; rfl
  rw [h0, genPoly_flatten]
  simp only [mon_zero]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    simp [hx]
  · simp

lemma append_split {n : ℕ} (p : Fin (n + n) → ℂ) :
    p = Fin.append (fun i => p (Fin.castAdd n i)) (fun i => p (Fin.natAdd n i)) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
  · rw [Fin.append_right]

theorem ly_mul {n : ℕ} (r : ℝ) (hr : 1 < r) (A B : QOp n) (hA : IsLY r (flatten A))
    (hB : IsLY r (flatten B)) : IsLY r (flatten (A * B)) := by
  have hr0 : 0 < r := by linarith
  intro p hp
  rw [append_split p]
  set z : Fin n → ℂ := fun i => p (Fin.castAdd n i)
  set u : Fin n → ℂ := fun i => p (Fin.natAdd n i)
  have hz : ∀ j, ‖z j‖ < r := fun j => hp _
  have hu : ∀ j, ‖u j‖ < r := fun j => hp _
  have hc := contract r r hr0 hr0 (by nlinarith) n
    (fun y y' => (∑ x, A x y * mon z x) * (∑ w, B y' w * mon u w)) (fun t₁ t₂ h₁ h₂ => by
      have e1 := hA (Fin.append z t₁) (append_lt z t₁ r hz h₁)
      have e2 := hB (Fin.append t₂ u) (append_lt t₂ u r h₂ hu)
      rw [genPoly_flatten] at e1 e2
      have e : ∑ y, ∑ y', (∑ x, A x y * mon z x) * (∑ w, B y' w * mon u w) * mon t₁ y * mon t₂ y' =
          (∑ x, ∑ y, A x y * mon z x * mon t₁ y) * (∑ y', ∑ w, B y' w * mon t₂ y' * mon u w) := by
        have l1 : (∑ x, ∑ y, A x y * mon z x * mon t₁ y) = ∑ y, (∑ x, A x y * mon z x) * mon t₁ y := by
          rw [Finset.sum_comm]; simp only [Finset.sum_mul]
        have l2 : (∑ y', ∑ w, B y' w * mon t₂ y' * mon u w) = ∑ y', (∑ w, B y' w * mon u w) * mon t₂ y' := by
          apply Finset.sum_congr rfl; intro y' _; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro w _; ring
        rw [l1, l2, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro y _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y' _
        ring
      rw [e]; exact mul_ne_zero e1 e2)
  rw [genPoly_flatten]
  have e3 : ∑ x, ∑ w, (A * B) x w * mon z x * mon u w =
      ∑ y, (∑ x, A x y * mon z x) * (∑ w, B y w * mon u w) := by
    calc ∑ x, ∑ w, (A * B) x w * mon z x * mon u w
        = ∑ x, ∑ y, ∑ w, A x y * B y w * mon z x * mon u w := by
          apply Finset.sum_congr rfl; intro x _
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ y, ∑ x, ∑ w, A x y * B y w * mon z x * mon u w := Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro w _
          ring
  rw [e3]
  exact hc


/-! ### Spectral facts -/

section spec

variable {n : ℕ} (K : QOp n) (hK : K.PosSemidef)

noncomputable def U : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ := (hK.1.eigenvectorUnitary : Matrix _ _ ℂ)
noncomputable def lam : (Fin n → Fin 2) → ℝ := hK.1.eigenvalues

lemma UU : star (U K hK) * U K hK = 1 := Unitary.coe_star_mul_self _
lemma UU' : U K hK * star (U K hK) = 1 := Unitary.coe_mul_star_self _

lemma K_eq : K = U K hK * Matrix.diagonal (fun i => (lam K hK i : ℂ)) * star (U K hK) := by
  have := hK.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at this
  exact this

lemma Kpow_eq (m : ℕ) : K ^ m = U K hK * Matrix.diagonal (fun i => (lam K hK i : ℂ) ^ m) * star (U K hK) := by
  induction m with
  | zero =>
    simp only [pow_zero, Matrix.diagonal_one]
    rw [Matrix.mul_one, UU']
  | succ m ih =>
    rw [pow_succ, ih]
    conv_lhs => arg 2; rw [K_eq K hK]
    have h1 : U K hK * Matrix.diagonal (fun i => (lam K hK i : ℂ) ^ m) * star (U K hK) *
        (U K hK * Matrix.diagonal (fun i => (lam K hK i : ℂ)) * star (U K hK)) =
        U K hK * (Matrix.diagonal (fun i => (lam K hK i : ℂ) ^ m) * (star (U K hK) * U K hK) *
          Matrix.diagonal (fun i => (lam K hK i : ℂ))) * star (U K hK) := by
      simp only [Matrix.mul_assoc]
    rw [h1, UU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    congr 3
    try (funext i; ring)

lemma lam_nonneg (i : Fin n → Fin 2) : 0 ≤ lam K hK i := hK.eigenvalues_nonneg i

end spec


/-! ### Hurwitz-type closure of `LY(r)` under limits -/

lemma genPoly_sub {n : ℕ} (a b : Tensor n) (z : Fin n → ℂ) :
    genPoly (a - b) z = genPoly a z - genPoly b z := by
  simp only [genPoly_eq, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma mon_bound {n : ℕ} (r : ℝ) (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ < r) (x : Fin n → Fin 2) :
    ‖mon z x‖ ≤ (max 1 r) ^ n := by
  unfold mon
  rw [norm_prod]
  calc ∏ j, ‖z j ^ (x j).val‖ ≤ ∏ _j : Fin n, max 1 r := by
        apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
        intro j _
        rw [norm_pow]
        have hx : (x j).val = 0 ∨ (x j).val = 1 := by have := (x j).2; omega
        rcases hx with h | h
        · rw [h, pow_zero]; exact le_max_left _ _
        · rw [h, pow_one]; exact le_trans (hz j).le (le_max_right _ _)
    _ = (max 1 r) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma genPoly_bound {n : ℕ} (r : ℝ) (u : Tensor n) (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ < r) :
    ‖genPoly u z‖ ≤ (∑ x, ‖u x‖) * (max 1 r) ^ n := by
  rw [genPoly_eq, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (mon_bound r z hz x) (norm_nonneg _)

theorem hurwitz_ly {n : ℕ} (r : ℝ) (hr : 0 < r) (v : ℕ → Tensor n) (ψ : Tensor n)
    (hv : Filter.Tendsto v Filter.atTop (nhds ψ)) (hLY : ∀ m, 1 ≤ m → IsLY r (v m)) (hψ : ψ ≠ 0) :
    IsLY r ψ := by
  intro z₀ hz₀
  intro hF
  set F := genPoly ψ with hFdef
  -- a point where `F` does not vanish
  obtain ⟨w, hw, hFw⟩ : ∃ w : Fin n → ℂ, (∀ j, ‖w j‖ ≤ r / 2) ∧ F w ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hψ (poly_zero (r / 2) (by positivity) n ψ hcon)
  -- the complex line through `z₀` and `w`
  set L : ℂ → (Fin n → ℂ) := fun l => z₀ + l • (w - z₀) with hL
  set φ : ℂ → ℂ := fun l => F (L l) with hφ
  have hLdiff : Differentiable ℂ L := by
    simp only [hL]; fun_prop
  have hφdiff : Differentiable ℂ φ := (genPoly_diff ψ).comp hLdiff
  have hφ0 : φ 0 = 0 := by simp [hφ, hL, hF]
  have hφ1 : φ 1 ≠ 0 := by simpa [hφ, hL] using hFw
  -- isolated zero
  have hana : AnalyticOnNhd ℂ φ Set.univ := fun l _ => hφdiff.analyticAt l
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ > 0, ∀ l : ℂ, 0 < ‖l‖ → ‖l‖ < ε₁ → φ l ≠ 0 := by
    rcases (hana 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      have := hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ 0) h (Set.mem_univ (1 : ℂ))
      exact hφ1 this
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
      obtain ⟨ε, hε, hε'⟩ := h
      refine ⟨ε, hε, fun l hl0 hlε => hε' ?_ ?_⟩
      · rw [dist_zero_right]; exact hlε
      · rw [Set.mem_compl_singleton_iff]; intro h0; rw [h0, norm_zero] at hl0; exact lt_irrefl 0 hl0
  -- the polydisk constraint
  have hz₀n : ‖z₀‖ < r := (pi_norm_lt_iff hr).mpr hz₀
  set δ₂ := (r - ‖z₀‖) / (2 * (‖w - z₀‖ + 1)) with hδ₂
  have hδ₂pos : 0 < δ₂ := by rw [hδ₂]; apply div_pos (by linarith); positivity
  set δ := min (ε₁ / 2) δ₂ with hδ
  have hδpos : 0 < δ := lt_min (by positivity) hδ₂pos
  have hLin : ∀ l : ℂ, ‖l‖ ≤ δ → ∀ j, ‖L l j‖ < r := by
    intro l hl j
    have h1 : ‖L l j‖ ≤ ‖z₀‖ + ‖l‖ * ‖w - z₀‖ := by
      simp only [hL, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine le_trans (norm_add_le _ _) (add_le_add (norm_le_pi_norm z₀ j) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (w - z₀) j) (norm_nonneg _)
    have h2 : ‖l‖ * ‖w - z₀‖ ≤ δ₂ * ‖w - z₀‖ :=
      mul_le_mul_of_nonneg_right (le_trans hl (min_le_right _ _)) (norm_nonneg _)
    have h3 : δ₂ * ‖w - z₀‖ < r - ‖z₀‖ := by
      rw [hδ₂, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (w - z₀)]
    linarith
  -- the minimum of `|φ|` on the circle
  have hsph : IsCompact (Metric.sphere (0 : ℂ) δ) := isCompact_sphere 0 δ
  have hsphne : (Metric.sphere (0 : ℂ) δ).Nonempty := ⟨(δ : ℂ), by simp [abs_of_pos hδpos]⟩
  obtain ⟨l₀, hl₀, hmin⟩ := hsph.exists_isMinOn hsphne (hφdiff.continuous.norm.continuousOn)
  set μ := ‖φ l₀‖ with hμ
  have hμpos : 0 < μ := by
    rw [hμ, norm_pos_iff]
    apply hε₁'
    · rw [mem_sphere_zero_iff_norm.mp hl₀]; exact hδpos
    · rw [mem_sphere_zero_iff_norm.mp hl₀]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- coefficient convergence
  set B := (max 1 r) ^ n with hB
  have hBpos : 0 < B := by positivity
  have hconv : Filter.Tendsto (fun m => ∑ x, ‖v m x - ψ x‖) Filter.atTop (nhds 0) := by
    have : ∀ x, Filter.Tendsto (fun m => ‖v m x - ψ x‖) Filter.atTop (nhds 0) := by
      intro x
      have h1 : Filter.Tendsto (fun m => v m x) Filter.atTop (nhds (ψ x)) :=
        (continuous_apply x).continuousAt.tendsto.comp hv
      have h2 := (h1.sub_const (ψ x)).norm
      simpa using h2
    have := tendsto_finset_sum Finset.univ (fun x _ => this x)
    simpa using this
  obtain ⟨M, hM⟩ := (hconv.eventually (gt_mem_nhds (show (0 : ℝ) < μ / (2 * B) by positivity))).exists_forall_of_atTop
  set m := max M 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hSm : ∑ x, ‖v m x - ψ x‖ < μ / (2 * B) := hM m (le_max_left _ _)
  have hest : ∀ l : ℂ, ‖l‖ ≤ δ → ‖genPoly (v m) (L l) - φ l‖ < μ / 2 := by
    intro l hl
    have := genPoly_bound r (v m - ψ) (L l) (hLin l hl)
    rw [genPoly_sub] at this
    have h2 : (∑ x, ‖(v m - ψ) x‖) * B < μ / (2 * B) * B :=
      mul_lt_mul_of_pos_right (by simpa using hSm) hBpos
    rw [div_mul_eq_mul_div, mul_div_assoc, div_mul_cancel_right₀ hBpos.ne'] at h2
    simp only [hφ]
    linarith
  -- the function `h = f_m ∘ L` has no zero on the closed disk
  set h : ℂ → ℂ := fun l => genPoly (v m) (L l) with hh
  have hhne : ∀ l : ℂ, ‖l‖ ≤ δ → h l ≠ 0 := fun l hl => hLY m hm1 (L l) (hLin l hl)
  have hhdiff : Differentiable ℂ h := (genPoly_diff (v m)).comp hLdiff
  have hdc : DiffContOnCl ℂ (fun l => (h l)⁻¹) (Metric.ball (0 : ℂ) δ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hδpos.ne']
    intro l hl
    have hl' : ‖l‖ ≤ δ := by simpa using hl
    exact ((hhdiff l).inv (hhne l hl')).differentiableWithinAt
  have hbd : ∀ l ∈ frontier (Metric.ball (0 : ℂ) δ), ‖(h l)⁻¹‖ ≤ 2 / μ := by
    intro l hl
    rw [frontier_ball 0 hδpos.ne'] at hl
    have hln : ‖l‖ = δ := mem_sphere_zero_iff_norm.mp hl
    have h1 : μ ≤ ‖φ l‖ := hmin hl
    have h2 := hest l hln.le
    have h3 : μ / 2 ≤ ‖h l‖ := by
      have := norm_sub_norm_le (φ l) (φ l - h l)
      have e : φ l - (φ l - h l) = h l := by ring
      rw [e] at this
      have h4 : ‖φ l - h l‖ < μ / 2 := by rw [norm_sub_rev]; exact h2
      linarith
    rw [norm_inv, inv_le_comm₀ (lt_of_lt_of_le (by positivity) h3) (by positivity)]
    rw [inv_div]; exact h3
  have h0 := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hbd
    (subset_closure (Metric.mem_ball_self hδpos))
  have h00 := hest 0 (by simp [hδpos.le])
  rw [hφ0, sub_zero] at h00
  have hpos0 : 0 < ‖h 0‖ := norm_pos_iff.mpr (hhne 0 (by simp [hδpos.le]))
  rw [norm_inv, inv_le_comm₀ hpos0 (by positivity), inv_div] at h0
  simp only [hh] at h0
  linarith

end L1S

open L1S in
theorem eq911 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) :
    (0 : ℂ) < K 0 0 ∧
    ∃ lstar : ℝ,
      IsGreatest {lam : ℝ | ∃ v : Tensor n, K *ᵥ v = (lam : ℂ) • v ∧ star v ⬝ᵥ ket0 n ≠ 0} lstar ∧
      0 < lstar ∧
      (∀ m : ℕ, 1 ≤ m → IsLY r (flatten (K ^ m)) ∧ IsLY r ((K ^ m) *ᵥ ket0 n)) ∧
      ∃ ψ : Tensor n,
        (K *ᵥ ψ = (lstar : ℂ) • ψ ∧
          ∀ v : Tensor n, K *ᵥ v = (lstar : ℂ) • v → star v ⬝ᵥ (ket0 n - ψ) = 0) ∧
        Filter.Tendsto (fun m : ℕ => ((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n))
          Filter.atTop (nhds ψ) ∧
        ψ ≠ 0 ∧ IsLY r ψ := by
  classical
  have hr0 : 0 < r := by linarith
  -- the corner entry
  have hK00ne : K 0 0 ≠ 0 := by
    have h1 := hKLY 0 (fun j => by simp [hr0])
    rwa [genPoly_flatten_zero] at h1
  have hK00nn : 0 ≤ K 0 0 := hK.diag_nonneg
  have hpos00 : (0 : ℂ) < K 0 0 := lt_of_le_of_ne hK00nn (Ne.symm hK00ne)
  -- powers are LY
  have hpow : ∀ m : ℕ, 1 ≤ m → IsLY r (flatten (K ^ m)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simpa using hKLY
    | succ m hm ih => rw [pow_succ]; exact ly_mul r hr _ _ ih hKLY
  have hket : IsLY r (ket0 n) := by
    intro z _
    rw [genPoly_eq]
    rw [Finset.sum_eq_single 0]
    · simp [ket0, mon]
    · intro x _ hx; simp [ket0, hx]
    · simp
  have hpowket : ∀ m : ℕ, 1 ≤ m → IsLY r ((K ^ m) *ᵥ ket0 n) := fun m hm =>
    ly_apply r r hr0 hr0 (by nlinarith) _ (hpow m hm) _ hket
  -- spectral data
  set Um := U K hK with hUm
  set lm := lam K hK with hlm
  have hUU : star Um * Um = 1 := UU K hK
  have hUU' : Um * star Um = 1 := UU' K hK
  set c : Tensor n := star Um *ᵥ ket0 n with hc
  have hket_eq : ket0 n = Um *ᵥ c := by
    rw [hc, Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
  have hKact : ∀ (m : ℕ) (y : Tensor n), (K ^ m) *ᵥ (Um *ᵥ y) = Um *ᵥ (fun i => (lm i : ℂ) ^ m * y i) := by
    intro m y
    rw [Kpow_eq K hK m, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
  have hKact1 : ∀ y : Tensor n, K *ᵥ (Um *ᵥ y) = Um *ᵥ (fun i => (lm i : ℂ) * y i) := by
    intro y
    have := hKact 1 y
    simpa using this
  have heig : ∀ (μ : ℝ) (v : Tensor n), K *ᵥ v = (μ : ℂ) • v →
      ∀ i, (lm i : ℂ) * (star Um *ᵥ v) i = μ * (star Um *ᵥ v) i := by
    intro μ v hv i
    have hv' : v = Um *ᵥ (star Um *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    have h1 := hKact1 (star Um *ᵥ v)
    rw [← hv', hv] at h1
    have h2 := congrArg (fun w => star Um *ᵥ w) h1
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] at h2
    have := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hdot : ∀ v w : Tensor n, star (Um *ᵥ v) ⬝ᵥ (Um *ᵥ w) = star v ⬝ᵥ w := by
    intro v w
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose,
      hUU, Matrix.one_mulVec]
  have hc_ne : ∃ i, c i ≠ 0 := by
    by_contra h
    push Not at h
    have : c = 0 := funext h
    have h0 := congrFun hket_eq 0
    rw [this, Matrix.mulVec_zero] at h0
    simp [ket0] at h0
  set I := Finset.univ.filter (fun i => c i ≠ 0) with hI
  have hIne : I.Nonempty := by
    obtain ⟨i, hi⟩ := hc_ne
    exact ⟨i, by simp [hI, hi]⟩
  set lstar := I.sup' hIne lm with hlstar
  have hle : ∀ i, c i ≠ 0 → lm i ≤ lstar := fun i hi =>
    Finset.le_sup' lm (by simp [hI, hi])
  obtain ⟨i₀, hi₀I, hi₀⟩ := Finset.exists_mem_eq_sup' hIne lm
  have hci₀ : c i₀ ≠ 0 := by simpa [hI] using hi₀I
  rw [← hlstar] at hi₀
  have hlam0 : ∀ i, 0 ≤ lm i := lam_nonneg K hK
  -- positivity of `λ*`
  have hlstar_pos : 0 < lstar := by
    by_contra hneg
    push Not at hneg
    apply hK00ne
    have hK00 : K 0 0 = star (ket0 n) ⬝ᵥ (K *ᵥ ket0 n) := by
      simp [ket0, dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [hK00, hket_eq, hKact1, hdot]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hci : c i = 0
    · simp [hci]
    · have : lm i = 0 := le_antisymm (le_trans (hle i hci) hneg) (hlam0 i)
      simp [this]
  refine ⟨hpos00, lstar, ⟨?_, ?_⟩, hlstar_pos, fun m hm => ⟨hpow m hm, hpowket m hm⟩, ?_⟩
  · -- `λ*` is attained
    refine ⟨Um *ᵥ (Pi.single i₀ (1 : ℂ) : Tensor n), ?_, ?_⟩
    · rw [hKact1]
      have : (fun i => (lm i : ℂ) * (Pi.single i₀ (1 : ℂ) : Tensor n) i) =
          (lstar : ℂ) • (Pi.single i₀ (1 : ℂ) : Tensor n) := by
        funext i
        by_cases h : i = i₀
        · subst h; simp [hi₀]
        · simp [h]
      rw [this, Matrix.mulVec_smul]
    · rw [hket_eq, hdot]
      simp [dotProduct, Pi.single_apply, hci₀]
  · -- `λ*` is an upper bound
    rintro μ ⟨v, hv, hv0⟩
    have hv' : v = Um *ᵥ (star Um *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    rw [hv', hket_eq, hdot] at hv0
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv0
    have hvi : (star Um *ᵥ v) i ≠ 0 := by
      intro h0; apply hi; simp [h0]
    have hci : c i ≠ 0 := by
      intro h0; apply hi; simp [h0]
    have := heig μ v hv i
    have hμ : (lm i : ℂ) = μ := mul_right_cancel₀ hvi this
    have : lm i = μ := by exact_mod_cast hμ
    rw [← this]
    exact hle i hci
  · -- the limit eigenvector
    set pv : Tensor n := fun i => if lm i = lstar then c i else 0 with hpv
    have hconv : Filter.Tendsto (fun m : ℕ => ((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n)) Filter.atTop (nhds (Um *ᵥ pv)) := by
      have hform : ∀ m : ℕ, ((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n) =
          Um *ᵥ (fun i => ((lstar : ℂ) ^ m)⁻¹ * ((lm i : ℂ) ^ m * c i)) := by
        intro m
        rw [hket_eq, hKact, ← Matrix.mulVec_smul]
        rfl
      simp only [hform]
      have hcoord : Filter.Tendsto (fun m : ℕ => fun i => ((lstar : ℂ) ^ m)⁻¹ * ((lm i : ℂ) ^ m * c i))
          Filter.atTop (nhds pv) := by
        rw [tendsto_pi_nhds]
        intro i
        by_cases hci : c i = 0
        · simp only [hci, mul_zero]
          have : pv i = 0 := by simp [hpv, hci]
          rw [this]; exact tendsto_const_nhds
        · by_cases hli : lm i = lstar
          · have : pv i = c i := by simp [hpv, hli]
            rw [this]
            have hl : (lstar : ℂ) ≠ 0 := by exact_mod_cast hlstar_pos.ne'
            have : ∀ m : ℕ, ((lstar : ℂ) ^ m)⁻¹ * ((lm i : ℂ) ^ m * c i) = c i := by
              intro m; rw [hli]; field_simp
            simp only [this]; exact tendsto_const_nhds
          · have : pv i = 0 := by simp [hpv, hli]
            rw [this]
            have hlt : lm i < lstar := lt_of_le_of_ne (hle i hci) hli
            have hq0 : 0 ≤ lm i / lstar := div_nonneg (hlam0 i) hlstar_pos.le
            have hq1 : lm i / lstar < 1 := by rw [div_lt_one hlstar_pos]; exact hlt
            have hgeoC : Filter.Tendsto (fun m : ℕ => ((lm i : ℂ) / lstar) ^ m) Filter.atTop (nhds 0) := by
              apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
              rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (hlam0 i), abs_of_pos hlstar_pos]
              exact hq1
            have := hgeoC.mul_const (c i)
            rw [zero_mul] at this
            refine this.congr (fun m => ?_)
            have hl : (lstar : ℂ) ≠ 0 := by exact_mod_cast hlstar_pos.ne'
            rw [div_pow]
            field_simp
      have hcont : Continuous fun y : Tensor n => Um *ᵥ y :=
        (Matrix.mulVecLin Um).continuous_of_finiteDimensional
      exact (hcont.tendsto pv).comp hcoord
    have hne : Um *ᵥ pv ≠ 0 := by
      intro h0
      have : pv = 0 := by
        have := congrArg (fun w => star Um *ᵥ w) h0
        simpa [Matrix.mulVec_mulVec, hUU] using this
      have h1 := congrFun this i₀
      simp [hpv, hi₀, hci₀] at h1
    have hLYψ : IsLY r (Um *ᵥ pv) := by
      apply hurwitz_ly r hr0 (fun m : ℕ => ((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n)) _ hconv _ hne
      intro m hm z hz
      have hl : ((lstar : ℂ) ^ m)⁻¹ ≠ 0 := by
        apply inv_ne_zero; apply pow_ne_zero; exact_mod_cast hlstar_pos.ne'
      have e : genPoly (((lstar : ℂ) ^ m)⁻¹ • ((K ^ m) *ᵥ ket0 n)) z =
          ((lstar : ℂ) ^ m)⁻¹ * genPoly ((K ^ m) *ᵥ ket0 n) z := by
        simp only [genPoly_eq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
      rw [e]
      exact mul_ne_zero hl (hpowket m hm z hz)
    refine ⟨Um *ᵥ pv, ⟨?_, ?_⟩, hconv, hne, hLYψ⟩
    · rw [hKact1, ← Matrix.mulVec_smul]
      congr 1
      funext i
      simp only [hpv, Pi.smul_apply, smul_eq_mul]
      split_ifs with h
      · rw [h]
      · ring
    · intro v hv
      have hv' : v = Um *ᵥ (star Um *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
      rw [hv', hket_eq, ← Matrix.mulVec_sub, hdot]
      apply Finset.sum_eq_zero
      intro i _
      simp only [hpv, Pi.sub_apply, Pi.star_apply]
      split_ifs with h
      · simp
      · have h1 := heig lstar v hv i
        have h2 : (lm i : ℂ) ≠ lstar := by exact_mod_cast h
        have : (star Um *ᵥ v) i = 0 := by
          by_contra hne
          exact h2 (mul_right_cancel₀ hne h1)
        simp [this]

open L1S Pointwise in
theorem eq15 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ])
    (s t : ℝ) (hs : 1 / r < s) (hst : s < t) (htr : t < r) :
    lphi / lstar * Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 t)
      ≤ Metric.diam ((fun z => genPoly ϕ z / genPoly ψ z) '' Metric.closedBall 0 s) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := lt_trans (by positivity) hs
  have ht0 : 0 < t := by linarith
  set g : (Fin n → ℂ) → ℂ := fun z => genPoly ϕ z / genPoly ψ z with hgdef
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  -- the scaled image lies in the smaller image
  have hsub : α • (g '' Metric.closedBall 0 t) ⊆ g '' Metric.closedBall 0 s := by
    rintro w ⟨y, ⟨v, hv, rfl⟩, rfl⟩
    have hvn : ‖v‖ ≤ t := by simpa using hv
    have hvj : ∀ j, ‖v j‖ < r := fun j => lt_of_le_of_lt (norm_le_pi_norm v j) (lt_of_le_of_lt hvn htr)
    obtain ⟨z, hz, hgz⟩ := squeeze_all r hr K hKLY ψ ϕ lstar lphi hψ hlstar hψLY hϕ hlphi s hs
      (by linarith) v hvj
    refine ⟨z, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg hs0.le).mpr fun j => (hz j).le
    · simp only [hgdef]
      rw [hgz, Complex.real_smul]
  -- the smaller image is bounded
  have hbdd : Bornology.IsBounded (g '' Metric.closedBall 0 s) := by
    apply IsCompact.isBounded
    apply (isCompact_closedBall (0 : Fin n → ℂ) s).image_of_continuousOn
    apply ContinuousOn.div (genPoly_cont ϕ).continuousOn (genPoly_cont ψ).continuousOn
    intro z hz
    have hzn : ‖z‖ ≤ s := by simpa using hz
    exact hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) (by linarith)
  have h1 := Metric.diam_mono hsub hbdd
  rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos hα0] at h1
  exact h1

open L1S Pointwise in
theorem eq12 {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) (ψ ϕ : Tensor n) (lstar lphi : ℝ)
    (hψ : K *ᵥ ψ = (lstar : ℂ) • ψ) (hlstar : 0 < lstar) (hψLY : IsLY r ψ)
    (hϕ : K *ᵥ ϕ = (lphi : ℂ) • ϕ) (hlphi : 0 < lphi) (hind : LinearIndependent ℂ ![ψ, ϕ]) :
    lphi / lstar ≤ 1 / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  set α : ℝ := lphi / lstar with hα
  have hα0 : 0 < α := div_pos hlphi hlstar
  by_contra hcon
  push Not at hcon
  set g : (Fin n → ℂ) → ℂ := fun z => genPoly ϕ z / genPoly ψ z with hgdef
  -- choose `s = a/r`, `t = r/a` with `s/t = a²/r² < α`
  set m₀ := min (r ^ 2) (α * r ^ 2) with hm₀
  have hm1 : 1 < m₀ := by
    rw [hm₀, lt_min_iff]
    constructor
    · nlinarith
    · rw [div_lt_iff₀ (by positivity)] at hcon; linarith
  set a := Real.sqrt ((1 + m₀) / 2) with ha
  have ha2 : a ^ 2 = (1 + m₀) / 2 := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : 1 < a := by nlinarith
  have ham : a ^ 2 < m₀ := by rw [ha2]; linarith
  have har : a ^ 2 < r ^ 2 := lt_of_lt_of_le ham (min_le_left _ _)
  have haα : a ^ 2 < α * r ^ 2 := lt_of_lt_of_le ham (min_le_right _ _)
  have hara : a < r := by nlinarith
  set s := a / r with hs
  set t := r / a with ht
  have hs1 : 1 / r < s := by rw [hs]; exact div_lt_div_of_pos_right ha1 hr0
  have hst : s < t := by
    rw [hs, ht, div_lt_div_iff₀ hr0 ha0]; nlinarith
  have htr : t < r := by
    rw [ht, div_lt_iff₀ ha0]; nlinarith
  have hs0 : 0 < s := by positivity
  have ht0 : 0 < t := by positivity
  have hst_lt : s / t < α := by
    rw [hs, ht, div_div_div_eq, div_lt_iff₀ (by positivity)]
    nlinarith
  -- the two diameter bounds
  have h15 := eq15 r hr K hK hKLY ψ ϕ lstar lphi hψ hlstar hψLY hϕ hlphi hind s t hs1 hst htr
  have hdiff : DifferentiableOn ℂ g (Metric.ball 0 r) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hne : genPoly ψ z ≠ 0 := hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) hz
    have h1 : DifferentiableWithinAt ℂ (fun z => genPoly ϕ z * (genPoly ψ z)⁻¹) (Metric.ball 0 r) z :=
      ((genPoly_diff ϕ) z).differentiableWithinAt.mul
        (((genPoly_diff ψ) z).differentiableWithinAt.inv hne)
    simpa [hgdef, div_eq_mul_inv] using h1
  have h16 := SFHeisGap.eq_16 r g hdiff s t hs0 hst htr
  -- the diameter at radius `t` is positive
  have hbdd : Bornology.IsBounded (g '' Metric.closedBall 0 t) := by
    apply IsCompact.isBounded
    apply (isCompact_closedBall (0 : Fin n → ℂ) t).image_of_continuousOn
    apply ContinuousOn.div (genPoly_cont ϕ).continuousOn (genPoly_cont ψ).continuousOn
    intro z hz
    have hzn : ‖z‖ ≤ t := by simpa using hz
    exact hψLY z fun j => lt_of_le_of_lt (norm_le_pi_norm z j) (by linarith)
  have hpos : 0 < Metric.diam (g '' Metric.closedBall 0 t) := by
    rcases (Metric.diam_nonneg (s := g '' Metric.closedBall 0 t)).lt_or_eq with h | h
    · exact h
    · exfalso
      -- `g` is constant on the closed polydisk
      set c := g 0 with hc
      have hconst : ∀ z, (∀ j, ‖z j‖ ≤ t) → g z = c := by
        intro z hz
        have hz' : z ∈ Metric.closedBall (0 : Fin n → ℂ) t := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact (pi_norm_le_iff_of_nonneg ht0.le).mpr hz
        have h0' : (0 : Fin n → ℂ) ∈ Metric.closedBall (0 : Fin n → ℂ) t := by
          simp [ht0.le]
        have := Metric.dist_le_diam_of_mem hbdd (Set.mem_image_of_mem g hz')
          (Set.mem_image_of_mem g h0')
        rw [← h] at this
        exact dist_le_zero.mp this
      have hzero : ϕ - c • ψ = 0 := by
        apply poly_zero t ht0 n
        intro z hz
        have hψz : genPoly ψ z ≠ 0 := hψLY z fun j => lt_of_le_of_lt (hz j) (by linarith)
        have := hconst z hz
        simp only [hgdef] at this
        simp only [genPoly_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
          Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        rw [← genPoly_eq, ← genPoly_eq]
        field_simp at this
        linear_combination this
      have := (LinearIndependent.pair_iff.mp hind) (-c) 1 (by
        rw [one_smul, neg_smul, neg_add_eq_sub]; exact hzero)
      exact one_ne_zero this.2
  have : α * Metric.diam (g '' Metric.closedBall 0 t) ≤ s / t * Metric.diam (g '' Metric.closedBall 0 t) :=
    le_trans h15 h16
  have := le_of_mul_le_mul_right this hpos
  linarith

open L1S in
theorem solution {n : ℕ} (r : ℝ) (hr : 1 < r) (K : QOp n) (hK : K.PosSemidef)
    (hKLY : IsLY r (flatten K)) :
    0 < eigLam K 1 ∧ Module.finrank ℂ (eigSpace K (eigLam K 1)) = 1 ∧
      (1 ≤ n → eigLam K 2 / eigLam K 1 ≤ 1 / r ^ 2) := by
  classical
  have hr0 : 0 < r := by linarith
  have hr2 : 1 / r ^ 2 < 1 := by rw [div_lt_one (by positivity)]; nlinarith
  obtain ⟨-, lstar, hgr, hlpos, -, ψ, ⟨hψ, -⟩, -, hψne, hψLY⟩ := eq911 r hr K hK hKLY
  -- spectral data
  set Um := U K hK with hUm
  set lm := lam K hK with hlm
  have hUU : star Um * Um = 1 := UU K hK
  have hUU' : Um * star Um = 1 := UU' K hK
  have hKact1 : ∀ y : Tensor n, K *ᵥ (Um *ᵥ y) = Um *ᵥ (fun i => (lm i : ℂ) * y i) := by
    intro y
    rw [K_eq K hK, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    congr 1
    funext i
    rw [Matrix.mulVec_diagonal]
  have hcol : ∀ i, K *ᵥ (Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n)) = (lm i : ℂ) • (Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n)) := by
    intro i
    rw [hKact1, ← Matrix.mulVec_smul]
    congr 1
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hcol_ne : ∀ i, Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n) ≠ 0 := by
    intro i h0
    have := congrArg (fun w => star Um *ᵥ w) h0
    simp only [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    have h1 := congrFun this i
    simp at h1
  have heig : ∀ (μ : ℝ) (v : Tensor n), K *ᵥ v = (μ : ℂ) • v →
      ∀ i, (lm i : ℂ) * (star Um *ᵥ v) i = μ * (star Um *ᵥ v) i := by
    intro μ v hv i
    have hv' : v = Um *ᵥ (star Um *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
    have h1 := hKact1 (star Um *ᵥ v)
    rw [← hv', hv] at h1
    have h2 := congrArg (fun w => star Um *ᵥ w) h1
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec] at h2
    have := congrFun h2 i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  -- independence of eigenvectors with distinct eigenvalues
  have hindep : ∀ (μ ν : ℝ) (v w : Tensor n), K *ᵥ v = (μ : ℂ) • v → K *ᵥ w = (ν : ℂ) • w →
      v ≠ 0 → w ≠ 0 → μ ≠ ν → LinearIndependent ℂ ![v, w] := by
    intro μ ν v w hv hw hv0 hw0 hμν
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun x => K *ᵥ x) hst
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hv, hw, Matrix.mulVec_zero, smul_smul] at h1
    have h2 : (t * ((ν : ℂ) - μ)) • w = 0 := by
      have e2 := congrArg (fun x => (μ : ℂ) • x) hst
      simp only [smul_add, smul_smul, smul_zero] at e2
      have e : (t * ((ν : ℂ) - μ)) • w = ((s * (μ : ℂ)) • v + (t * (ν : ℂ)) • w) -
          (((μ : ℂ) * s) • v + ((μ : ℂ) * t) • w) := by
        rw [mul_comm (μ : ℂ) s, mul_comm (μ : ℂ) t, mul_sub, sub_smul]; abel
      rw [e, h1, e2, sub_zero]
    have hne : (ν : ℂ) - μ ≠ 0 := by
      intro h; apply hμν; have : (ν : ℂ) = μ := by linear_combination h
      exact_mod_cast this.symm
    have ht : t = 0 := by
      rcases smul_eq_zero.mp h2 with h | h
      · exact (mul_eq_zero.mp h).resolve_right hne
      · exact absurd h hw0
    subst ht
    simp only [zero_smul, add_zero] at hst
    rcases smul_eq_zero.mp hst with h | h
    · exact ⟨h, rfl⟩
    · exact absurd h hv0
  -- the multiset of eigenvalues and the sorted list
  set M : Multiset ℝ := Multiset.map lm Finset.univ.val with hM
  have hasc : eigAsc K = M.sort (· ≤ ·) := by
    unfold eigAsc
    rw [hK.1.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    have hfun : (Complex.re ∘ (RCLike.ofReal ∘ hK.1.eigenvalues)) = lm := by
      funext i; simp [hlm, lam]
    rw [hfun]
  set l := M.sort (· ≤ ·) with hl
  have hlM : (l.reverse : Multiset ℝ) = M := by rw [Multiset.coe_reverse, hl, Multiset.sort_eq]
  have hsorted : l.reverse.Pairwise (· ≥ ·) := by
    rw [List.pairwise_reverse]
    exact Multiset.pairwise_sort _ _
  have hlen : l.reverse.length = 2 ^ n := by
    rw [List.length_reverse, hl, Multiset.length_sort, hM, Multiset.card_map, Finset.card_val,
      Finset.card_univ]
    simp
  have hne_l : l.reverse ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen; exact absurd hlen.symm (pow_pos two_pos n).ne'
  obtain ⟨a, rest, hlr⟩ := List.exists_cons_of_ne_nil hne_l
  have hlam1 : eigLam K 1 = a := by
    show (eigAsc K).reverse.getD 0 0 = a
    rw [hasc, hlr]
    rfl
  have hMa : M = a ::ₘ (rest : Multiset ℝ) := by rw [← hlM, hlr]; rfl
  have hamax : ∀ i, lm i ≤ a := by
    intro i
    have hi : lm i ∈ M := Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    rw [hMa, Multiset.mem_cons] at hi
    rcases hi with h | h
    · exact le_of_eq h
    · rw [hlr, List.pairwise_cons] at hsorted
      exact hsorted.1 _ h
  obtain ⟨i₁, -, hi₁⟩ : ∃ i₁ ∈ (Finset.univ : Finset (Fin n → Fin 2)).val, lm i₁ = a := by
    have : a ∈ M := by rw [hMa]; exact Multiset.mem_cons_self _ _
    exact Multiset.mem_map.mp this
  -- `λ* = λ₁`
  have hls_le : lstar ≤ a := by
    obtain ⟨v, hv, hv0⟩ := hgr.1
    have hvne : star Um *ᵥ v ≠ 0 := by
      intro h0
      apply hv0
      have hv' : v = Um *ᵥ (star Um *ᵥ v) := by rw [Matrix.mulVec_mulVec, hUU', Matrix.one_mulVec]
      rw [hv', h0, Matrix.mulVec_zero]; simp
    obtain ⟨i, hi⟩ : ∃ i, (star Um *ᵥ v) i ≠ 0 := by
      by_contra h; push Not at h; exact hvne (funext h)
    have := heig lstar v hv i
    have : (lm i : ℂ) = lstar := mul_right_cancel₀ hi this
    have : lm i = lstar := by exact_mod_cast this
    rw [← this]; exact hamax i
  have ha_le : a ≤ lstar := by
    by_contra hlt
    push Not at hlt
    have hind := hindep lstar a ψ _ hψ (by rw [← hi₁]; exact hcol i₁) hψne (hcol_ne i₁) (ne_of_lt hlt)
    have := eq12 r hr K hK hKLY ψ (Um *ᵥ (Pi.single i₁ (1 : ℂ) : Tensor n)) lstar a hψ hlpos hψLY
      (by rw [← hi₁]; exact hcol i₁) (by linarith) hind
    have h1 : a / lstar < 1 := lt_of_le_of_lt this hr2
    rw [div_lt_one hlpos] at h1
    linarith
  have hals : a = lstar := le_antisymm ha_le hls_le
  -- the top eigenspace is spanned by `ψ`
  have hspan : eigSpace K (eigLam K 1) = Submodule.span ℂ {ψ} := by
    apply le_antisymm
    · intro v hv
      rw [eigSpace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hlam1, hals] at hv
      by_contra hnot
      have hind : LinearIndependent ℂ ![ψ, v] := by
        rw [LinearIndependent.pair_iff]
        intro s t hst
        by_cases ht : t = 0
        · subst ht
          simp only [zero_smul, add_zero] at hst
          exact ⟨(smul_eq_zero.mp hst).resolve_right hψne, rfl⟩
        · exfalso
          apply hnot
          have : v = (-(s / t)) • ψ := by
            have e : t • v = -(s • ψ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hst
            have := congrArg (fun x => t⁻¹ • x) e
            simp only [smul_smul, inv_mul_cancel₀ ht, one_smul, smul_neg] at this
            rw [this, neg_smul, div_eq_inv_mul]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ψ)
      have hv0 : v ≠ 0 := by
        intro h0; apply hnot; rw [h0]; exact Submodule.zero_mem _
      have := eq12 r hr K hK hKLY ψ v lstar lstar hψ hlpos hψLY hv hlpos hind
      rw [div_self hlpos.ne'] at this
      linarith
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      show ψ ∈ eigSpace K (eigLam K 1)
      rw [eigSpace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hlam1, hals]
      exact hψ
  refine ⟨by rw [hlam1, hals]; exact hlpos, ?_, ?_⟩
  · rw [hspan, finrank_span_singleton hψne]
  · intro hn
    have hne_r : rest ≠ [] := by
      intro h
      rw [hlr, h] at hlen
      simp only [List.length_cons, List.length_nil, zero_add] at hlen
      have : 2 ≤ 2 ^ n := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      omega
    obtain ⟨b, t, hrest⟩ := List.exists_cons_of_ne_nil hne_r
    have hlam2 : eigLam K 2 = b := by
      show (eigAsc K).reverse.getD 1 0 = b
      rw [hasc, hlr, hrest]
      rfl
    -- `b` is the eigenvalue of an index different from `i₁`
    have hMerase : M.erase a = (rest : Multiset ℝ) := by rw [hMa, Multiset.erase_cons_head]
    have hM' : M = lm i₁ ::ₘ Multiset.map lm (Finset.univ.val.erase i₁) := by
      rw [hM, ← Multiset.map_cons, Multiset.cons_erase (Finset.mem_univ_val i₁)]
    have hb : b ∈ Multiset.map lm (Finset.univ.val.erase i₁) := by
      have : b ∈ M.erase a := by rw [hMerase, hrest]; simp
      rw [hM', ← hi₁, Multiset.erase_cons_head] at this
      exact this
    obtain ⟨j, hj, hjb⟩ := Multiset.mem_map.mp hb
    have hji : j ≠ i₁ := ((Multiset.Nodup.mem_erase_iff Finset.univ.nodup).mp hj).1
    rw [hlam2, hlam1, hals]
    rcases (lam_nonneg K hK j).lt_or_eq with hjpos | hj0
    · -- `λ_j < λ*`, otherwise the top eigenspace would be two-dimensional
      have hjne : lm j ≠ lstar := by
        intro hjeq
        have hmem : ∀ i, lm i = lstar → Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n) ∈ Submodule.span ℂ {ψ} := by
          intro i hi
          rw [← hspan, eigSpace, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, hlam1, hals, ← hi]
          exact hcol i
        obtain ⟨c1, hc1⟩ := Submodule.mem_span_singleton.mp (hmem j hjeq)
        obtain ⟨c2, hc2⟩ := Submodule.mem_span_singleton.mp (hmem i₁ (by rw [hi₁, hals]))
        -- the two columns are orthogonal unit vectors
        have horth : star (Um *ᵥ (Pi.single j (1 : ℂ) : Tensor n)) ⬝ᵥ
            (Um *ᵥ (Pi.single i₁ (1 : ℂ) : Tensor n)) = 0 := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.star_eq_conjTranspose, hUU, Matrix.one_mulVec, dotProduct_single, Pi.star_apply,
            Pi.single_eq_of_ne (Ne.symm hji)]
          simp
        have hnorm : ∀ i, star (Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n)) ⬝ᵥ
            (Um *ᵥ (Pi.single i (1 : ℂ) : Tensor n)) = 1 := by
          intro i
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.star_eq_conjTranspose, hUU, Matrix.one_mulVec, dotProduct_single, Pi.star_apply,
            Pi.single_eq_same]
          simp
        have key : ∀ x y : ℂ, star (x • ψ) ⬝ᵥ (y • ψ) = star x * y * (star ψ ⬝ᵥ ψ) := by
          intro x y
          rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        have hj1 := hnorm j
        have hi1 := hnorm i₁
        rw [← hc1, ← hc2, key] at horth
        rw [← hc1, key] at hj1
        rw [← hc2, key] at hi1
        have hP : star ψ ⬝ᵥ ψ ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hj1; exact zero_ne_one hj1
        have hc1ne : star c1 ≠ 0 := by
          intro h0; rw [h0, zero_mul, zero_mul] at hj1; exact zero_ne_one hj1
        have hc2ne : c2 ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_mul] at hi1; exact zero_ne_one hi1
        exact mul_ne_zero (mul_ne_zero hc1ne hc2ne) hP horth
      have hind := hindep lstar (lm j) ψ _ hψ (hcol j) hψne (hcol_ne j) (Ne.symm hjne)
      have hjpos' : 0 < b := by rw [← hjb]; exact hjpos
      have := eq12 r hr K hK hKLY ψ (Um *ᵥ (Pi.single j (1 : ℂ) : Tensor n)) lstar b hψ hlpos hψLY
        (by rw [← hjb]; exact hcol j) hjpos' hind
      exact this
    · have hz : lm j = 0 := hj0.symm
      rw [← hjb, hz, zero_div]; positivity
