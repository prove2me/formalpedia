-- Prove2me | solution 1 for SampQueryLB.LSISampling.theorem_10
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Huanjian Zhou
-- created : 2026-11-30T14:11:39.898036+00:00
-- url     : https://prove2.me/submissions/abd7bac4-014e-4091-888f-e0b610dc7321
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_06.hex_46.Def_SampQueryLB_WarmSLC_Model
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap
import Theorems.hex_ce.hex_ae.Thm_GaussianLSI_gaussian_logSobolev_W12_pi
import Theorems.hex_d9.hex_2a.Thm_SampQueryLB_LSISampling_lemma_8_5
import Theorems.hex_01.hex_e2.Thm_SampQueryLB_LSISampling_lemma_8_6
import Theorems.hex_71.hex_37.Thm_SampQueryLB_LSISampling_lemma_8_12
import Theorems.hex_59.hex_97.Thm_SampQueryLB_LSISampling_lemma_8_13

/-!
# Theorem 10 — log-Sobolev inequality for the hidden-cap family

Reduction to

* `lemma_8_12` — the local inequality: `π_u(· | B_R)` satisfies `LSI(c / (R_t + R²/d))`;
* `lemma_8_13` — the global Poincaré inequality `PI(c / R_t)` for `π_u`;
* `lemma_8_6` — `1 ≤ Z_u ≤ 3.1` and `γ₀ ≤ 3.1 π_u`;
* `lemma_8_5` — `c₋ e^{-t²/2}/t ≤ p_d(t) ≤ c₊ e^{-t²/2}/t`, used for `0 < R_t` and `R_t ≥ 1/c₊`;
* `GaussianLSI.gaussian_logSobolev_W12_pi` — the Gaussian log-Sobolev inequality.

With `R² = 16 (R_t + 1) d` and a radial angle `θ` (`0` on `B_{R/2}`, `π/2` outside `B_R`), a
function `g` is split as `g² = (g cos θ)² + (g sin θ)²`. The first piece is handled by the local
inequality and the second by the Gaussian one, since `π_u = Z_u⁻¹ γ₀` outside `B_{R/2}`. This
gives a defective log-Sobolev inequality for bounded smooth functions with bounded gradient. The
defect is removed with the Poincaré inequality and the bound
`Ent((g + a)²) ≤ Ent(g²) + 5 ∫ g²`, a weak form of Rothaus' lemma.
-/

open MeasureTheory ProbabilityTheory OAI.LogConcaveSampling SampQueryLB.WarmSLC
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace SampQueryLB.LSISampling.GlobalLSI

open SampQueryLB.LSISampling

variable {d : ℕ}

/-! ### The function `Ψ_s(y) = y log y − y log s − y + s` -/

/-- `Ψ_s(y) = y log (y / s) − y + s`, the integrand of the variational formula for the entropy. -/
noncomputable def Psi (s y : ℝ) : ℝ := y * Real.log y - y * Real.log s - y + s

theorem Psi_zero (s : ℝ) : Psi s 0 = s := by simp [Psi]

theorem Psi_self (s : ℝ) : Psi s s = 0 := by unfold Psi; ring

theorem Psi_nonneg {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : 0 ≤ Psi s y := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Psi_zero]; exact hs.le
  · have h := Real.log_le_sub_one_of_pos (div_pos hs hy)
    rw [Real.log_div hs.ne' hy.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hy.le
    have e : y * (s / y - 1) = s - y := by field_simp
    rw [e] at h2
    unfold Psi
    linarith

theorem Psi_le_sq {s y : ℝ} (hs : 0 < s) (hy : 0 ≤ y) : Psi s y ≤ (y - s) ^ 2 / s := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Psi_zero]
    have e : ((0 : ℝ) - s) ^ 2 / s = s := by field_simp; ring
    rw [e]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hs)
    rw [Real.log_div hy.ne' hs.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h hy.le
    have e : (y - s) ^ 2 / s = y * (y / s - 1) - y + s := by field_simp; ring
    rw [e]
    unfold Psi
    linarith

theorem Psi_le_self {s y : ℝ} (hy : 0 ≤ y) (hys : y ≤ s) : Psi s y ≤ s := by
  rcases hy.eq_or_lt with rfl | hy
  · rw [Psi_zero]
  · have h := Real.log_le_log hy hys
    have h2 := mul_le_mul_of_nonneg_left h hy.le
    unfold Psi
    linarith

theorem Psi_mono {s y Y : ℝ} (hs : 0 < s) (h1 : s ≤ y) (h2 : y ≤ Y) : Psi s y ≤ Psi s Y := by
  have hy : 0 < y := hs.trans_le h1
  have hY : 0 ≤ Y := hy.le.trans h2
  have e : Psi s Y - Psi s y = Psi y Y + (Real.log y - Real.log s) * (Y - y) := by
    unfold Psi; ring
  have h3 := Psi_nonneg hy hY
  have h4 : 0 ≤ (Real.log y - Real.log s) * (Y - y) :=
    mul_nonneg (sub_nonneg.mpr (Real.log_le_log hs h1)) (sub_nonneg.mpr h2)
  linarith

theorem logsum_aux {s y S Y : ℝ} (hs : 0 < s) (hy : 0 < y) (hS : 0 < S) (hY : 0 < Y) :
    y - s * Y / S ≤ y * (Real.log y - Real.log s) - y * (Real.log Y - Real.log S) := by
  have hpos : 0 < y * S / (s * Y) := by positivity
  have h := Real.one_sub_inv_le_log_of_pos hpos
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hy.ne' hS.ne',
    Real.log_mul hs.ne' hY.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hy.le
  have e : y * (1 - (y * S / (s * Y))⁻¹) = y - s * Y / S := by field_simp
  rw [e] at h2
  linarith

/-- The log-sum inequality: `Ψ` is subadditive in the pair `(s, y)`. -/
theorem Psi_add_le {s₁ s₂ y₁ y₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) : Psi (s₁ + s₂) (y₁ + y₂) ≤ Psi s₁ y₁ + Psi s₂ y₂ := by
  have hS : 0 < s₁ + s₂ := add_pos hs₁ hs₂
  rcases hy₁.eq_or_lt with rfl | hy₁
  · rw [zero_add, Psi_zero]
    have h := Real.log_le_log hs₂ (by linarith : s₂ ≤ s₁ + s₂)
    have h2 := mul_le_mul_of_nonneg_left h hy₂
    unfold Psi
    linarith
  rcases hy₂.eq_or_lt with rfl | hy₂
  · rw [add_zero, Psi_zero]
    have h := Real.log_le_log hs₁ (by linarith : s₁ ≤ s₁ + s₂)
    have h2 := mul_le_mul_of_nonneg_left h hy₁.le
    unfold Psi
    linarith
  have hY : 0 < y₁ + y₂ := add_pos hy₁ hy₂
  have k1 := logsum_aux hs₁ hy₁ hS hY
  have k2 := logsum_aux hs₂ hy₂ hS hY
  have e : s₁ * (y₁ + y₂) / (s₁ + s₂) + s₂ * (y₁ + y₂) / (s₁ + s₂) = y₁ + y₂ := by
    field_simp
  unfold Psi
  linarith

/-- The pointwise inequality behind the weak form of Rothaus' lemma. -/
theorem Psi_shift_le {s : ℝ} (hs : 0 < s) (a x : ℝ) :
    Psi (s + a ^ 2) ((x + a) ^ 2) ≤ Psi s (x ^ 2) + 4 * x ^ 2 + s := by
  have hP := Psi_nonneg hs (sq_nonneg x)
  rcases eq_or_ne a 0 with rfl | ha
  · have e : Psi (s + (0 : ℝ) ^ 2) ((x + 0) ^ 2) = Psi s (x ^ 2) := by norm_num
    rw [e]
    nlinarith [sq_nonneg x]
  have ha2 : 0 < a ^ 2 := by positivity
  have hsa : 0 < s + a ^ 2 := by positivity
  by_cases hG : 0 ≤ a ^ 2 + 2 * a * x
  · have h1 := Psi_add_le hs ha2 (sq_nonneg x) hG
    have h2 := Psi_le_sq ha2 hG
    have e1 : x ^ 2 + (a ^ 2 + 2 * a * x) = (x + a) ^ 2 := by ring
    have e2 : (a ^ 2 + 2 * a * x - a ^ 2) ^ 2 / a ^ 2 = 4 * x ^ 2 := by field_simp; ring
    rw [e1] at h1
    rw [e2] at h2
    linarith
  · have hB : a ^ 2 + 2 * a * x < 0 := not_le.mp hG
    have h4 : a ^ 2 < 4 * x ^ 2 := by nlinarith [sq_nonneg (2 * x + a)]
    have hlt : (x + a) ^ 2 ≤ x ^ 2 := by nlinarith
    by_cases hc : (x + a) ^ 2 ≤ s + a ^ 2
    · have h5 := Psi_le_self (sq_nonneg (x + a)) hc
      linarith
    · have hc' : s + a ^ 2 ≤ (x + a) ^ 2 := (not_le.mp hc).le
      have h1 := Psi_mono hsa hc' hlt
      have h2 := Psi_add_le hs ha2 (sq_nonneg x) le_rfl
      rw [add_zero, Psi_zero] at h2
      linarith

theorem exists_Psi_le {I : ℝ} (hI : 0 ≤ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ Psi s I ≤ ε ∧ s ≤ I + ε := by
  rcases hI.eq_or_lt with h | h
  · exact ⟨ε, hε, by rw [← h, Psi_zero], by linarith⟩
  · exact ⟨I, h, by rw [Psi_self]; exact hε.le, by linarith⟩

/-! ### Bounded continuous functions -/

/-- Bounded continuous functions; every integrand below is of this kind. -/
structure BC (F : Point d → ℝ) : Prop where
  cont : Continuous F
  bdd : ∃ C : ℝ, ∀ x, |F x| ≤ C

theorem BC.integrable {F : Point d → ℝ} (hF : BC F) (μ : Measure (Point d)) [IsFiniteMeasure μ] :
    Integrable F μ := by
  obtain ⟨C, hC⟩ := hF.bdd
  exact Integrable.mono' (integrable_const C) hF.cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x)

theorem BC.comp {F : Point d → ℝ} (hF : BC F) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    BC (fun x => φ (F x)) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨hφ.comp hF.cont, K, fun x => ?_⟩
  have h := hK (F x) (abs_le.mp (hC x))
  rwa [Real.norm_eq_abs] at h

theorem BC.const (c : ℝ) : BC (fun _ : Point d => c) := ⟨continuous_const, |c|, fun _ => le_rfl⟩

theorem BC.add {F G : Point d → ℝ} (hF : BC F) (hG : BC G) : BC (fun x => F x + G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  exact ⟨hF.cont.add hG.cont, C + C', fun x => (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

theorem BC.mul {F G : Point d → ℝ} (hF : BC F) (hG : BC G) : BC (fun x => F x * G x) := by
  obtain ⟨C, hC⟩ := hF.bdd
  obtain ⟨C', hC'⟩ := hG.bdd
  refine ⟨hF.cont.mul hG.cont, C * C', fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

theorem BC.sq {F : Point d → ℝ} (hF : BC F) : BC (fun x => F x ^ 2) := hF.comp (continuous_pow 2)

theorem BC.mul_log {F : Point d → ℝ} (hF : BC F) : BC (fun x => F x * Real.log (F x)) :=
  hF.comp Real.continuous_mul_log

theorem continuous_Psi (s : ℝ) : Continuous (Psi s) := by
  unfold Psi
  exact ((Real.continuous_mul_log.sub (continuous_id.mul continuous_const)).sub
    continuous_id).add continuous_const

theorem BC.psi {F : Point d → ℝ} (hF : BC F) (s : ℝ) : BC (fun x => Psi s (F x)) :=
  hF.comp (continuous_Psi s)

/-! ### Entropy calculus -/

theorem integral_Psi {μ : Measure (Point d)} [IsProbabilityMeasure μ] {F : Point d → ℝ}
    (hF : BC F) (s : ℝ) :
    ∫ x, Psi s (F x) ∂μ = ent μ F + Psi s (∫ x, F x ∂μ) := by
  have h1 := hF.mul_log.integrable μ
  have h2 := hF.integrable μ
  have h3 : Integrable (fun x => F x * Real.log s) μ := h2.mul_const _
  have e : ∫ x, Psi s (F x) ∂μ =
      (∫ x, F x * Real.log (F x) ∂μ) - (∫ x, F x ∂μ) * Real.log s - (∫ x, F x ∂μ) + s := by
    have h13 : Integrable (fun x => F x * Real.log (F x) - F x * Real.log s) μ := h1.sub h3
    have h132 : Integrable (fun x => F x * Real.log (F x) - F x * Real.log s - F x) μ :=
      h13.sub h2
    unfold Psi
    rw [integral_add h132 (integrable_const s), integral_sub h13 h2,
      integral_sub h1 h3, integral_mul_const, integral_const]
    simp
  rw [e]
  unfold ent Psi
  ring

theorem ent_le_integral_Psi {μ : Measure (Point d)} [IsProbabilityMeasure μ] {F : Point d → ℝ}
    (hF : BC F) (h0 : ∀ x, 0 ≤ F x) {s : ℝ} (hs : 0 < s) :
    ent μ F ≤ ∫ x, Psi s (F x) ∂μ := by
  rw [integral_Psi hF]
  linarith [Psi_nonneg hs (integral_nonneg h0 : 0 ≤ ∫ x, F x ∂μ)]

/-- Subadditivity of the entropy on nonnegative functions. -/
theorem ent_add_le {μ : Measure (Point d)} [IsProbabilityMeasure μ] {F₁ F₂ : Point d → ℝ}
    (h₁ : BC F₁) (h₂ : BC F₂) (n₁ : ∀ x, 0 ≤ F₁ x) (n₂ : ∀ x, 0 ≤ F₂ x) :
    ent μ (fun x => F₁ x + F₂ x) ≤ ent μ F₁ + ent μ F₂ := by
  have key : ∀ s₁ s₂ : ℝ, 0 < s₁ → 0 < s₂ →
      ent μ (fun x => F₁ x + F₂ x) ≤
        ent μ F₁ + ent μ F₂ + Psi s₁ (∫ x, F₁ x ∂μ) + Psi s₂ (∫ x, F₂ x ∂μ) := by
    intro s₁ s₂ hs₁ hs₂
    have h12 := h₁.add h₂
    have a1 := ent_le_integral_Psi (μ := μ) h12 (fun x => add_nonneg (n₁ x) (n₂ x))
      (add_pos hs₁ hs₂)
    have a2 : ∫ x, Psi (s₁ + s₂) (F₁ x + F₂ x) ∂μ ≤
        ∫ x, (Psi s₁ (F₁ x) + Psi s₂ (F₂ x)) ∂μ :=
      integral_mono ((h12.psi _).integrable μ)
        (((h₁.psi _).integrable μ).add ((h₂.psi _).integrable μ))
        (fun x => Psi_add_le hs₁ hs₂ (n₁ x) (n₂ x))
    rw [integral_add ((h₁.psi _).integrable μ) ((h₂.psi _).integrable μ), integral_Psi h₁,
      integral_Psi h₂] at a2
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s₁, hs₁, hp₁, -⟩ :=
    exists_Psi_le (integral_nonneg n₁ : 0 ≤ ∫ x, F₁ x ∂μ) (half_pos hε)
  obtain ⟨s₂, hs₂, hp₂, -⟩ :=
    exists_Psi_le (integral_nonneg n₂ : 0 ≤ ∫ x, F₂ x ∂μ) (half_pos hε)
  linarith [key s₁ s₂ hs₁ hs₂]

/-- A weak form of Rothaus' lemma: `Ent((g + a)²) ≤ Ent(g²) + 5 ∫ g²`. -/
theorem ent_shift_le {μ : Measure (Point d)} [IsProbabilityMeasure μ] {g : Point d → ℝ}
    (hg : BC g) (a : ℝ) :
    ent μ (fun x => (g x + a) ^ 2) ≤ ent μ (fun x => g x ^ 2) + 5 * ∫ x, g x ^ 2 ∂μ := by
  have hg2 : BC (fun x => g x ^ 2) := hg.sq
  have hga : BC (fun x => (g x + a) ^ 2) := (hg.add (BC.const a)).sq
  have key : ∀ s : ℝ, 0 < s → ent μ (fun x => (g x + a) ^ 2) ≤
      ent μ (fun x => g x ^ 2) + Psi s (∫ x, g x ^ 2 ∂μ) + 4 * ∫ x, g x ^ 2 ∂μ + s := by
    intro s hs
    have a1 := ent_le_integral_Psi (μ := μ) hga (fun x => sq_nonneg _)
      (by positivity : 0 < s + a ^ 2)
    have i1 := (hg2.psi s).integrable μ
    have i2 : Integrable (fun x => 4 * g x ^ 2) μ := (hg2.integrable μ).const_mul 4
    have i12 : Integrable (fun x => Psi s (g x ^ 2) + 4 * g x ^ 2) μ := i1.add i2
    have a2 : ∫ x, Psi (s + a ^ 2) ((g x + a) ^ 2) ∂μ ≤
        ∫ x, (Psi s (g x ^ 2) + 4 * g x ^ 2 + s) ∂μ :=
      integral_mono ((hga.psi _).integrable μ) (i12.add (integrable_const s))
        (fun x => Psi_shift_le hs a (g x))
    rw [integral_add i12 (integrable_const s), integral_add i1 i2, integral_const_mul,
      integral_const, integral_Psi hg2] at a2
    simp only [probReal_univ, smul_eq_mul, one_mul] at a2
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs, h1, h2⟩ :=
    exists_Psi_le (integral_nonneg (fun x => sq_nonneg (g x)) : 0 ≤ ∫ x, g x ^ 2 ∂μ) (half_pos hε)
  linarith [key s hs]

/-- Integrals of a function vanishing outside `A` against two measures that are proportional
on `A`. -/
theorem integral_of_restrict {μ ν : Measure (Point d)} {A : Set (Point d)} {m : ℝ} (hm : 0 ≤ m)
    (hμν : μ.restrict A = ENNReal.ofReal m • ν.restrict A) {h : Point d → ℝ}
    (hh : ∀ x, x ∉ A → h x = 0) : ∫ x, h x ∂μ = m * ∫ x, h x ∂ν := by
  calc ∫ x, h x ∂μ = ∫ x in A, h x ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hh).symm
    _ = m * ∫ x in A, h x ∂ν := by
        rw [hμν, integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul]
    _ = m * ∫ x, h x ∂ν := by rw [setIntegral_eq_integral_of_forall_compl_eq_zero hh]

/-- The entropy of a function vanishing outside `A` under two measures that are proportional
on `A`. -/
theorem ent_of_restrict {μ ν : Measure (Point d)} {A : Set (Point d)} {m : ℝ} (hm : 0 < m)
    (hμν : μ.restrict A = ENNReal.ofReal m • ν.restrict A) {h : Point d → ℝ}
    (hh : ∀ x, x ∉ A → h x = 0) :
    ent μ h = m * ent ν h - (∫ x, h x ∂μ) * Real.log m := by
  have h1 := integral_of_restrict hm.le hμν hh
  have h2 := integral_of_restrict hm.le hμν (h := fun x => h x * Real.log (h x))
    (fun x hx => by rw [hh x hx, zero_mul])
  unfold ent
  rw [h2, h1]
  rcases eq_or_ne (∫ x, h x ∂ν) 0 with h0 | h0
  · rw [h0]; simp
  · rw [Real.log_mul hm.ne' h0]; ring

/-! ### Gradients -/

theorem continuous_gradient {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) : Continuous (gradient f) := by
  have e : gradient f = fun x => (InnerProductSpace.toDual ℝ (Point d)).symm (fderiv ℝ f x) := rfl
  rw [e]
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

theorem fderiv_eq_inner_gradient (f : Point d → ℝ) (x v : Point d) :
    fderiv ℝ f x v = ⟪gradient f x, v⟫ := by
  unfold gradient
  rw [InnerProductSpace.toDual_symm_apply]

theorem gradient_sub_const (f : Point d → ℝ) (a : ℝ) :
    gradient (fun x => f x - a) = gradient f := by
  funext x
  unfold gradient
  rw [fderiv_sub_const]

theorem gradient_mul_cos {g θ : Point d → ℝ} {x : Point d} (hg : DifferentiableAt ℝ g x)
    (hθ : DifferentiableAt ℝ θ x) :
    gradient (fun y => g y * Real.cos (θ y)) x =
      g x • (-Real.sin (θ x) • gradient θ x) + Real.cos (θ x) • gradient g x := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp hθ.hasGradientAt).cos
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).mul h1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp

theorem gradient_mul_sin {g θ : Point d → ℝ} {x : Point d} (hg : DifferentiableAt ℝ g x)
    (hθ : DifferentiableAt ℝ θ x) :
    gradient (fun y => g y * Real.sin (θ y)) x =
      g x • (Real.cos (θ x) • gradient θ x) + Real.sin (θ x) • gradient g x := by
  have h1 := (hasGradientAt_iff_hasFDerivAt.mp hθ.hasGradientAt).sin
  have h2 := (hasGradientAt_iff_hasFDerivAt.mp hg.hasGradientAt).mul h1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h2.congr_fderiv ?_))
  ext v
  simp

theorem norm_sq_rot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p q : E)
    (γ s c : ℝ) (h : s ^ 2 + c ^ 2 = 1) :
    ‖γ • (-s • p) + c • q‖ ^ 2 + ‖γ • (c • p) + s • q‖ ^ 2 = ‖q‖ ^ 2 + γ ^ 2 * ‖p‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real]
  simp only [norm_smul, real_inner_smul_left, real_inner_smul_right, Real.norm_eq_abs, mul_pow,
    sq_abs, abs_neg]
  linear_combination (‖q‖ ^ 2 + γ ^ 2 * ‖p‖ ^ 2) * h

/-- The partition `cos² θ + sin² θ = 1` costs the energy `g² ‖∇θ‖²`. -/
theorem energy_split_pointwise {g θ : Point d → ℝ} {x : Point d} (hg : DifferentiableAt ℝ g x)
    (hθ : DifferentiableAt ℝ θ x) :
    ‖gradient (fun y => g y * Real.cos (θ y)) x‖ ^ 2 +
        ‖gradient (fun y => g y * Real.sin (θ y)) x‖ ^ 2 =
      ‖gradient g x‖ ^ 2 + g x ^ 2 * ‖gradient θ x‖ ^ 2 := by
  rw [gradient_mul_cos hg hθ, gradient_mul_sin hg hθ]
  exact norm_sq_rot _ _ _ _ _ (Real.sin_sq_add_cos_sq _)

theorem exists_bound_of_compactSupport {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    (∃ C : ℝ, ∀ x, |f x| ≤ C) ∧ ∃ G : ℝ, ∀ x, ‖gradient f x‖ ≤ G := by
  constructor
  · obtain ⟨C, hC⟩ := hf.continuous.bounded_above_of_compact_support hc
    exact ⟨C, fun x => by simpa [Real.norm_eq_abs] using hC x⟩
  · have hcg : HasCompactSupport (gradient f) := by
      have e : gradient f =
          (InnerProductSpace.toDual ℝ (Point d)).symm ∘ fderiv ℝ f := rfl
      rw [e]
      exact (hc.fderiv ℝ).comp_left (map_zero _)
    exact (continuous_gradient (hf.of_le (by simp))).bounded_above_of_compact_support hcg

/-! ### The cut-off angle -/

theorem deriv_smoothTransition_of_neg {s : ℝ} (hs : s < 0) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hs] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv Real.smoothTransition s = 0 := by
  have h : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hs] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

theorem contDiff_smoothTransition : ContDiff ℝ ∞ Real.smoothTransition :=
  Real.smoothTransition.contDiff

theorem exists_deriv_smoothTransition_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    contDiff_smoothTransition.continuous_deriv (by simp)
  obtain ⟨K, hK⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun s => ?_⟩
  by_cases h0 : s < 0
  · rw [deriv_smoothTransition_of_neg h0, abs_zero]
    exact le_max_right _ _
  by_cases h1 : 1 < s
  · rw [deriv_smoothTransition_of_one_lt h1, abs_zero]
    exact le_max_right _ _
  · have h := hK s ⟨not_lt.mp h0, not_lt.mp h1⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left _ _)

/-- The cut-off angle: `0` on the ball of radius `R / 2` and `π / 2` outside the ball of radius
`(√3 / 2) R`. -/
noncomputable def theta (R : ℝ) (x : Point d) : ℝ :=
  Real.pi / 2 * Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2))

theorem contDiff_theta (R : ℝ) : ContDiff ℝ ∞ (theta R : Point d → ℝ) := by
  unfold theta
  exact contDiff_const.mul (contDiff_smoothTransition.comp
    (((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const).div_const _))

theorem theta_eq_zero {R : ℝ} (hR : 0 < R) {x : Point d} (hx : ‖x‖ ≤ R / 2) :
    theta R x = 0 := by
  unfold theta
  have h : (4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos h, mul_zero]

theorem theta_eq_pi_div_two {R : ℝ} (hR : 0 < R) {x : Point d} (hx : 3 * R ^ 2 ≤ 4 * ‖x‖ ^ 2) :
    theta R x = Real.pi / 2 := by
  unfold theta
  have h : 1 ≤ (4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [Real.smoothTransition.one_of_one_le h, mul_one]

theorem theta_eventually_zero {R : ℝ} (hR : 0 < R) {x : Point d}
    (hx : x ∈ Metric.ball (0 : Point d) (R / 2)) :
    (theta R : Point d → ℝ) =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
  exact theta_eq_zero hR (le_of_lt (mem_ball_zero_iff.mp hy))

theorem theta_eventually_pi_div_two {R : ℝ} (hR : 0 < R) {x : Point d} (hx : R ≤ ‖x‖) :
    (theta R : Point d → ℝ) =ᶠ[𝓝 x] fun _ => Real.pi / 2 := by
  have hopen : IsOpen {y : Point d | 3 * R ^ 2 < 4 * ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_norm.pow 2))
  have hmem : x ∈ {y : Point d | 3 * R ^ 2 < 4 * ‖y‖ ^ 2} := by
    show 3 * R ^ 2 < 4 * ‖x‖ ^ 2
    nlinarith
  filter_upwards [hopen.mem_nhds hmem] with y hy
  exact theta_eq_pi_div_two hR (le_of_lt hy)

theorem gradient_theta (R : ℝ) (x : Point d) :
    gradient (theta R) x =
      (Real.pi / 2 * (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2)) *
        ((2 * R ^ 2)⁻¹ * 8))) • x := by
  have h1 : HasFDerivAt (fun y : Point d => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((h1.const_mul 4).sub_const (R ^ 2)).mul_const (2 * R ^ 2)⁻¹
  have hT : HasDerivAt Real.smoothTransition
      (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2)))
      ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2)) :=
    (contDiff_smoothTransition.differentiable (by simp) _).hasDerivAt
  have h3 := (hT.comp_hasFDerivAt x h2).const_mul (Real.pi / 2)
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.mpr (h3.congr_fderiv ?_))
  ext v
  simp
  ring

theorem norm_gradient_theta_sq_le {K : ℝ} (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K)
    {R : ℝ} (hR : 0 < R) (x : Point d) :
    ‖gradient (theta R) x‖ ^ 2 ≤ (2 * Real.pi * K) ^ 2 / R ^ 2 := by
  rw [gradient_theta, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  by_cases h1 : 1 < (4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2)
  · rw [deriv_smoothTransition_of_one_lt h1]
    have e : (Real.pi / 2 * (0 * ((2 * R ^ 2)⁻¹ * 8))) ^ 2 * ‖x‖ ^ 2 = 0 := by ring
    rw [e]
    positivity
  · have hx : ‖x‖ ^ 2 ≤ R ^ 2 := by
      have h := not_lt.mp h1
      rw [div_le_one (by positivity)] at h
      nlinarith
    have hT2 : (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2))) ^ 2 ≤ K ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hK _) 2
    rw [le_div_iff₀ (by positivity)]
    have e : (Real.pi / 2 * (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2)) *
        ((2 * R ^ 2)⁻¹ * 8))) ^ 2 * ‖x‖ ^ 2 * R ^ 2 =
        (2 * Real.pi) ^ 2 *
          (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2))) ^ 2 *
          (‖x‖ ^ 2 / R ^ 2) := by
      field_simp
      ring
    rw [e]
    have h3 : ‖x‖ ^ 2 / R ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr hx
    calc (2 * Real.pi) ^ 2 *
          (deriv Real.smoothTransition ((4 * ‖x‖ ^ 2 - R ^ 2) / (2 * R ^ 2))) ^ 2 *
          (‖x‖ ^ 2 / R ^ 2) ≤ (2 * Real.pi) ^ 2 * K ^ 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by positivity)) h3 (by positivity)
            (by positivity)
      _ = (2 * Real.pi * K) ^ 2 := by ring

/-! ### The Gaussian base measure -/

theorem integrable_exp_neg_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Point d => Real.exp (-b * ‖x‖ ^ 2)) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  positivity

theorem exp_neg_baseB (d : ℕ) :
    (fun x : Point d => Real.exp (-baseB d x)) = fun x => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) := by
  funext x
  unfold baseB
  rw [neg_mul]

theorem partition_baseB (d : ℕ) :
    partition (baseB d) =
      ENNReal.ofReal ((Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2)) := by
  have hI : Integrable (fun x : Point d => Real.exp (-baseB d x)) := by
    rw [exp_neg_baseB]
    exact integrable_exp_neg_sq d (by norm_num)
  have h : ENNReal.ofReal (∫ x : Point d, Real.exp (-baseB d x)) = partition (baseB d) := by
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    rfl
  rw [← h, exp_neg_baseB, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]

theorem gamma0_isProbabilityMeasure (d : ℕ) : IsProbabilityMeasure (gamma0 d) := by
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((Module.finrank ℝ (Point d) : ℝ) / 2) := by
    positivity
  have h0 : partition (baseB d) ≠ 0 := by
    rw [partition_baseB]
    exact (ENNReal.ofReal_pos.mpr hpos).ne'
  have htop : partition (baseB d) ≠ ⊤ := by
    rw [partition_baseB]
    exact ENNReal.ofReal_ne_top
  constructor
  unfold gamma0 gibbs
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 htop

theorem integral_gamma0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Point d → E) :
    ∫ x, F x ∂(gamma0 d) = ((partition (baseB d))⁻¹).toReal •
      ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • F x := by
  have hmeas : Measurable (gibbsDensity (baseB d)) := by
    unfold gibbsDensity baseB
    fun_prop
  unfold gamma0 gibbs
  rw [integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hmeas (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show (ENNReal.ofReal (Real.exp (-baseB d x))).toReal • F x = _
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  unfold baseB
  simp only [neg_mul]

theorem charFun_gamma0_aux (t : Point d) :
    ∫ x : Point d, Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I) =
      (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := Point d) (b := (3 / 4 : ℂ))
    (by norm_num) Complex.I t
  have e1 : (fun x : Point d =>
      Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Complex.exp (⟪x, t⟫ * Complex.I)) =
      fun v : Point d => Complex.exp (-(3 / 4 : ℂ) * ‖v‖ ^ 2 + Complex.I * ⟪t, v⟫) := by
    funext x
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, real_inner_comm]
    congr 1
    push_cast
    ring
  rw [e1, h]
  congr 2
  rw [Complex.I_sq]
  push_cast
  ring

theorem charFun_gamma0 (t : Point d) :
    charFun (gamma0 d) t = Complex.exp (-(‖t‖ ^ 2 / 3 : ℝ)) := by
  have hP := gamma0_isProbabilityMeasure d
  have key : ∀ s : Point d, charFun (gamma0 d) s =
      (((partition (baseB d))⁻¹).toReal : ℂ) *
        (Real.pi / (3 / 4 : ℂ)) ^ (Module.finrank ℝ (Point d) / 2 : ℂ) *
        Complex.exp (-(‖s‖ ^ 2 / 3 : ℝ)) := by
    intro s
    rw [charFun_apply, integral_gamma0, charFun_gamma0_aux, Complex.real_smul, mul_assoc]
  have h0 := key 0
  rw [charFun_zero, probReal_univ] at h0
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_one] at h0
  rw [key t, ← h0, one_mul]

/-- `γ₀ = N(0, (2/3) I)` is the image of the standard Gaussian under `x ↦ √(2/3) x`. -/
theorem gamma0_eq_map_stdGaussian (d : ℕ) :
    gamma0 d = (stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x) := by
  have hP := gamma0_isProbabilityMeasure d
  have hP2 : IsProbabilityMeasure
      ((stdGaussian (Point d)).map (fun x : Point d => Real.sqrt (2 / 3) • x)) :=
    Measure.isProbabilityMeasure_map (measurable_const_smul _).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hn : ‖Real.sqrt (2 / 3) • t‖ ^ 2 = 2 / 3 * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [charFun_gamma0, charFun_map_smul, charFun_stdGaussian]
  congr 1
  rw [← Complex.ofReal_pow, hn]
  push_cast
  ring

/-- An exponential moment of `γ₀`. -/
theorem gamma0_exp_moment (d : ℕ) :
    ∫ x, Real.exp (3 / 8 * ‖x‖ ^ 2) ∂(gamma0 d) = (2 : ℝ) ^ ((d : ℝ) / 2) := by
  rw [integral_gamma0]
  have e : (fun x : Point d => Real.exp (-(3 / 4 : ℝ) * ‖x‖ ^ 2) • Real.exp (3 / 8 * ‖x‖ ^ 2)) =
      fun x => Real.exp (-(3 / 8 : ℝ) * ‖x‖ ^ 2) := by
    funext x
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  have hfin : Module.finrank ℝ (Point d) = d := finrank_euclideanSpace_fin
  rw [e, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num), partition_baseB,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), hfin, smul_eq_mul]
  have h : Real.pi / (3 / 8) = 2 * (Real.pi / (3 / 4)) := by ring
  rw [h, Real.mul_rpow (by norm_num) (by positivity)]
  have hpos : (0 : ℝ) < (Real.pi / (3 / 4)) ^ ((d : ℝ) / 2) := by positivity
  field_simp

/-- Gaussian concentration: `γ₀(‖x‖ ≥ R) ≤ 1/2` once `R² ≥ 16 d`. -/
theorem gamma0_compl_ball_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 16 * (d : ℝ) ≤ R ^ 2) :
    (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤ 1 / 2 := by
  have hP := gamma0_isProbabilityMeasure d
  have hmom := gamma0_exp_moment d
  have hint : Integrable (fun x : Point d => Real.exp (3 / 8 * ‖x‖ ^ 2)) (gamma0 d) := by
    apply Integrable.of_integral_ne_zero
    rw [hmom]
    positivity
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gamma0 d)
    (Filter.Eventually.of_forall fun x : Point d => (Real.exp_pos (3 / 8 * ‖x‖ ^ 2)).le) hint
    (Real.exp (3 / 8 * R ^ 2))
  have hsub : {x : Point d | R ≤ ‖x‖} ⊆
      {x : Point d | Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)} := by
    intro x hx
    have hx' : R ≤ ‖x‖ := hx
    show Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)
    apply Real.exp_le_exp.mpr
    nlinarith
  have hmono : (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤
      (gamma0 d).real {x : Point d | Real.exp (3 / 8 * R ^ 2) ≤ Real.exp (3 / 8 * ‖x‖ ^ 2)} :=
    measureReal_mono hsub
  rw [hmom] at hmk
  have h2 : (2 : ℝ) ^ ((d : ℝ) / 2) ≤ Real.exp ((d : ℝ) / 2) := by
    rw [← Real.exp_one_rpow]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp 1]) (by positivity)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h3 : Real.exp ((d : ℝ) / 2) * 2 ≤ Real.exp (3 / 8 * R ^ 2) := by
    have h4 : Real.exp ((d : ℝ) / 2 + 1) ≤ Real.exp (3 / 8 * R ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_add] at h4
    nlinarith [Real.add_one_le_exp 1, Real.exp_pos ((d : ℝ) / 2)]
  have hpos := Real.exp_pos (3 / 8 * R ^ 2)
  have h5 : Real.exp (3 / 8 * R ^ 2) * (gamma0 d).real {x : Point d | R ≤ ‖x‖} ≤
      Real.exp (3 / 8 * R ^ 2) * (1 / 2) := by
    have h6 := mul_le_mul_of_nonneg_left hmono hpos.le
    linarith
  exact le_of_mul_le_mul_left h5 hpos

theorem gamma0_ball_ge {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR0 : 0 ≤ R) (hR : 16 * (d : ℝ) ≤ R ^ 2) :
    1 / 2 ≤ (gamma0 d).real (Metric.ball (0 : Point d) R) := by
  have hP := gamma0_isProbabilityMeasure d
  have h := gamma0_compl_ball_le hd hR0 hR
  have e : {x : Point d | R ≤ ‖x‖} = (Metric.ball (0 : Point d) R)ᶜ := by
    ext x
    simp
  rw [e] at h
  have h2 := measureReal_add_measureReal_compl (μ := gamma0 d)
    (Metric.isOpen_ball (x := (0 : Point d)) (ε := R)).measurableSet
  rw [probReal_univ] at h2
  linarith

/-! ### The target `π_u` -/

variable (ϱ χ : ℝ → ℝ)

theorem capBump_eq_zero (hχ : IsRadialCutoff χ) (t : ℝ) (u : Point d) {x : Point d}
    (hx : 6 / 5 ≤ ‖x‖ / Real.sqrt d) : capBump ϱ χ d t u x = 0 := by
  unfold capBump
  have h : χ (‖x‖ / Real.sqrt d) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h2 := (hχ.support hmem).2
    linarith
  rw [h, zero_mul]

theorem integrable_exp_capBump {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u) :
    Integrable (fun x => Real.exp (capBump ϱ χ d t u x)) (gamma0 d) := by
  apply Integrable.of_integral_ne_zero
  show capZ ϱ χ d t u ≠ 0
  exact (lt_of_lt_of_le one_pos hZ).ne'

theorem capPi_isProbabilityMeasure {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u) :
    IsProbabilityMeasure (capPi ϱ χ d t u) := by
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos hZ
  have hint := integrable_exp_capBump ϱ χ hZ
  constructor
  unfold capPi
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.div_const _)
      (Filter.Eventually.of_forall fun x => by positivity),
    integral_div]
  show ENNReal.ofReal (capZ ϱ χ d t u / capZ ϱ χ d t u) = 1
  rw [div_self hZ0.ne', ENNReal.ofReal_one]

/-- Away from the support of the bump, `π_u = Z_u⁻¹ γ₀`. -/
theorem capPi_restrict_far (hχ : IsRadialCutoff χ) (t : ℝ) (u : Point d) {A : Set (Point d)}
    (hA : MeasurableSet A) (hfar : ∀ x ∈ A, 6 / 5 ≤ ‖x‖ / Real.sqrt d) :
    (capPi ϱ χ d t u).restrict A =
      ENNReal.ofReal (capZ ϱ χ d t u)⁻¹ • (gamma0 d).restrict A := by
  unfold capPi
  rw [restrict_withDensity hA]
  have h : (fun x => ENNReal.ofReal (Real.exp (capBump ϱ χ d t u x) / capZ ϱ χ d t u))
      =ᵐ[(gamma0 d).restrict A] fun _ => ENNReal.ofReal (capZ ϱ χ d t u)⁻¹ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hA]
    exact Filter.Eventually.of_forall fun x hx => by
      rw [capBump_eq_zero ϱ χ hχ t u (hfar x hx), Real.exp_zero, one_div]
  rw [withDensity_congr_ae h, withDensity_const]

/-- `γ₀ ≤ 3.1 π_u`. -/
theorem gamma0_le_capPi {t : ℝ} {u : Point d}
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) {S : Set (Point d)}
    (hS : MeasurableSet S) :
    gamma0 d S ≤ ENNReal.ofReal 3.1 * capPi ϱ χ d t u S := by
  calc gamma0 d S = ((capPi ϱ χ d t u).withDensity
        (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x)))) S := by
        rw [← hden]
    _ = ∫⁻ x in S, ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))
          ∂(capPi ϱ χ d t u) := withDensity_apply _ hS
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal 3.1 ∂(capPi ϱ χ d t u) :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hle x)
    _ = ENNReal.ofReal 3.1 * capPi ϱ χ d t u S := setLIntegral_const _ _

/-- A ball of radius `R ≥ 4 √d` carries a fixed fraction of the mass of `π_u`. -/
theorem capPi_ball_ge {d : ℕ} (hd : 1 ≤ d) {t : ℝ} {u : Point d} (hZ : 1 ≤ capZ ϱ χ d t u)
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : 16 * (d : ℝ) ≤ R ^ 2) :
    5 / 31 ≤ (capPi ϱ χ d t u).real (Metric.ball (0 : Point d) R) := by
  have hP := capPi_isProbabilityMeasure ϱ χ hZ
  have hP0 := gamma0_isProbabilityMeasure d
  have h1 := gamma0_ball_ge hd hR0 hR
  have h2 := gamma0_le_capPi ϱ χ hden hle
    (Metric.isOpen_ball (x := (0 : Point d)) (ε := R)).measurableSet
  have h3 : (gamma0 d).real (Metric.ball (0 : Point d) R) ≤
      3.1 * (capPi ϱ χ d t u).real (Metric.ball (0 : Point d) R) := by
    have h4 := ENNReal.toReal_mono (by finiteness) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at h4
  norm_num at h3 ⊢
  linarith

/-! ### The Gaussian log-Sobolev inequality for `γ₀` -/

/-- The linear map `y ↦ √(2/3) y` from `ℝ^d` with the product structure to Euclidean space. -/
noncomputable def embed (d : ℕ) : (Fin d → ℝ) →L[ℝ] Point d :=
  Real.sqrt (2 / 3) • ((EuclideanSpace.equiv (Fin d) ℝ).symm : (Fin d → ℝ) →L[ℝ] Point d)

theorem embed_apply (y : Fin d → ℝ) : embed d y = Real.sqrt (2 / 3) • WithLp.toLp 2 y := rfl

theorem gamma0_eq_map_pi (d : ℕ) :
    gamma0 d = (GaussianMeasure.stdGaussianPi d).map (embed d) := by
  have h : (embed d : (Fin d → ℝ) → Point d) =
      (fun x : Point d => Real.sqrt (2 / 3) • x) ∘ (WithLp.toLp 2) := rfl
  have h2 : stdGaussian (Point d) =
      (GaussianMeasure.stdGaussianPi d).map (WithLp.toLp 2) := map_pi_eq_stdGaussian.symm
  rw [gamma0_eq_map_stdGaussian, h2, Measure.map_map (measurable_const_smul _) (by fun_prop), h]

theorem partialDeriv_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (i : Fin d)
    (y : Fin d → ℝ) :
    GaussianLSI.partialDeriv i (fun y => f (embed d y)) y =
      Real.sqrt (2 / 3) * (gradient f (embed d y)) i := by
  unfold GaussianLSI.partialDeriv
  have h : fderiv ℝ (fun y => f (embed d y)) y = (fderiv ℝ f (embed d y)).comp (embed d) :=
    ((hf (embed d y)).hasFDerivAt.comp y (embed d).hasFDerivAt).fderiv
  have e : embed d (Pi.single i (1 : ℝ)) =
      Real.sqrt (2 / 3) • EuclideanSpace.single i (1 : ℝ) := rfl
  rw [h, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient, e, real_inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

theorem gradNormSq_comp_embed {f : Point d → ℝ} (hf : Differentiable ℝ f) (y : Fin d → ℝ) :
    GaussianLSI.gradNormSq d (fun y => f (embed d y)) y =
      2 / 3 * ‖gradient f (embed d y)‖ ^ 2 := by
  unfold GaussianLSI.gradNormSq
  simp_rw [partialDeriv_comp_embed hf, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 / 3 by norm_num)]
  rw [← Finset.mul_sum, EuclideanSpace.real_norm_sq_eq]

/-- The Gaussian log-Sobolev inequality `LSI(3/2)` for `γ₀ = N(0, (2/3) I)`, for `C¹` functions
that are bounded together with their gradient. -/
theorem gaussian_lsi {f : Point d → ℝ} (hf : ContDiff ℝ 1 f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {G : ℝ} (hG : ∀ x, ‖gradient f x‖ ≤ G) :
    ent (gamma0 d) (fun x => f x ^ 2) ≤ 4 / 3 * energy (gamma0 d) f := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hfc : Continuous f := hf.continuous
  have hg1 : ContDiff ℝ 1 (fun y : Fin d → ℝ => f (embed d y)) := hf.comp (embed d).contDiff
  have hgc : Continuous (fun y : Fin d → ℝ => f (embed d y)) := hg1.continuous
  have hcont : ∀ i : Fin d, Continuous
      (fun y => GaussianLSI.partialDeriv i (fun y => f (embed d y)) y) := fun i =>
    (hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmem : GaussianLSI.MemW12GaussianPi d (fun y => f (embed d y))
      (GaussianMeasure.stdGaussianPi d) := by
    refine ⟨MemLp.of_bound hgc.aestronglyMeasurable C (ae_of_all _ fun y => ?_), fun i => ?_⟩
    · rw [Real.norm_eq_abs]
      exact hC _
    · refine MemLp.of_bound (hcont i).aestronglyMeasurable G (ae_of_all _ fun y => ?_)
      rw [partialDeriv_comp_embed hdiff, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have h1 : Real.sqrt (2 / 3) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
      have h2 : |(gradient f (embed d y)) i| ≤ ‖gradient f (embed d y)‖ := by
        have h3 := PiLp.norm_apply_le (gradient f (embed d y)) i
        rwa [Real.norm_eq_abs] at h3
      calc Real.sqrt (2 / 3) * |(gradient f (embed d y)) i| ≤ 1 * G :=
            mul_le_mul h1 (h2.trans (hG _)) (abs_nonneg _) zero_le_one
        _ = G := one_mul G
  have hφ : Continuous (fun u : ℝ => u ^ 2 * Real.log (u ^ 2)) :=
    Real.continuous_mul_log.comp (continuous_pow 2)
  have hlog : Integrable (fun y => (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2))
      (GaussianMeasure.stdGaussianPi d) := by
    obtain ⟨K, hK⟩ :=
      (isCompact_Icc (a := -C) (b := C)).exists_bound_of_continuousOn hφ.continuousOn
    exact Integrable.mono' (integrable_const K) (hφ.comp hgc).aestronglyMeasurable
      (ae_of_all _ fun y => hK (f (embed d y)) (abs_le.mp (hC _)))
  have key := GaussianLSI.gaussian_logSobolev_W12_pi hmem (hdiff.comp (embed d).differentiable)
    hcont hlog
  have key' : (∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d)) -
      (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) *
        Real.log (∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d)) ≤
      2 * ∫ y, GaussianLSI.gradNormSq d (fun y => f (embed d y)) y
        ∂(GaussianMeasure.stdGaussianPi d) := key
  simp_rw [gradNormSq_comp_embed hdiff] at key'
  rw [integral_const_mul] at key'
  have hmeas : AEMeasurable (embed d) (GaussianMeasure.stdGaussianPi d) :=
    (embed d).continuous.measurable.aemeasurable
  have i1 : ∫ x, f x ^ 2 * Real.log (f x ^ 2) ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 * Real.log ((f (embed d y)) ^ 2)
        ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2 * Real.log (f x ^ 2))
      (hφ.comp hfc).aestronglyMeasurable]
  have i2 : ∫ x, f x ^ 2 ∂(gamma0 d) =
      ∫ y, (f (embed d y)) ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => f x ^ 2)
      (hfc.pow 2).aestronglyMeasurable]
  have i3 : ∫ x, ‖gradient f x‖ ^ 2 ∂(gamma0 d) =
      ∫ y, ‖gradient f (embed d y)‖ ^ 2 ∂(GaussianMeasure.stdGaussianPi d) := by
    rw [gamma0_eq_map_pi, integral_map hmeas (f := fun x => ‖gradient f x‖ ^ 2)
      ((continuous_gradient hf).norm.pow 2).aestronglyMeasurable]
  unfold ent energy
  rw [i1, i2, i3]
  linarith

theorem BC.const_mul (c : ℝ) {F : Point d → ℝ} (hF : BC F) : BC (fun x => c * F x) :=
  (BC.const c).mul hF

/-! ### The two pieces `g cos θ` and `g sin θ` -/

/-- The inner piece `g cos θ`, supported in the ball of radius `R`. -/
noncomputable def cutIn (R : ℝ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x * Real.cos (theta R x)

/-- The outer piece `g sin θ`, vanishing on the ball of radius `R / 2`. -/
noncomputable def cutOut (R : ℝ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x * Real.sin (theta R x)

theorem contDiff_cutIn {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (R : ℝ) :
    ContDiff ℝ ∞ (cutIn R g) :=
  hg.mul (Real.contDiff_cos.comp (contDiff_theta R))

theorem contDiff_cutOut {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) (R : ℝ) :
    ContDiff ℝ ∞ (cutOut R g) :=
  hg.mul (Real.contDiff_sin.comp (contDiff_theta R))

theorem cut_sq_add (R : ℝ) (g : Point d → ℝ) (x : Point d) :
    cutIn R g x ^ 2 + cutOut R g x ^ 2 = g x ^ 2 := by
  unfold cutIn cutOut
  linear_combination (g x ^ 2) * Real.sin_sq_add_cos_sq (theta R x)

theorem cutIn_eq_zero (g : Point d → ℝ) {R : ℝ} (hR : 0 < R) {x : Point d}
    (hx : x ∉ Metric.ball (0 : Point d) R) : cutIn R g x = 0 := by
  have hx' : R ≤ ‖x‖ := by
    rw [mem_ball_zero_iff] at hx
    exact not_lt.mp hx
  unfold cutIn
  rw [theta_eq_pi_div_two hR (by nlinarith [mul_self_le_mul_self hR.le hx']),
    Real.cos_pi_div_two, mul_zero]

theorem cutOut_eq_zero (g : Point d → ℝ) {R : ℝ} (hR : 0 < R) {x : Point d}
    (hx : x ∈ Metric.ball (0 : Point d) (R / 2)) : cutOut R g x = 0 := by
  unfold cutOut
  rw [theta_eq_zero hR (le_of_lt (mem_ball_zero_iff.mp hx)), Real.sin_zero, mul_zero]

theorem gradient_cutOut_eq_zero (g : Point d → ℝ) {R : ℝ} (hR : 0 < R) {x : Point d}
    (hx : x ∈ Metric.ball (0 : Point d) (R / 2)) : gradient (cutOut R g) x = 0 := by
  have h : cutOut R g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
    exact cutOut_eq_zero g hR hy
  rw [h.gradient_eq, gradient_fun_const]

theorem abs_cutIn_le {g : Point d → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (R : ℝ) (x : Point d) :
    |cutIn R g x| ≤ C := by
  unfold cutIn
  rw [abs_mul]
  calc |g x| * |Real.cos (theta R x)| ≤ |g x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC x

theorem abs_cutOut_le {g : Point d → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C) (R : ℝ) (x : Point d) :
    |cutOut R g x| ≤ C := by
  unfold cutOut
  rw [abs_mul]
  calc |g x| * |Real.sin (theta R x)| ≤ |g x| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC x

theorem BC_cutIn {g : Point d → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (R : ℝ) :
    BC (cutIn R g) :=
  ⟨hg.mul (Real.continuous_cos.comp (contDiff_theta R).continuous), C, abs_cutIn_le hC R⟩

theorem BC_cutOut {g : Point d → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) (R : ℝ) :
    BC (cutOut R g) :=
  ⟨hg.mul (Real.continuous_sin.comp (contDiff_theta R).continuous), C, abs_cutOut_le hC R⟩

theorem cut_grad_split {g : Point d → ℝ} (hg : Differentiable ℝ g) (R : ℝ) (x : Point d) :
    ‖gradient (cutIn R g) x‖ ^ 2 + ‖gradient (cutOut R g) x‖ ^ 2 =
      ‖gradient g x‖ ^ 2 + g x ^ 2 * ‖gradient (theta R) x‖ ^ 2 :=
  energy_split_pointwise (hg x) ((contDiff_theta R).differentiable (by simp) x)

theorem cut_grad_le {g : Point d → ℝ} (hg : Differentiable ℝ g) {C G K R : ℝ}
    (hC : ∀ x, |g x| ≤ C) (hG : ∀ x, ‖gradient g x‖ ≤ G)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K) (hR : 0 < R) (x : Point d) :
    ‖gradient (cutIn R g) x‖ ^ 2 + ‖gradient (cutOut R g) x‖ ^ 2 ≤
      G ^ 2 + C ^ 2 * ((2 * Real.pi * K) ^ 2 / R ^ 2) := by
  rw [cut_grad_split hg]
  have h1 : ‖gradient g x‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG x) 2
  have h2 : g x ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  have h3 := norm_gradient_theta_sq_le hK hR x
  have h4 : g x ^ 2 * ‖gradient (theta R) x‖ ^ 2 ≤ C ^ 2 * ((2 * Real.pi * K) ^ 2 / R ^ 2) :=
    mul_le_mul h2 h3 (by positivity) (by positivity)
  linarith

theorem BC_grad {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {G : ℝ}
    (hG : ∀ x, ‖gradient g x‖ ≤ G) : BC (fun x => ‖gradient g x‖ ^ 2) := by
  refine ⟨(continuous_gradient (hg.of_le (by simp))).norm.pow 2, G ^ 2, fun x => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hG x) 2

theorem BC_grad_cutIn {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {C G K R : ℝ}
    (hC : ∀ x, |g x| ≤ C) (hG : ∀ x, ‖gradient g x‖ ≤ G)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K) (hR : 0 < R) :
    BC (fun x => ‖gradient (cutIn R g) x‖ ^ 2) := by
  refine ⟨(continuous_gradient ((contDiff_cutIn hg R).of_le (by simp))).norm.pow 2,
    G ^ 2 + C ^ 2 * ((2 * Real.pi * K) ^ 2 / R ^ 2), fun x => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have h := cut_grad_le (hg.differentiable (by simp)) hC hG hK hR x
  linarith [sq_nonneg ‖gradient (cutOut R g) x‖]

theorem BC_grad_cutOut {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {C G K R : ℝ}
    (hC : ∀ x, |g x| ≤ C) (hG : ∀ x, ‖gradient g x‖ ≤ G)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K) (hR : 0 < R) :
    BC (fun x => ‖gradient (cutOut R g) x‖ ^ 2) := by
  refine ⟨(continuous_gradient ((contDiff_cutOut hg R).of_le (by simp))).norm.pow 2,
    G ^ 2 + C ^ 2 * ((2 * Real.pi * K) ^ 2 / R ^ 2), fun x => ?_⟩
  rw [abs_of_nonneg (by positivity)]
  have h := cut_grad_le (hg.differentiable (by simp)) hC hG hK hR x
  linarith [sq_nonneg ‖gradient (cutIn R g) x‖]

theorem norm_gradient_cutOut_le {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {C G K R : ℝ}
    (hC : ∀ x, |g x| ≤ C) (hG : ∀ x, ‖gradient g x‖ ≤ G)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K) (hR : 0 < R) (x : Point d) :
    ‖gradient (cutOut R g) x‖ ≤ G ^ 2 + C ^ 2 * ((2 * Real.pi * K) ^ 2 / R ^ 2) + 1 := by
  have h := cut_grad_le (hg.differentiable (by simp)) hC hG hK hR x
  nlinarith [sq_nonneg ‖gradient (cutIn R g) x‖, sq_nonneg (‖gradient (cutOut R g) x‖ - 1)]

/-! ### The two local inequalities -/

/-- The part inside a set `B`: a log-Sobolev inequality for the conditioned measure gives one
for functions supported in `B`, with the defect `log (1 / π(B))`. -/
theorem ent_inside {π : Measure (Point d)} [IsProbabilityMeasure π] {B : Set (Point d)}
    (hB : MeasurableSet B) {α m₀ : ℝ} (hloc : SatisfiesLSISmooth (π[|B]) α) (hα : 0 < α)
    (hm₀ : 0 < m₀) (hball : m₀ ≤ π.real B) {F : Point d → ℝ} (hF : ContDiff ℝ ∞ F)
    (hFG : BC (fun x => ‖gradient F x‖ ^ 2)) (hF0 : ∀ x, x ∉ B → F x = 0) :
    ent π (fun x => F x ^ 2) ≤
      2 / α * energy π F + Real.log (1 / m₀) * ∫ x, F x ^ 2 ∂π := by
  have hm : 0 < π.real B := lt_of_lt_of_le hm₀ hball
  have hne0 : π B ≠ 0 := by
    intro h0
    rw [measureReal_def, h0] at hm
    simp at hm
  have hnetop : π B ≠ ⊤ := measure_ne_top _ _
  have e1 : (π[|B]).restrict B = (π B)⁻¹ • π.restrict B := by
    rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hB,
      Set.inter_self]
  have hres : π.restrict B = ENNReal.ofReal (π.real B) • (π[|B]).restrict B := by
    rw [e1, smul_smul, ofReal_measureReal, ENNReal.mul_inv_cancel hne0 hnetop, one_smul]
  have h1 := ent_of_restrict hm hres (h := fun x => F x ^ 2)
    (fun x hx => by rw [hF0 x hx]; norm_num)
  have h2 := hloc F hF
  have h3 : π.real B * energy (π[|B]) F ≤ energy π F := by
    unfold energy
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.toReal_inv]
    have e2 : π.real B * (π B).toReal⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    rw [e2, one_mul]
    exact setIntegral_le_integral (hFG.integrable π)
      (Filter.Eventually.of_forall fun x => by positivity)
  have hI : 0 ≤ ∫ x, F x ^ 2 ∂π := integral_nonneg fun x => sq_nonneg _
  have hlog : -Real.log (π.real B) ≤ Real.log (1 / m₀) := by
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hm₀ hball)
  have h4 : π.real B * ent (π[|B]) (fun x => F x ^ 2) ≤ 2 / α * energy π F := by
    calc π.real B * ent (π[|B]) (fun x => F x ^ 2)
        ≤ π.real B * (2 / α * energy (π[|B]) F) := mul_le_mul_of_nonneg_left h2 hm.le
      _ = 2 / α * (π.real B * energy (π[|B]) F) := by ring
      _ ≤ 2 / α * energy π F := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 := mul_le_mul_of_nonneg_left hlog hI
  rw [h1]
  linarith

/-- The part outside: where `π = z γ₀`, the Gaussian log-Sobolev inequality applies, with the
defect `log (1 / z)`. -/
theorem ent_outside {π : Measure (Point d)} {A : Set (Point d)} {z : ℝ} (hz : 0 < z)
    (hres : π.restrict A = ENNReal.ofReal z • (gamma0 d).restrict A) {F : Point d → ℝ}
    (hF : ContDiff ℝ 1 F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) {G : ℝ} (hG : ∀ x, ‖gradient F x‖ ≤ G)
    (hF0 : ∀ x, x ∉ A → F x = 0) (hG0 : ∀ x, x ∉ A → gradient F x = 0) :
    ent π (fun x => F x ^ 2) ≤
      4 / 3 * energy π F + Real.log (1 / z) * ∫ x, F x ^ 2 ∂π := by
  have h1 := ent_of_restrict hz hres (h := fun x => F x ^ 2)
    (fun x hx => by rw [hF0 x hx]; norm_num)
  have h2 := gaussian_lsi hF hC hG
  have h3 : energy π F = z * energy (gamma0 d) F :=
    integral_of_restrict hz.le hres (h := fun x => ‖gradient F x‖ ^ 2)
      (fun x hx => by rw [hG0 x hx]; norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hz.le
  have hlog : Real.log (1 / z) = -Real.log z := by rw [one_div, Real.log_inv]
  rw [h1, h3, hlog]
  linarith

/-! ### The defective log-Sobolev inequality -/

theorem defective_lsi {π : Measure (Point d)} [IsProbabilityMeasure π]
    {R α m₀ z K Kmax L : ℝ} (hR : 0 < R)
    (hloc : SatisfiesLSISmooth (π[|Metric.ball (0 : Point d) R]) α) (hα : 0 < α)
    (hm₀ : 0 < m₀) (hball : m₀ ≤ π.real (Metric.ball (0 : Point d) R)) (hz : 0 < z)
    (hres : π.restrict (Metric.ball (0 : Point d) (R / 2))ᶜ =
      ENNReal.ofReal z • (gamma0 d).restrict (Metric.ball (0 : Point d) (R / 2))ᶜ)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K)
    (hA1 : 2 / α ≤ Kmax) (hA2 : 4 / 3 ≤ Kmax) (hL1 : Real.log (1 / m₀) ≤ L)
    (hL2 : Real.log (1 / z) ≤ L)
    {g : Point d → ℝ} (hg : ContDiff ℝ ∞ g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) {G : ℝ}
    (hG : ∀ x, ‖gradient g x‖ ≤ G) :
    ent π (fun x => g x ^ 2) ≤
      Kmax * energy π g + (Kmax * ((2 * Real.pi * K) ^ 2 / R ^ 2) + L) * ∫ x, g x ^ 2 ∂π := by
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  have hBg : BC g := ⟨hg.continuous, C, hC⟩
  have hBa : BC (cutIn R g) := BC_cutIn hg.continuous hC R
  have hBb : BC (cutOut R g) := BC_cutOut hg.continuous hC R
  have hGa := BC_grad_cutIn hg hC hG hK hR
  have hGb := BC_grad_cutOut hg hC hG hK hR
  have hGg := BC_grad hg hG
  -- subadditivity
  have e0 : (fun x => g x ^ 2) = fun x => cutIn R g x ^ 2 + cutOut R g x ^ 2 := by
    funext x
    exact (cut_sq_add R g x).symm
  have s1 : ent π (fun x => g x ^ 2) ≤
      ent π (fun x => cutIn R g x ^ 2) + ent π (fun x => cutOut R g x ^ 2) := by
    rw [e0]
    exact ent_add_le hBa.sq hBb.sq (fun x => sq_nonneg _) (fun x => sq_nonneg _)
  -- the two pieces
  have s2 := ent_inside (π := π) Metric.isOpen_ball.measurableSet hloc hα hm₀ hball
    (contDiff_cutIn hg R) hGa (fun x hx => cutIn_eq_zero g hR hx)
  have s3 := ent_outside (π := π) hz hres ((contDiff_cutOut hg R).of_le (by simp))
    (abs_cutOut_le hC R) (norm_gradient_cutOut_le hg hC hG hK hR)
    (fun x hx => cutOut_eq_zero g hR (not_not.mp hx))
    (fun x hx => gradient_cutOut_eq_zero g hR (not_not.mp hx))
  -- masses
  have hI : ∫ x, cutIn R g x ^ 2 ∂π + ∫ x, cutOut R g x ^ 2 ∂π = ∫ x, g x ^ 2 ∂π := by
    rw [← integral_add (hBa.sq.integrable π) (hBb.sq.integrable π), e0]
  have hIa : 0 ≤ ∫ x, cutIn R g x ^ 2 ∂π := integral_nonneg fun x => sq_nonneg _
  have hIb : 0 ≤ ∫ x, cutOut R g x ^ 2 ∂π := integral_nonneg fun x => sq_nonneg _
  -- energies
  have hEa : 0 ≤ energy π (cutIn R g) := integral_nonneg fun x => by positivity
  have hEb : 0 ≤ energy π (cutOut R g) := integral_nonneg fun x => by positivity
  have hE : energy π (cutIn R g) + energy π (cutOut R g) ≤
      energy π g + (2 * Real.pi * K) ^ 2 / R ^ 2 * ∫ x, g x ^ 2 ∂π := by
    have q1 : energy π (cutIn R g) + energy π (cutOut R g) =
        ∫ x, (‖gradient (cutIn R g) x‖ ^ 2 + ‖gradient (cutOut R g) x‖ ^ 2) ∂π :=
      (integral_add (hGa.integrable π) (hGb.integrable π)).symm
    have hθ : BC (fun x => (2 * Real.pi * K) ^ 2 / R ^ 2 * g x ^ 2) := hBg.sq.const_mul _
    have q2 : ∫ x, (‖gradient (cutIn R g) x‖ ^ 2 + ‖gradient (cutOut R g) x‖ ^ 2) ∂π ≤
        ∫ x, (‖gradient g x‖ ^ 2 + (2 * Real.pi * K) ^ 2 / R ^ 2 * g x ^ 2) ∂π := by
      refine integral_mono ((hGa.add hGb).integrable π) ((hGg.add hθ).integrable π) fun x => ?_
      show ‖gradient (cutIn R g) x‖ ^ 2 + ‖gradient (cutOut R g) x‖ ^ 2 ≤
        ‖gradient g x‖ ^ 2 + (2 * Real.pi * K) ^ 2 / R ^ 2 * g x ^ 2
      rw [cut_grad_split hgd]
      have h3 := norm_gradient_theta_sq_le hK hR x
      have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (g x))
      linarith
    have q3 : ∫ x, (‖gradient g x‖ ^ 2 + (2 * Real.pi * K) ^ 2 / R ^ 2 * g x ^ 2) ∂π =
        energy π g + (2 * Real.pi * K) ^ 2 / R ^ 2 * ∫ x, g x ^ 2 ∂π := by
      rw [integral_add (hGg.integrable π) (hθ.integrable π), integral_const_mul]
      rfl
    linarith
  have hKmax : 0 ≤ Kmax := by linarith
  have t1 := mul_le_mul_of_nonneg_right hA1 hEa
  have t2 := mul_le_mul_of_nonneg_right hA2 hEb
  have t3 := mul_le_mul_of_nonneg_right hL1 hIa
  have t4 := mul_le_mul_of_nonneg_right hL2 hIb
  have t5 := mul_le_mul_of_nonneg_left hE hKmax
  have t6 : L * ∫ x, cutIn R g x ^ 2 ∂π + L * ∫ x, cutOut R g x ^ 2 ∂π =
      L * ∫ x, g x ^ 2 ∂π := by rw [← mul_add, hI]
  linarith

/-! ### Removing the defect -/

theorem tight_lsi {π : Measure (Point d)} [IsProbabilityMeasure π] {A B β : ℝ} (hB : 0 ≤ B)
    (hdef : ∀ g : Point d → ℝ, ContDiff ℝ ∞ g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      (∃ G : ℝ, ∀ x, ‖gradient g x‖ ≤ G) →
      ent π (fun x => g x ^ 2) ≤ A * energy π g + B * ∫ x, g x ^ 2 ∂π)
    (hPI : SatisfiesPI π β) {f : Point d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ent π (fun x => f x ^ 2) ≤ (A + (B + 5) / β) * energy π f := by
  obtain ⟨⟨C, hC⟩, ⟨G, hG⟩⟩ := exists_bound_of_compactSupport hf hc
  have hBf : BC f := ⟨hf.continuous, C, hC⟩
  have hBg : BC (fun x => f x - ∫ y, f y ∂π) := by
    have h := hBf.add (BC.const (-∫ y, f y ∂π))
    simpa [sub_eq_add_neg] using h
  have hgrad : gradient (fun x => f x - ∫ y, f y ∂π) = gradient f := gradient_sub_const f _
  have h1 := ent_shift_le (μ := π) hBg (∫ y, f y ∂π)
  have e1 : (fun x => (f x - ∫ y, f y ∂π + ∫ y, f y ∂π) ^ 2) = fun x => f x ^ 2 := by
    funext x
    rw [sub_add_cancel]
  rw [e1] at h1
  have h2 := hdef (fun x => f x - ∫ y, f y ∂π) (hf.sub contDiff_const)
    ⟨C + |∫ y, f y ∂π|, fun x => (abs_sub _ _).trans (add_le_add (hC x) le_rfl)⟩
    ⟨G, fun x => by rw [hgrad]; exact hG x⟩
  have e2 : energy π (fun x => f x - ∫ y, f y ∂π) = energy π f := by
    unfold energy
    rw [hgrad]
  have e3 : ∫ x, (f x - ∫ y, f y ∂π) ^ 2 ∂π = var π f := by
    have i1 := hBf.sq.integrable π
    have i2 : Integrable (fun x => 2 * (∫ y, f y ∂π) * f x) π := (hBf.integrable π).const_mul _
    have i12 : Integrable (fun x => f x ^ 2 - 2 * (∫ y, f y ∂π) * f x) π := i1.sub i2
    have e4 : (fun x => (f x - ∫ y, f y ∂π) ^ 2) =
        fun x => f x ^ 2 - 2 * (∫ y, f y ∂π) * f x + (∫ y, f y ∂π) ^ 2 := by
      funext x
      ring
    rw [e4, integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      integral_const]
    unfold var
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have h3 := hPI f hf hc
  rw [e2, e3] at h2
  rw [e3] at h1
  have h4 : (B + 5) * var π f ≤ (B + 5) * (1 / β * energy π f) :=
    mul_le_mul_of_nonneg_left h3 (by linarith)
  have e5 : (A + (B + 5) / β) * energy π f =
      A * energy π f + (B + 5) * (1 / β * energy π f) := by ring
  rw [e5]
  linarith

/-! ### Arithmetic -/

theorem resistance_facts {u : Point d} {t cm cp : ℝ} (ht : 4 ≤ t) (hcm : 0 < cm) (hcp : 0 < cp)
    (h : cm * (Real.exp (-t ^ 2 / 2) / t) ≤ capTail d u t ∧
      capTail d u t ≤ cp * (Real.exp (-t ^ 2 / 2) / t)) :
    0 < resistance d u t ∧ 1 ≤ cp * resistance d u t := by
  have ht0 : 0 < t := by linarith
  have he : 0 < Real.exp (-t ^ 2 / 2) / t := div_pos (Real.exp_pos _) ht0
  have hp : 0 < capTail d u t := lt_of_lt_of_le (mul_pos hcm he) h.1
  have hpt : 0 < capTail d u t * t ^ 2 := by positivity
  have hle : capTail d u t * t ^ 2 ≤ cp := by
    have h1 : Real.exp (-t ^ 2 / 2) / t * t ^ 2 ≤ 1 := by
      have e : Real.exp (-t ^ 2 / 2) / t * t ^ 2 = t * Real.exp (-t ^ 2 / 2) := by
        field_simp
      rw [e]
      have h2 : t ≤ Real.exp (t ^ 2 / 2) := by
        have h3 := Real.add_one_le_exp (t ^ 2 / 2)
        nlinarith [sq_nonneg (t - 1)]
      have h4 : Real.exp (-t ^ 2 / 2) * Real.exp (t ^ 2 / 2) = 1 := by
        rw [← Real.exp_add]
        have : -t ^ 2 / 2 + t ^ 2 / 2 = 0 := by ring
        rw [this, Real.exp_zero]
      nlinarith [Real.exp_pos (-t ^ 2 / 2), Real.exp_pos (t ^ 2 / 2)]
    calc capTail d u t * t ^ 2 ≤ cp * (Real.exp (-t ^ 2 / 2) / t) * t ^ 2 :=
          mul_le_mul_of_nonneg_right h.2 (by positivity)
      _ = cp * (Real.exp (-t ^ 2 / 2) / t * t ^ 2) := by ring
      _ ≤ cp * 1 := mul_le_mul_of_nonneg_left h1 hcp.le
      _ = cp := mul_one cp
  unfold resistance
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div, le_div_iff₀ hpt, one_mul]
  exact hle

theorem radius_facts {d : ℕ} (hd : 1 ≤ d) {Rt : ℝ} (hRt : 0 < Rt) :
    0 < 4 * Real.sqrt ((Rt + 1) * d) ∧
      (4 * Real.sqrt ((Rt + 1) * d)) ^ 2 = 16 * ((Rt + 1) * d) ∧
      ∀ x : Point d, x ∉ Metric.ball (0 : Point d) (4 * Real.sqrt ((Rt + 1) * d) / 2) →
        6 / 5 ≤ ‖x‖ / Real.sqrt d := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : 0 < (Rt + 1) * d := by positivity
  have hsq : 0 < Real.sqrt ((Rt + 1) * d) := Real.sqrt_pos.mpr hpos
  refine ⟨by positivity, ?_, fun x hx => ?_⟩
  · rw [mul_pow, Real.sq_sqrt hpos.le]
    norm_num
  · have hx' : 4 * Real.sqrt ((Rt + 1) * d) / 2 ≤ ‖x‖ := by
      rw [mem_ball_zero_iff] at hx
      exact not_lt.mp hx
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
    have hmono : Real.sqrt d ≤ Real.sqrt ((Rt + 1) * d) :=
      Real.sqrt_le_sqrt (by nlinarith)
    rw [le_div_iff₀ hsd]
    linarith

theorem alpha_facts {d : ℕ} (hd : 1 ≤ d) {Rt cp c12 R : ℝ} (hRt : 0 < Rt)
    (h1 : 1 ≤ cp * Rt) (hc12 : 0 < c12) (hR2 : R ^ 2 = 16 * ((Rt + 1) * d)) :
    0 < c12 / (Rt + R ^ 2 / d) ∧
      2 / (c12 / (Rt + R ^ 2 / d)) ≤ 2 * (17 + 16 * cp) / c12 * Rt := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : Rt + R ^ 2 / d = 17 * Rt + 16 := by
    rw [hR2]
    field_simp
    ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [div_div_eq_mul_div, div_le_iff₀ hc12]
  have e2 : 2 * (17 + 16 * cp) / c12 * Rt * c12 = 2 * (17 * Rt + 16 * (cp * Rt)) := by
    field_simp
  rw [e2]
  linarith

theorem defect_facts {d : ℕ} (hd : 1 ≤ d) {K2 Kθ Rt R : ℝ} (hK2 : 0 ≤ K2) (hKθ : 0 ≤ Kθ)
    (hRt : 0 < Rt) (hR2 : R ^ 2 = 16 * ((Rt + 1) * d)) :
    K2 * Rt * (Kθ / R ^ 2) ≤ K2 * Kθ / 16 := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [hR2]
  have h1 : Rt / (16 * ((Rt + 1) * d)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have e : K2 * Rt * (Kθ / (16 * ((Rt + 1) * d))) = K2 * Kθ * (Rt / (16 * ((Rt + 1) * d))) := by
    field_simp
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK2 hKθ)
  linarith

/-- The statement for one triple `(t, d, u)`, with the local log-Sobolev inequality and the
global Poincaré inequality as hypotheses. -/
theorem main_step (ϱ χ : ℝ → ℝ) (hχ : IsRadialCutoff χ) {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    {u : Point d} {cp c12 c13 K : ℝ} (hcp : 0 < cp) (hc12 : 0 < c12) (hc13 : 0 < c13)
    (hK : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ K)
    (hRt : 0 < resistance d u t) (hRt1 : 1 ≤ cp * resistance d u t)
    (hZ : 1 ≤ capZ ϱ χ d t u ∧ capZ ϱ χ d t u ≤ 3.1)
    (hden : gamma0 d = (capPi ϱ χ d t u).withDensity
      (fun x => ENNReal.ofReal (capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x))))
    (hle : ∀ x, capZ ϱ χ d t u * Real.exp (-capBump ϱ χ d t u x) ≤ 3.1)
    (hloc : ∀ R : ℝ, 0 < R →
      SatisfiesLSISmooth ((capPi ϱ χ d t u)[|Metric.ball (0 : Point d) R])
        (c12 / (resistance d u t + R ^ 2 / d)))
    (hPI : SatisfiesPI (capPi ϱ χ d t u) (c13 / resistance d u t)) :
    SatisfiesLSI (capPi ϱ χ d t u)
      (2 / (max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) +
        (max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) * (2 * Real.pi * K) ^ 2 / 16 +
          Real.log (31 / 5) + 5) / c13) / resistance d u t) := by
  have hP := capPi_isProbabilityMeasure ϱ χ hZ.1
  have hK2a : 2 * (17 + 16 * cp) / c12 ≤ max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) :=
    le_max_left _ _
  have hK2b : 4 * cp / 3 ≤ max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) := le_max_right _ _
  have hK2pos : 0 < max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) :=
    lt_of_lt_of_le (by positivity) hK2b
  generalize max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) = K2 at hK2a hK2b hK2pos ⊢
  generalize hRtdef : resistance d u t = Rt at hRt hRt1 hloc hPI ⊢
  obtain ⟨hR, hR2, hfar⟩ := radius_facts hd hRt
  generalize 4 * Real.sqrt ((Rt + 1) * d) = R at hR hR2 hfar
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hZ0 : 0 < capZ ϱ χ d t u := lt_of_lt_of_le one_pos hZ.1
  obtain ⟨hα, hαle⟩ := alpha_facts hd hRt hRt1 hc12 hR2
  have h16 : 16 * (d : ℝ) ≤ R ^ 2 := by
    rw [hR2]
    nlinarith [mul_pos hRt (by linarith : (0 : ℝ) < d)]
  have hball := capPi_ball_ge ϱ χ hd hZ.1 hden hle hR.le h16
  have hres := capPi_restrict_far ϱ χ hχ t u
    (Metric.isOpen_ball (x := (0 : Point d)) (ε := R / 2)).measurableSet.compl
    (fun x hx => hfar x hx)
  have hA1 : 2 / (c12 / (Rt + R ^ 2 / d)) ≤ K2 * Rt :=
    hαle.trans (mul_le_mul_of_nonneg_right hK2a hRt.le)
  have hA2 : 4 / 3 ≤ K2 * Rt := by
    have h1 : 4 * cp / 3 * Rt ≤ K2 * Rt := mul_le_mul_of_nonneg_right hK2b hRt.le
    nlinarith
  have hL1 : Real.log (1 / (5 / 31 : ℝ)) ≤ Real.log (31 / 5) := by norm_num
  have hL2 : Real.log (1 / (capZ ϱ χ d t u)⁻¹) ≤ Real.log (31 / 5) := by
    rw [one_div, inv_inv]
    exact Real.log_le_log hZ0 (hZ.2.trans (by norm_num))
  have hlog : 0 ≤ Real.log (31 / 5) := Real.log_nonneg (by norm_num)
  have hterm : 0 ≤ K2 * (2 * Real.pi * K) ^ 2 / 16 :=
    div_nonneg (mul_nonneg hK2pos.le (sq_nonneg _)) (by norm_num)
  have hdef : ∀ g : Point d → ℝ, ContDiff ℝ ∞ g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      (∃ G : ℝ, ∀ x, ‖gradient g x‖ ≤ G) →
      ent (capPi ϱ χ d t u) (fun x => g x ^ 2) ≤ K2 * Rt * energy (capPi ϱ χ d t u) g +
        (K2 * (2 * Real.pi * K) ^ 2 / 16 + Real.log (31 / 5)) *
          ∫ x, g x ^ 2 ∂(capPi ϱ χ d t u) := by
    rintro g hg ⟨C, hC⟩ ⟨G, hG⟩
    have h1 := defective_lsi (π := capPi ϱ χ d t u) hR (hloc R hR) hα
      (by norm_num : (0 : ℝ) < 5 / 31) hball (inv_pos.mpr hZ0) hres hK hA1 hA2 hL1 hL2 hg hC hG
    have h2 := defect_facts hd hK2pos.le (sq_nonneg (2 * Real.pi * K)) hRt hR2
    have hI : 0 ≤ ∫ x, g x ^ 2 ∂(capPi ϱ χ d t u) := integral_nonneg fun x => sq_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h2 hI
    linarith
  intro f hf hc
  have h := tight_lsi (add_nonneg hterm hlog) hdef hPI hf hc
  have hM : 0 < K2 + (K2 * (2 * Real.pi * K) ^ 2 / 16 + Real.log (31 / 5) + 5) / c13 :=
    add_pos_of_pos_of_nonneg hK2pos (div_nonneg (by linarith) hc13.le)
  have e0 : ∀ M : ℝ, M ≠ 0 → 2 / (2 / M / Rt) = M * Rt := fun M hMne => by
    have hRtne := hRt.ne'
    field_simp
  have e1 : (K2 + (K2 * (2 * Real.pi * K) ^ 2 / 16 + Real.log (31 / 5) + 5) / c13) * Rt =
      K2 * Rt + (K2 * (2 * Real.pi * K) ^ 2 / 16 + Real.log (31 / 5) + 5) / (c13 / Rt) := by
    have hRtne := hRt.ne'
    have hc13ne := hc13.ne'
    field_simp
  rw [e0 _ hM.ne', e1]
  exact h

end SampQueryLB.LSISampling.GlobalLSI

open SampQueryLB.LSISampling SampQueryLB.LSISampling.GlobalLSI

/-- **Theorem 10.** Every `π_u` of the hidden-cap family satisfies `LSI(c / R_t)`. -/
theorem solution (ϱ χ : ℝ → ℝ) (hϱ : IsMollifier ϱ) (hχ : IsRadialCutoff χ) :
    ∃ D : ℝ, 0 < D ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 4 ≤ t → ∀ d : ℕ, D * t ^ 4 ≤ (d : ℝ) →
      ∀ u : Point d, ‖u‖ = 1 →
        SatisfiesLSI (capPi ϱ χ d t u) (c / resistance d u t) := by
  obtain ⟨D5, hD5, cm, hcm, cp, hcp, h5⟩ := lemma_8_5
  obtain ⟨D6, hD6, h6⟩ := lemma_8_6 ϱ χ hϱ hχ
  obtain ⟨D12, hD12, c12, hc12, h12⟩ := lemma_8_12 ϱ χ hϱ hχ
  obtain ⟨D13, hD13, c13, hc13, h13⟩ := lemma_8_13 ϱ χ hϱ hχ
  obtain ⟨K, -, hK⟩ := exists_deriv_smoothTransition_bound
  have hK2pos : 0 < max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) :=
    lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hlog : 0 ≤ Real.log (31 / 5) := Real.log_nonneg (by norm_num)
  have hterm : 0 ≤ max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) * (2 * Real.pi * K) ^ 2 / 16 :=
    div_nonneg (mul_nonneg hK2pos.le (sq_nonneg _)) (by norm_num)
  have hM : 0 < max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) +
      (max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) * (2 * Real.pi * K) ^ 2 / 16 +
        Real.log (31 / 5) + 5) / c13 :=
    add_pos_of_pos_of_nonneg hK2pos (div_nonneg (by linarith) hc13.le)
  refine ⟨max (max D5 D6) (max (max D12 D13) 1), by positivity,
    2 / (max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) +
      (max (2 * (17 + 16 * cp) / c12) (4 * cp / 3) * (2 * Real.pi * K) ^ 2 / 16 +
        Real.log (31 / 5) + 5) / c13), div_pos (by norm_num) hM, ?_⟩
  intro t ht d hd u hu
  have ht4 : (0 : ℝ) ≤ t ^ 4 := by positivity
  have hD : ∀ D' : ℝ, D' ≤ max (max D5 D6) (max (max D12 D13) 1) → D' * t ^ 4 ≤ (d : ℝ) :=
    fun D' h => (mul_le_mul_of_nonneg_right h ht4).trans hd
  have hd5 := hD D5 ((le_max_left _ _).trans (le_max_left _ _))
  have hd6 := hD D6 ((le_max_right _ _).trans (le_max_left _ _))
  have hd12 := hD D12 ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hd13 := hD D13 ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hd1 : 1 ≤ d := by
    have h1 := hD 1 ((le_max_right _ _).trans (le_max_right _ _))
    have h2 : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ d := by linarith
    exact_mod_cast h3
  obtain ⟨-, -, -, htail, -⟩ := h5 t ht d hd5 u hu
  obtain ⟨hRt, hRt1⟩ := resistance_facts ht hcm hcp htail
  obtain ⟨hZ, hden, hle, -⟩ := (h6 t ht d hd6).2 u hu
  exact main_step ϱ χ hχ hd1 hcp hc12 hc13 hK hRt hRt1 hZ hden hle (h12 t ht d hd12 u hu)
    (h13 t ht d hd13 u hu)
