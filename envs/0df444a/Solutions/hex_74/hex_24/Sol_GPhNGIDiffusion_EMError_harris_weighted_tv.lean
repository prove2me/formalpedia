-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.harris_weighted_tv
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:19:35.297864+00:00
-- url     : https://prove2.me/submissions/055a8d95-bc55-4da7-914c-3036a8638943

import Mathlib
import Definitions.hex_8b.hex_fa.Def_GPhNGIDiffusion_EMError_Distances

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HarrisX

variable {X : Type*} [MeasurableSpace X]

/-- integrability of a nonnegative function with finite lintegral, and the real bound -/
lemma int_of_lint (μ : Measure X) (W : X → ℝ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x) (B : ℝ)
    (hB : 0 ≤ B) (h : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ENNReal.ofReal B) :
    Integrable W μ ∧ ∫ y, W y ∂μ ≤ B := by
  have hfin : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞ := h.trans_lt ENNReal.ofReal_lt_top
  have hint : Integrable W μ := by
    refine ⟨hWm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)]
    exact hfin
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hW0) hWm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal hB h

/-- a minorized measure: `α ∫ f dν ≤ ∫ f dμ` for nonnegative `f` -/
lemma minor_int (μ ν : Measure X) (α : ℝ) (hα : 0 ≤ α)
    (hmin : ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ μ A)
    (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    α * ∫ x, f x ∂ν ≤ ∫ x, f x ∂μ := by
  have hle : ENNReal.ofReal α • ν ≤ μ := by
    rw [Measure.le_iff]; intro A hA; simpa using hmin A hA
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfν.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hfμ.aestronglyMeasurable]
  have h1 : ENNReal.ofReal α * ∫⁻ x, ENNReal.ofReal (f x) ∂ν ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hle le_rfl
  have hfin : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≠ ∞ := by
    have := hfμ.2
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)] at this
    exact this.ne
  calc α * (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal
      = (ENNReal.ofReal α * ∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα]
    _ ≤ _ := ENNReal.toReal_mono hfin h1

end HarrisX


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HarrisX

variable {X : Type*} [MeasurableSpace X]

section
variable {W : X → ℝ} (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
  {β : ℝ} (hβ : 0 ≤ β) {φ : X → ℝ} (hφm : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1 + β * W x)

include hφm hφ in
lemma phi_int (μ : Measure X) [IsFiniteMeasure μ] (hW : Integrable W μ) : Integrable φ μ :=
  Integrable.mono' ((integrable_const 1).add (hW.const_mul β)) hφm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hφ x)

include hWm hW0 hβ hφm hφ in
/-- `|P φ(x)| ≤ 1 + β (γ W(x) + K)` -/
lemma Q_bound (μ : Measure X) [IsProbabilityMeasure μ] (B : ℝ) (hB : 0 ≤ B)
    (hL : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ENNReal.ofReal B) :
    |∫ y, φ y ∂μ| ≤ 1 + β * B := by
  obtain ⟨hWi, hWb⟩ := int_of_lint μ W hWm hW0 B hB hL
  have hφi := phi_int hφm hφ μ hWi
  calc |∫ y, φ y ∂μ| ≤ ∫ y, |φ y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 + β * W y) ∂μ := integral_mono hφi.abs ((integrable_const 1).add
        (hWi.const_mul β)) hφ
    _ = 1 + β * ∫ y, W y ∂μ := by
        rw [integral_add (integrable_const 1) (hWi.const_mul β), integral_const, integral_const_mul]
        simp
    _ ≤ 1 + β * B := by gcongr

include hWm hW0 hβ hφm hφ in
/-- the minorized part: `|P φ(x) - α ν(φ)| ≤ 1 - α + β (γ W(x) + K)` -/
lemma Q_minor (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (α : ℝ)
    (hα : 0 < α) (hmin : ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ μ A) (B : ℝ) (hB : 0 ≤ B)
    (hL : ∫⁻ y, ENNReal.ofReal (W y) ∂μ ≤ ENNReal.ofReal B) :
    |∫ y, φ y ∂μ - α * ∫ y, φ y ∂ν| ≤ 1 - α + β * B := by
  obtain ⟨hWi, hWb⟩ := int_of_lint μ W hWm hW0 B hB hL
  -- integrability of `W` under `ν`
  have hle : ENNReal.ofReal α • ν ≤ μ := by
    rw [Measure.le_iff]; intro A hA; simpa using hmin A hA
  have hWν : Integrable W ν := by
    refine ⟨hWm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)]
    have h1 : ENNReal.ofReal α * ∫⁻ y, ENNReal.ofReal (W y) ∂ν ≤
        ∫⁻ y, ENNReal.ofReal (W y) ∂μ := by
      rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hle le_rfl
    have h2 : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞ := hL.trans_lt ENNReal.ofReal_lt_top
    have h3 := h1.trans_lt h2
    rw [ENNReal.mul_lt_top_iff] at h3
    rcases h3 with h3 | h3 | h3
    · exact h3.2
    · exact absurd h3 (by simpa using hα)
    · exact (lt_of_le_of_lt (le_of_eq h3) ENNReal.zero_lt_top).trans_le le_top |>.trans_eq rfl
        |> fun _ => by rw [h3]; exact ENNReal.zero_lt_top
  have hφμ := phi_int hφm hφ μ hWi
  have hφν := phi_int hφm hφ ν hWν
  have hgμ : Integrable (fun y => 1 + β * W y) μ := (integrable_const 1).add (hWi.const_mul β)
  have hgν : Integrable (fun y => 1 + β * W y) ν := (integrable_const 1).add (hWν.const_mul β)
  have m1 := minor_int μ ν α hα.le hmin (fun y => 1 + β * W y - φ y)
    (fun y => by have := hφ y; linarith [le_abs_self (φ y)]) (hgμ.sub hφμ) (hgν.sub hφν)
  have m2 := minor_int μ ν α hα.le hmin (fun y => 1 + β * W y + φ y)
    (fun y => by have := hφ y; linarith [neg_abs_le (φ y)]) (hgμ.add hφμ) (hgν.add hφν)
  rw [integral_sub hgμ hφμ, integral_sub hgν hφν] at m1
  rw [integral_add hgμ hφμ, integral_add hgν hφν] at m2
  have eμ : ∫ y, (1 + β * W y) ∂μ = 1 + β * ∫ y, W y ∂μ := by
    rw [integral_add (integrable_const 1) (hWi.const_mul β), integral_const, integral_const_mul]
    simp
  have eν : ∫ y, (1 + β * W y) ∂ν = 1 + β * ∫ y, W y ∂ν := by
    rw [integral_add (integrable_const 1) (hWν.const_mul β), integral_const, integral_const_mul]
    simp
  rw [eμ, eν] at m1 m2
  have hWν0 : 0 ≤ ∫ y, W y ∂ν := integral_nonneg hW0
  have : α * (β * ∫ y, W y ∂ν) ≥ 0 := mul_nonneg hα.le (mul_nonneg hβ hWν0)
  have hb : β * ∫ y, W y ∂μ ≤ β * B := mul_le_mul_of_nonneg_left hWb hβ
  rw [abs_le]
  constructor <;> nlinarith

end

end HarrisX


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HarrisX

variable {X : Type*} [MeasurableSpace X]

/-- Hairer–Mattingly constants -/
noncomputable def γ₀ (γ K R : ℝ) : ℝ := (1 + γ + 2 * K / R) / 2
noncomputable def βH (α K : ℝ) : ℝ := α / (2 * K)
noncomputable def αbar (α γ K R : ℝ) : ℝ :=
  max (1 - α / 2) ((2 + R * βH α K * γ₀ γ K R) / (2 + R * βH α K))

section
variable {γ K R α : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K) (hR : 2 * K / (1 - γ) < R)
  (hα : 0 < α) (hα1 : α ≤ 1)

include hγ1 hK hR in
lemma R_pos : 0 < R := lt_trans (div_pos (by linarith) (by linarith)) hR

include hγ1 hK hR in
lemma twoK_le : 2 * K / R < 1 - γ := by
  have hR0 := R_pos hγ1 hK hR
  rw [div_lt_iff₀ hR0]
  rw [div_lt_iff₀ (by linarith)] at hR
  linarith

include hγ1 hK hR in
lemma γ₀_lt : γ₀ γ K R < 1 := by unfold γ₀; linarith [twoK_le hγ1 hK hR]

include hγ1 hK hR in
lemma γ₀_gap : γ + 2 * K / R ≤ γ₀ γ K R := by unfold γ₀; linarith [twoK_le hγ1 hK hR]

include hK hα in
lemma βH_pos : 0 < βH α K := div_pos hα (by linarith)

include hγ0 hγ1 hK hR hα in
lemma αbar_lt : αbar α γ K R < 1 := by
  have hR0 := R_pos hγ1 hK hR
  have hb := βH_pos hK hα
  have h1 := γ₀_lt hγ1 hK hR
  refine max_lt (by linarith) ?_
  rw [div_lt_one (by positivity)]
  nlinarith [mul_pos hR0 hb]

include hγ0 hγ1 hK hR hα hα1 in
lemma αbar_pos : 0 < αbar α γ K R := lt_of_lt_of_le (by linarith) (le_max_left _ _)

include hγ0 hγ1 hK hR hα in
lemma γ_le_αbar : γ ≤ αbar α γ K R := by
  have hR0 := R_pos hγ1 hK hR
  have hb := βH_pos hK hα
  have h1 := γ₀_gap hγ1 hK hR
  have h2 : 0 ≤ 2 * K / R := by positivity
  refine le_trans ?_ (le_max_right _ _)
  rw [le_div_iff₀ (by positivity)]
  have h3 := γ₀_lt hγ1 hK hR
  nlinarith [mul_pos hR0 hb]

include hγ0 hγ1 hK hR hα in
/-- the key pointwise estimate: `P φ` is `αbar`-Lipschitz for the weighted metric -/
theorem Q_lip (Q : X → Measure X) [∀ x, IsProbabilityMeasure (Q x)]
    (W : X → ℝ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (hLyap : ∀ x, ∫⁻ y, ENNReal.ofReal (W y) ∂Q x ≤ ENNReal.ofReal (γ * W x + K))
    (ν : Measure X) [IsProbabilityMeasure ν]
    (hmin : ∀ x, W x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ Q x A)
    (φ : X → ℝ) (hφm : Measurable φ) (hφ : ∀ x, |φ x| ≤ 1 + βH α K * W x) (x y : X) :
    |∫ z, φ z ∂Q x - ∫ z, φ z ∂Q y| ≤
      αbar α γ K R * (2 + βH α K * W x + βH α K * W y) := by
  have hR0 := R_pos hγ1 hK hR
  have hb := βH_pos hK hα
  set β := βH α K with hβdef
  have hBx : 0 ≤ γ * W x + K := by have := hW0 x; positivity
  have hBy : 0 ≤ γ * W y + K := by have := hW0 y; positivity
  have hWx := hW0 x
  have hWy := hW0 y
  have hab1 : 1 - α / 2 ≤ αbar α γ K R := le_max_left _ _
  have hab2 : (2 + R * β * γ₀ γ K R) / (2 + R * β) ≤ αbar α γ K R := le_max_right _ _
  have hγab := γ_le_αbar hγ0 hγ1 hK hR hα
  have h2K : β * (2 * K) = α := by rw [hβdef, βH]; field_simp
  by_cases hfar : R ≤ W x + W y
  · -- far case: Lyapunov alone
    have h1 := Q_bound hWm hW0 hb.le hφm hφ (Q x) _ hBx (hLyap x)
    have h2 := Q_bound hWm hW0 hb.le hφm hφ (Q y) _ hBy (hLyap y)
    have hsum : |∫ z, φ z ∂Q x - ∫ z, φ z ∂Q y| ≤ 2 + β * γ₀ γ K R * (W x + W y) := by
      have hg := γ₀_gap hγ1 hK hR
      have : 2 * K ≤ (γ₀ γ K R - γ) * (W x + W y) := by
        have h3 : 2 * K = 2 * K / R * R := by field_simp
        have h5 : 2 * K / R * R ≤ 2 * K / R * (W x + W y) :=
          mul_le_mul_of_nonneg_left hfar (by positivity)
        have h6 : 2 * K / R * (W x + W y) ≤ (γ₀ γ K R - γ) * (W x + W y) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      calc |∫ z, φ z ∂Q x - ∫ z, φ z ∂Q y|
          ≤ |∫ z, φ z ∂Q x| + |∫ z, φ z ∂Q y| := abs_sub _ _
        _ ≤ (1 + β * (γ * W x + K)) + (1 + β * (γ * W y + K)) := add_le_add h1 h2
        _ = 2 + β * (γ * (W x + W y) + 2 * K) := by ring
        _ ≤ 2 + β * (γ * (W x + W y) + (γ₀ γ K R - γ) * (W x + W y)) := by gcongr
        _ = 2 + β * γ₀ γ K R * (W x + W y) := by ring
    refine hsum.trans ?_
    have key : 2 + β * γ₀ γ K R * (W x + W y) ≤
        (2 + R * β * γ₀ γ K R) / (2 + R * β) * (2 + β * (W x + W y)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h1 := γ₀_lt hγ1 hK hR
      have : 0 ≤ β * (1 - γ₀ γ K R) * (W x + W y - R) :=
        mul_nonneg (mul_nonneg hb.le (by linarith)) (by linarith)
      nlinarith
    calc 2 + β * γ₀ γ K R * (W x + W y)
        ≤ (2 + R * β * γ₀ γ K R) / (2 + R * β) * (2 + β * (W x + W y)) := key
      _ ≤ αbar α γ K R * (2 + β * (W x + W y)) := by gcongr
      _ = αbar α γ K R * (2 + β * W x + β * W y) := by ring
  · -- near case: minorization
    push Not at hfar
    have hx : W x ≤ R := by linarith
    have hy : W y ≤ R := by linarith
    have h1 := Q_minor hWm hW0 hb.le hφm hφ (Q x) ν α hα (hmin x hx) _ hBx (hLyap x)
    have h2 := Q_minor hWm hW0 hb.le hφm hφ (Q y) ν α hα (hmin y hy) _ hBy (hLyap y)
    have : |∫ z, φ z ∂Q x - ∫ z, φ z ∂Q y| ≤ 2 * (1 - α / 2) + γ * (β * (W x + W y)) := by
      calc |∫ z, φ z ∂Q x - ∫ z, φ z ∂Q y|
          = |(∫ z, φ z ∂Q x - α * ∫ z, φ z ∂ν) - (∫ z, φ z ∂Q y - α * ∫ z, φ z ∂ν)| := by
            congr 1; ring
        _ ≤ |∫ z, φ z ∂Q x - α * ∫ z, φ z ∂ν| + |∫ z, φ z ∂Q y - α * ∫ z, φ z ∂ν| := abs_sub _ _
        _ ≤ (1 - α + β * (γ * W x + K)) + (1 - α + β * (γ * W y + K)) := add_le_add h1 h2
        _ = 2 * (1 - α) + β * (2 * K) + γ * (β * (W x + W y)) := by ring
        _ = 2 * (1 - α / 2) + γ * (β * (W x + W y)) := by rw [h2K]; ring
    refine this.trans ?_
    have hβW : 0 ≤ β * (W x + W y) := by positivity
    nlinarith
end

end HarrisX


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace HarrisX

variable {X : Type*} [MeasurableSpace X]

lemma lint_one_add (μ : Measure X) [IsFiniteMeasure μ] (W : X → ℝ) (hW0 : ∀ x, 0 ≤ W x) (β : ℝ)
    (hβ : 0 ≤ β) (h : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞) :
    ∫⁻ y, ENNReal.ofReal (1 + β * W y) ∂μ < ∞ := by
  have hle : ∀ y, ENNReal.ofReal (1 + β * W y) ≤ 1 + ENNReal.ofReal β * ENNReal.ofReal (W y) := by
    intro y
    rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hβ (hW0 y)), ENNReal.ofReal_one,
      ENNReal.ofReal_mul hβ]
  calc ∫⁻ y, ENNReal.ofReal (1 + β * W y) ∂μ
      ≤ ∫⁻ y, (1 + ENNReal.ofReal β * ENNReal.ofReal (W y)) ∂μ := lintegral_mono hle
    _ ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂μ + ∫⁻ y, ENNReal.ofReal β * ENNReal.ofReal (W y) ∂μ :=
        le_of_eq (lintegral_add_left measurable_const _)
    _ < ∞ := by
        rw [lintegral_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact ENNReal.add_lt_top.2 ⟨by simp, ENNReal.mul_lt_top
          ENNReal.ofReal_lt_top h⟩

lemma int_of_lint_lt (μ : Measure X) (W : X → ℝ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (h : ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞) : Integrable W μ := by
  refine ⟨hWm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hW0)]
  exact h

end HarrisX

open HarrisX in
theorem solution {d : ℕ}
    (Q : EthierKurtz.SDEState d → Measure (EthierKurtz.SDEState d)) (hQm : Measurable Q)
    (hQp : ∀ x, IsProbabilityMeasure (Q x))
    (W : EthierKurtz.SDEState d → ℝ) (hWm : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hLyap : ∀ x, ∫⁻ y, ENNReal.ofReal (W y) ∂(Q x) ≤ ENNReal.ofReal (γ * W x + K))
    (R : ℝ) (hR : 2 * K / (1 - γ) < R) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1)
    (ν : Measure (EthierKurtz.SDEState d)) (hν : IsProbabilityMeasure ν)
    (hmin : ∀ x, W x ≤ R → ∀ A, MeasurableSet A → ENNReal.ofReal α * ν A ≤ Q x A) :
    ∃ β ab : ℝ, 0 < β ∧ 0 < ab ∧ ab < 1 ∧
      ∀ μ₁ μ₂ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ₁ →
        IsProbabilityMeasure μ₂ →
        ∫⁻ y, ENNReal.ofReal (W y) ∂μ₁ < ∞ → ∫⁻ y, ENNReal.ofReal (W y) ∂μ₂ < ∞ →
        GPhNGIDiffusion.EMError.tvNormWeighted (fun y => β * W y) (μ₁.bind Q) (μ₂.bind Q) ≤
          ENNReal.ofReal ab *
            GPhNGIDiffusion.EMError.tvNormWeighted (fun y => β * W y) μ₁ μ₂ := by
  set β := βH α K with hβdef
  set ab := αbar α γ K R with habdef
  have hb := βH_pos hK hα
  have hab0 := αbar_pos hγ0 hγ1 hK hR hα hα1
  refine ⟨β, ab, hb, hab0, αbar_lt hγ0 hγ1 hK hR hα, ?_⟩
  intro μ₁ μ₂ h₁ h₂ hf₁ hf₂
  let κ : Kernel (EthierKurtz.SDEState d) (EthierKurtz.SDEState d) := ⟨Q, hQm⟩
  haveI : IsMarkovKernel κ := ⟨hQp⟩
  have hκ : ∀ x, κ x = Q x := fun _ => rfl
  -- moments of the pushed measures
  have hbind : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ →
      ∫⁻ y, ENNReal.ofReal (W y) ∂μ < ∞ →
      IsProbabilityMeasure (μ.bind Q) ∧ ∫⁻ y, ENNReal.ofReal (W y) ∂(μ.bind Q) < ∞ := by
    intro μ hμ hfμ
    have e : μ.bind Q = (κ ∘ₘ μ) := rfl
    refine ⟨by rw [e]; infer_instance, ?_⟩
    rw [Measure.lintegral_bind hQm.aemeasurable (f := fun y => ENNReal.ofReal (W y))
      (ENNReal.measurable_ofReal.comp hWm).aemeasurable]
    calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal (W y) ∂Q x ∂μ
        ≤ ∫⁻ x, ENNReal.ofReal (γ * W x + K) ∂μ := lintegral_mono hLyap
      _ ≤ ∫⁻ x, (ENNReal.ofReal γ * ENNReal.ofReal (W x) + ENNReal.ofReal K) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_add (mul_nonneg hγ0 (hW0 x)) hK.le, ENNReal.ofReal_mul hγ0]
      _ < ∞ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const]
          exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfμ,
            by simp⟩
  obtain ⟨hp₁, hg₁⟩ := hbind μ₁ h₁ hf₁
  obtain ⟨hp₂, hg₂⟩ := hbind μ₂ h₂ hf₂
  unfold GPhNGIDiffusion.EMError.tvNormWeighted
  rw [if_pos ⟨lint_one_add _ W hW0 β hb.le hg₁, lint_one_add _ W hW0 β hb.le hg₂⟩,
    if_pos ⟨lint_one_add _ W hW0 β hb.le hf₁, lint_one_add _ W hW0 β hb.le hf₂⟩]
  refine iSup₂_le fun φ ⟨hφm, hφ⟩ => ?_
  set f : EthierKurtz.SDEState d → ℝ := fun x => ∫ y, φ y ∂Q x with hfdef
  have hfm : Measurable f := (hφm.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hlip : ∀ x y, |f x - f y| ≤ ab * (2 + β * W x + β * W y) := fun x y =>
    Q_lip hγ0 hγ1 hK hR hα Q W hWm hW0 hLyap ν hmin φ hφm hφ x y
  -- the centring constant
  set S : Set ℝ := Set.range fun x => f x - ab * (1 + β * W x) with hSdef
  have hSb : BddAbove S := by
    refine ⟨f 0 + ab * (1 + β * W 0), ?_⟩
    rintro _ ⟨x, rfl⟩
    have := hlip x 0
    rw [abs_le] at this
    nlinarith [this.2]
  set c := sSup S with hcdef
  have hc1 : ∀ x, f x - ab * (1 + β * W x) ≤ c := fun x => le_csSup hSb ⟨x, rfl⟩
  have hc2 : ∀ y, c ≤ f y + ab * (1 + β * W y) := by
    intro y
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨x, rfl⟩
    have := hlip x y
    rw [abs_le] at this
    nlinarith [this.2]
  set ψ : EthierKurtz.SDEState d → ℝ := fun x => (f x - c) / ab with hψdef
  have hψm : Measurable ψ := (hfm.sub measurable_const).div_const _
  have hψ : ∀ x, |ψ x| ≤ 1 + β * W x := by
    intro x
    rw [hψdef, abs_div, abs_of_pos hab0, div_le_iff₀ hab0, abs_le]
    constructor <;> nlinarith [hc1 x, hc2 x]
  -- integrability and the change of variables through `bind`
  have hW₁ := int_of_lint_lt μ₁ W hWm hW0 hf₁
  have hW₂ := int_of_lint_lt μ₂ W hWm hW0 hf₂
  have hψ₁ := phi_int hψm hψ μ₁ hW₁
  have hψ₂ := phi_int hψm hψ μ₂ hW₂
  have hbindint : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ →
      ∫⁻ y, ENNReal.ofReal (W y) ∂(μ.bind Q) < ∞ →
      ∫ y, φ y ∂(μ.bind Q) = ∫ x, f x ∂μ := by
    intro μ hμ hgμ
    haveI : IsProbabilityMeasure (μ.bind Q) := by
      have e : μ.bind Q = (κ ∘ₘ μ) := rfl
      rw [e]; infer_instance
    have hφi := phi_int hφm hφ (μ.bind Q) (int_of_lint_lt _ W hWm hW0 hgμ)
    have e : μ.bind Q = (κ ∘ₖ Kernel.const Unit μ) () := by
      rw [Kernel.comp_apply, Kernel.const_apply]; rfl
    rw [e] at hφi ⊢
    rw [Kernel.integral_comp hφi, Kernel.const_apply]
    rfl
  rw [hbindint μ₁ h₁ hg₁, hbindint μ₂ h₂ hg₂]
  have hfψ : ∀ x, f x = ab * ψ x + c := by
    intro x; simp only [hψdef]; rw [mul_div_cancel₀ _ hab0.ne']; ring
  have hi : ∀ μ : Measure (EthierKurtz.SDEState d), IsProbabilityMeasure μ → Integrable ψ μ →
      ∫ x, f x ∂μ = ab * ∫ x, ψ x ∂μ + c := by
    intro μ hμ hψμ
    simp_rw [hfψ]
    rw [integral_add (hψμ.const_mul ab) (integrable_const c), integral_const_mul, integral_const]
    simp
  rw [hi μ₁ h₁ hψ₁, hi μ₂ h₂ hψ₂]
  have e2 : ab * ∫ x, ψ x ∂μ₁ + c - (ab * ∫ x, ψ x ∂μ₂ + c) =
      ab * (∫ x, ψ x ∂μ₁ - ∫ x, ψ x ∂μ₂) := by ring
  rw [e2, abs_mul, abs_of_pos hab0, ENNReal.ofReal_mul hab0.le]
  gcongr
  exact le_iSup₂ (f := fun (ϕ : EthierKurtz.SDEState d → ℝ)
    (_ : Measurable ϕ ∧ ∀ x, |ϕ x| ≤ 1 + β * W x) =>
      ENNReal.ofReal |∫ x, ϕ x ∂μ₁ - ∫ x, ϕ x ∂μ₂|) ψ ⟨hψm, hψ⟩
