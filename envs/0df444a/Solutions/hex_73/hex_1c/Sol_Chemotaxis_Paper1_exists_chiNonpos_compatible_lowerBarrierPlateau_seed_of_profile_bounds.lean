-- Prove2me | solution 1 for Chemotaxis.Paper1.exists_chiNonpos_compatible_lowerBarrierPlateau_seed_of_profile_bounds
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:24:31.849617+00:00
-- url     : https://prove2.me/submissions/d4003acb-f8e2-4d3f-9320-2a87c3279b69

import Definitions.hex_d2.hex_6e.Def_Chemotaxis_Paper1_WaveLemma42Paper
import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
lemma kappa_eq_of_pos_lt_one_kappa_speed {κ c : ℝ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hc : c = κ + κ⁻¹) :
    kappa c = κ := by
  have hκ_ne : κ ≠ 0 := ne_of_gt hκ0
  have hinv_gt : κ < κ⁻¹ := by
    have hinv_gt_one : 1 < κ⁻¹ := (one_lt_inv₀ hκ0).2 hκ1
    linarith
  have hsqrt :
      Real.sqrt ((κ + κ⁻¹) ^ 2 - 4) = κ⁻¹ - κ := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hinv_gt.le)]
    congr 1
    field_simp [hκ_ne]
    ring
  rw [kappa, hc, hsqrt]
  field_simp [hκ_ne]
  ring
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem lowerBarrierXPlus_of_exp_choice
    {κ κtilde x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) :
    lowerBarrierXPlus κ κtilde
        (κ / κtilde * Real.exp ((κtilde - κ) * x)) = x := by
  have hκtilde : 0 < κtilde := by linarith
  unfold lowerBarrierXPlus
  have harg :
      κtilde * (κ / κtilde * Real.exp ((κtilde - κ) * x)) / κ =
        Real.exp ((κtilde - κ) * x) := by
    field_simp [ne_of_gt hκ, ne_of_gt hκtilde]
  rw [harg, Real.log_exp]
  field_simp [ne_of_gt hgap]
theorem lowerBarrierXPlus_mono_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    lowerBarrierXPlus κ κtilde D₁ ≤ lowerBarrierXPlus κ κtilde D₂ := by
  have hκtilde : 0 < κtilde := by linarith
  have harg₁ : 0 < κtilde * D₁ / κ := by positivity
  have hmul : κtilde * D₁ ≤ κtilde * D₂ :=
    mul_le_mul_of_nonneg_left hDle hκtilde.le
  have hargle : κtilde * D₁ / κ ≤ κtilde * D₂ / κ :=
    div_le_div_of_nonneg_right hmul hκ.le
  unfold lowerBarrierXPlus
  exact div_le_div_of_nonneg_right (Real.log_le_log harg₁ hargle) hgap.le
theorem lowerBarrierExpXPlus_antitone_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D₂) ≤
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D₁) := by
  apply Real.exp_le_exp.mpr
  have hx :=
    lowerBarrierXPlus_mono_D hκ hgap hD₁ hDle
  nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hx)]
theorem exists_D_gt_with_exp_xplus_le
    {κ κtilde M B : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hM : 0 < M) :
    ∃ D > B, Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M := by
  have hκtilde : 0 < κtilde := by linarith
  let x₀ : ℝ := max 0 (-(Real.log M) / κ)
  let Dneed : ℝ := κ / κtilde * Real.exp ((κtilde - κ) * x₀)
  let D : ℝ := max (B + 1) Dneed
  have hDneed_pos : 0 < Dneed := by
    dsimp [Dneed]
    positivity
  have hB_D : B < D := by
    have h : B < B + 1 := by linarith
    exact lt_of_lt_of_le h (le_max_left _ _)
  have hDneed_le_D : Dneed ≤ D := le_max_right _ _
  have hx₀_bound : Real.exp (-κ * x₀) ≤ M := by
    have hx₀_ge : -(Real.log M) / κ ≤ x₀ := le_max_right _ _
    have hmul : -κ * x₀ ≤ Real.log M := by
      rw [neg_mul]
      have hmul' := mul_le_mul_of_nonneg_left hx₀_ge hκ.le
      rw [mul_div_cancel₀ _ (ne_of_gt hκ)] at hmul'
      linarith
    calc
      Real.exp (-κ * x₀) ≤ Real.exp (Real.log M) :=
        Real.exp_le_exp.mpr hmul
      _ = M := Real.exp_log hM
  refine ⟨D, hB_D, ?_⟩
  calc
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤
        Real.exp (-κ * lowerBarrierXPlus κ κtilde Dneed) :=
      lowerBarrierExpXPlus_antitone_D hκ hgap hDneed_pos hDneed_le_D
    _ = Real.exp (-κ * x₀) := by
      rw [lowerBarrierXPlus_of_exp_choice hκ hgap]
    _ ≤ M := hx₀_bound
theorem lowerBarrierRaw_deriv_eq_zero_at_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    deriv (lowerBarrierRaw κ κtilde D) (lowerBarrierXPlus κ κtilde D) = 0 := by
  have hκtilde_pos : 0 < κtilde := by linarith
  have harg_pos : 0 < κtilde * D / κ := by positivity
  have hx :
      (κtilde - κ) * lowerBarrierXPlus κ κtilde D =
        Real.log (κtilde * D / κ) := by
    unfold lowerBarrierXPlus
    field_simp [ne_of_gt hgap]
  have hargexp :
      (κtilde * D / κ) *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = 1 := by
    have hexp :
        Real.exp
          (Real.log (κtilde * D / κ) +
            (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D)) =
          Real.exp 0 := by
      congr 1
      linarith
    simpa [Real.exp_add, Real.exp_log harg_pos] using hexp
  have hcrit :
      D * κtilde *
        Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) = κ := by
    have hκ_ne : κ ≠ 0 := ne_of_gt hκ
    field_simp [hκ_ne] at hargexp
    convert hargexp using 1
    ring_nf
  rw [lowerBarrierRaw_deriv]
  have hexp :
      Real.exp (-κtilde * lowerBarrierXPlus κ κtilde D) =
        Real.exp (-κ * lowerBarrierXPlus κ κtilde D) *
          Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  nlinarith [Real.exp_pos (-κ * lowerBarrierXPlus κ κtilde D)]
theorem lowerBarrierRaw_antitoneOn_Ici_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    AntitoneOn (lowerBarrierRaw κ κtilde D)
      (Set.Ici (lowerBarrierXPlus κ κtilde D)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn ?_ ?_
  · intro x _hx
    exact (lowerBarrierRaw_hasDerivAt κ κtilde D x).differentiableAt.differentiableWithinAt
  · intro x hx
    exact lowerBarrierRaw_deriv_nonpos_of_xplus_le hκ hgap hD
      (by
        have hx' : lowerBarrierXPlus κ κtilde D < x := by
          simpa using hx
        exact hx'.le)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- A right-tail asymptotic at rate `κ₁` gives an eventual pointwise
exponential error bound against the leading tail `exp (-κx)`. -/
theorem HasWaveRightTailAsymptotic.eventually_abs_sub_exp_le
    {c κ₁ : ℝ} {U : ℝ → ℝ}
    (h : HasWaveRightTailAsymptotic c κ₁ U) :
    ∀ᶠ x in atTop,
      |U x - Real.exp (-(kappa c) * x)| ≤ Real.exp (-κ₁ * x) := by
  have hball : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (0 : ℝ) :=
    Metric.ball_mem_nhds _ zero_lt_one
  filter_upwards [h.eventually hball] with x hx
  set e : ℝ := Real.exp (-(kappa c * x))
  set r : ℝ := U x / e - 1
  have he_pos : 0 < e := by
    dsimp [e]
    exact Real.exp_pos _
  have hxle :
      |Real.exp ((κ₁ - kappa c) * x) * r| ≤ (1 : ℝ) := by
    have hxlt :
        ‖Real.exp ((κ₁ - kappa c) * x) *
            (U x / Real.exp (-(kappa c * x)) - 1)‖ < (1 : ℝ) := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact le_of_lt (by simpa [Real.norm_eq_abs, e, r] using hxlt)
  have hprod : Real.exp ((κ₁ - kappa c) * x) * |r| ≤ (1 : ℝ) := by
    simpa [abs_mul, abs_of_nonneg (Real.exp_nonneg _)] using hxle
  have hr : |r| ≤ Real.exp (-(κ₁ - kappa c) * x) := by
    calc
      |r| =
          (Real.exp ((κ₁ - kappa c) * x))⁻¹ *
            (Real.exp ((κ₁ - kappa c) * x) * |r|) := by
            field_simp [Real.exp_ne_zero]
      _ ≤ (Real.exp ((κ₁ - kappa c) * x))⁻¹ * 1 := by
        exact mul_le_mul_of_nonneg_left hprod
          (inv_nonneg.mpr (Real.exp_nonneg _))
      _ = Real.exp (-(κ₁ - kappa c) * x) := by
        rw [← Real.exp_neg, mul_one]
        congr 1
        ring
  calc
    |U x - Real.exp (-(kappa c) * x)| = e * |r| := by
      have hsub : U x - e = e * r := by
        dsimp [r]
        field_simp [ne_of_gt he_pos]
      rw [show Real.exp (-(kappa c) * x) = e by
        dsimp [e]
        congr 1
        ring, hsub, abs_mul,
        abs_of_nonneg he_pos.le]
    _ ≤ e * Real.exp (-(κ₁ - kappa c) * x) :=
      mul_le_mul_of_nonneg_left hr he_pos.le
    _ = Real.exp (-κ₁ * x) := by
      dsimp [e]
      rw [← Real.exp_add]
      congr 1
      ring
end Chemotaxis.Paper1
end
end

section
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The height of the two-exponential lower barrier at its critical point is
the second scalar entry in `constantSubsolutionThreshold`. -/
theorem lowerBarrierRaw_xplus_eq_constantSubsolutionTail
    {κ κtilde D : ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) =
      (κ / (κtilde * D)) ^ (κ / (κtilde - κ)) *
        (1 - κ / κtilde) := by
  have hκtilde : 0 < κtilde := by linarith
  have hbase : 0 < κ / (κtilde * D) := by positivity
  have harg : 0 < κtilde * D / κ := by positivity
  have hinv : κtilde * D / κ = (κ / (κtilde * D))⁻¹ := by
    field_simp [ne_of_gt hκ, ne_of_gt hκtilde, ne_of_gt hD]
  have hX :
      lowerBarrierXPlus κ κtilde D =
        Real.log (κtilde * D / κ) / (κtilde - κ) := rfl
  have hgapX :
      Real.exp (-(κtilde - κ) * lowerBarrierXPlus κ κtilde D) =
        κ / (κtilde * D) := by
    rw [hX]
    have hexponent :
        -(κtilde - κ) *
            (Real.log (κtilde * D / κ) / (κtilde - κ)) =
          Real.log (κ / (κtilde * D)) := by
      rw [hinv, Real.log_inv]
      field_simp [ne_of_gt hgap]
    rw [hexponent, Real.exp_log hbase]
  have hκX :
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D) =
        (κ / (κtilde * D)) ^ (κ / (κtilde - κ)) := by
    rw [Real.rpow_def_of_pos hbase]
    rw [hX, hinv, Real.log_inv]
    congr 1
    field_simp [ne_of_gt hgap]
  rw [lowerBarrierRaw_eq_exp_mul, hκX]
  rw [hgapX]
  field_simp [ne_of_gt hκtilde, ne_of_gt hD]
/-- The patched barrier never exceeds its constant left-hand height. -/
theorem lowerBarrierPlateau_le_value_at_xplus
    {κ κtilde D x : ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    lowerBarrierPlateau κ κtilde D x ≤
      lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D) := by
  by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
  · rw [lowerBarrierPlateau_eq_const_of_le hx]
  · have hxgt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxgt]
    exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxgt.le) hxgt.le
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The sharp wave tail and a faster weighted-error envelope give a fixed
fraction of the leading exponential as an eventual lower bound. -/
theorem eventually_half_exp_le_of_wave_tail_and_weighted_envelope
    {c κ₁ eta C : ℝ} {w U : ℝ → ℝ}
    (hκ₁ : kappa c < κ₁) (heta : kappa c < eta)
    (henv : ∀ x, |w x - U x| ≤ C * Real.exp (-eta * x))
    (htail : HasWaveRightTailAsymptotic c κ₁ U) :
    ∀ᶠ x in atTop,
      (1 / 2 : ℝ) * Real.exp (-(kappa c) * x) ≤ w x := by
  have hgap₁ : 0 < κ₁ - kappa c := sub_pos.mpr hκ₁
  have hgapeta : 0 < eta - kappa c := sub_pos.mpr heta
  have hlin₁ : Tendsto (fun x : ℝ => -(κ₁ - kappa c) * x) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const hgap₁)
    exact h.congr' (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, id_eq]
      ring)
  have hlineta : Tendsto (fun x : ℝ => -(eta - kappa c) * x) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_mul_const hgapeta)
    exact h.congr' (Filter.Eventually.of_forall fun x => by
      simp only [Function.comp_apply, id_eq]
      ring)
  have hexp₁ : Tendsto
      (fun x : ℝ => Real.exp (-(κ₁ - kappa c) * x))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin₁
  have hexpeta : Tendsto
      (fun x : ℝ => C * Real.exp (-(eta - kappa c) * x))
      atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlineta)
  have hsmall₁ : ∀ᶠ x in atTop,
      Real.exp (-(κ₁ - kappa c) * x) < (1 / 4 : ℝ) :=
    (tendsto_order.1 hexp₁).2 _ (by norm_num)
  have hsmalleta : ∀ᶠ x in atTop,
      C * Real.exp (-(eta - kappa c) * x) < (1 / 4 : ℝ) :=
    (tendsto_order.1 hexpeta).2 _ (by norm_num)
  filter_upwards [htail.eventually_abs_sub_exp_le, hsmall₁, hsmalleta]
      with x htailx hsmall₁x hsmalletax
  have htailquarter :
      Real.exp (-κ₁ * x) ≤
        (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by
    calc
      Real.exp (-κ₁ * x) =
          Real.exp (-(kappa c) * x) *
            Real.exp (-(κ₁ - kappa c) * x) := by
              rw [← Real.exp_add]
              congr 1
              ring
      _ ≤ Real.exp (-(kappa c) * x) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsmall₁x) (Real.exp_nonneg _)
      _ = (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by ring
  have henvquarter :
      C * Real.exp (-eta * x) ≤
        (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by
    calc
      C * Real.exp (-eta * x) =
          C * (Real.exp (-(kappa c) * x) *
            Real.exp (-(eta - kappa c) * x)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      _ = Real.exp (-(kappa c) * x) *
            (C * Real.exp (-(eta - kappa c) * x)) := by ring
      _ ≤ Real.exp (-(kappa c) * x) * (1 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_of_lt hsmalletax) (Real.exp_nonneg _)
      _ = (1 / 4 : ℝ) * Real.exp (-(kappa c) * x) := by ring
  have hUlower :
      Real.exp (-(kappa c) * x) - Real.exp (-κ₁ * x) ≤ U x := by
    linarith [neg_le_of_abs_le htailx]
  have hwlower : U x - C * Real.exp (-eta * x) ≤ w x := by
    linarith [neg_le_of_abs_le (henv x)]
  linarith
/-- If the second exponent is below twice the leading exponent, the height
of the patched plateau is at most half of the leading exponential evaluated
at its splice point. -/
theorem lowerBarrierRaw_xplus_le_half_exp_of_lt_two
    {kappa kappaTilde D : ℝ}
    (hkappa : 0 < kappa) (hgap : 0 < kappaTilde - kappa)
    (hcap : kappaTilde < 2 * kappa) (hD : 0 < D) :
    lowerBarrierRaw kappa kappaTilde D
        (lowerBarrierXPlus kappa kappaTilde D) ≤
      (1 / 2 : ℝ) *
        Real.exp (-kappa * lowerBarrierXPlus kappa kappaTilde D) := by
  have hkappaTilde : 0 < kappaTilde := by linarith
  have hcrit := lowerBarrierRaw_deriv_eq_zero_at_xplus
    hkappa hgap hD
  rw [lowerBarrierRaw_deriv] at hcrit
  have hBpos :
      0 < D * Real.exp (-kappaTilde *
        lowerBarrierXPlus kappa kappaTilde D) := by positivity
  have hscale :
      kappaTilde *
          (D * Real.exp (-kappaTilde *
            lowerBarrierXPlus kappa kappaTilde D)) <
        2 * kappa *
          (D * Real.exp (-kappaTilde *
            lowerBarrierXPlus kappa kappaTilde D)) :=
    mul_lt_mul_of_pos_right hcap hBpos
  unfold lowerBarrierRaw
  nlinarith [Real.exp_pos (-kappa *
    lowerBarrierXPlus kappa kappaTilde D)]
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter Set Topology Real
open Chemotaxis

theorem solution
    (p : CMParams) (Bfun : ℝ → ℝ)
    {c Q κ κ₁ eta cap C : ℝ} {w U : ℝ → ℝ}
    (hκ : 0 < κ) (hκ_one : κ < 1)
    (hκ₁ : κ < κ₁) (heta : κ < eta) (hcap : κ < cap)
    (hQ : 1 ≤ Q)
    (hcapRange :
      cap ≤ min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1))
    (hc : c = κ + κ⁻¹) (hχ : p.χ ≤ 0)
    (hα_le : p.α ≤ p.m + p.γ - 1)
    (hwcont : Continuous w) (hwpos : ∀ x, 0 < w x)
    (hwleft : StrictlyPositiveAtLeft w)
    (hC : 0 ≤ C)
    (henv : ∀ x, |w x - U x| ≤ C * Real.exp (-eta * x))
    (htail : HasWaveRightTailAsymptotic c κ₁ U) :
    ∃ kappaTilde D : ℝ,
      κ < kappaTilde ∧
      kappaTilde < κ₁ ∧
      kappaTilde < eta ∧
      kappaTilde < cap ∧
      kappaTilde < 2 * κ ∧
      PaperLemma42ExactConditions p c κ kappaTilde Q ∧
      1 ≤ D ∧
      paperDMin p.χ Q κ kappaTilde p.m p.γ c < D ∧
      Bfun kappaTilde < D ∧
      (∀ x, lowerBarrierPlateau κ kappaTilde D x ≤
        constantSubsolutionThreshold p.χ κ kappaTilde D) ∧
      ∀ x, lowerBarrierPlateau κ kappaTilde D x ≤ w x := by
  have hkappaTop :
      κ < min κ₁ (min eta (min cap (2 * κ))) := by
    exact lt_min hκ₁ (lt_min heta (lt_min hcap (by linarith)))
  obtain ⟨kappaTilde, hkappaTilde, hkappaTildeTop⟩ :=
    exists_between hkappaTop
  have hkappaTildeκ₁ : kappaTilde < κ₁ :=
    hkappaTildeTop.trans_le (min_le_left _ _)
  have hkappaTildeEta : kappaTilde < eta :=
    hkappaTildeTop.trans_le
      ((min_le_right κ₁ _).trans (min_le_left _ _))
  have hkappaTildeCap : kappaTilde < cap :=
    hkappaTildeTop.trans_le
      ((min_le_right κ₁ _).trans
        ((min_le_right eta _).trans (min_le_left _ _)))
  have hkappaTildeTwo : kappaTilde < 2 * κ :=
    hkappaTildeTop.trans_le
      ((min_le_right κ₁ _).trans
        ((min_le_right eta _).trans
          ((min_le_right cap _).trans le_rfl)))
  have hkappaTildeRange :
      kappaTilde ≤
        min ((1 + p.α) * κ) (min (p.m * κ + 1 / 2) 1) :=
    hkappaTildeCap.le.trans hcapRange
  let hcond : PaperLemma42ExactConditions p c κ kappaTilde Q :=
    { hκ0 := hκ
      hκ1 := hκ_one
      hgap := hkappaTilde
      hrange := hkappaTildeRange
      hM := hQ
      hc := hc
      hχ := hχ
      hα_le := hα_le }
  have hkappa_eq : kappa c = κ :=
    kappa_eq_of_pos_lt_one_kappa_speed hκ hκ_one hc
  rcases hwleft with ⟨delta, hdelta, hdeltaEventually⟩
  obtain ⟨L, hL⟩ := eventually_atBot.1 hdeltaEventually
  have hhalfEventually : ∀ᶠ x in atTop,
      (1 / 2 : ℝ) * Real.exp (-κ * x) ≤ w x := by
    simpa [hkappa_eq] using
      (eventually_half_exp_le_of_wave_tail_and_weighted_envelope
        (c := c) (κ₁ := κ₁) (eta := eta) (C := C) (w := w) (U := U)
        (by simpa [hkappa_eq] using hκ₁)
        (by simpa [hkappa_eq] using heta) henv htail)
  have hrightEventually :=
    hhalfEventually.and htail.eventually_abs_sub_exp_le
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 hrightEventually
  let R : ℝ := max L (max 0 R₀)
  have hLR : L ≤ R := le_max_left _ _
  have hRzero : 0 ≤ R :=
    (le_max_left (0 : ℝ) R₀).trans (le_max_right L _)
  have hR₀R : R₀ ≤ R :=
    (le_max_right (0 : ℝ) R₀).trans (le_max_right L _)
  obtain ⟨middleFloor, hmiddleFloor, hmiddle⟩ :=
    isCompact_Icc.exists_forall_le' hwcont.continuousOn
      (fun x _hx => hwpos x)
  let smallHeight : ℝ := min delta
    (min middleFloor
      (min (Real.exp (-κ * R)) (1 / (1 + |p.χ|))))
  have hsmallHeight : 0 < smallHeight := by
    dsimp [smallHeight]
    exact lt_min hdelta
      (lt_min hmiddleFloor
        (lt_min (Real.exp_pos _) (by positivity)))
  let Dbase : ℝ := max 1
    (max (paperDMin p.χ Q κ kappaTilde p.m p.γ c)
      (max (Bfun kappaTilde) (1 + C)))
  obtain ⟨D, hDbase, hspliceSmall⟩ :=
    exists_D_gt_with_exp_xplus_le
      (B := Dbase) hκ (sub_pos.mpr hkappaTilde) hsmallHeight
  have hDone : 1 ≤ D :=
    (le_max_left 1 _).trans hDbase.le
  have hDmin :
      paperDMin p.χ Q κ kappaTilde p.m p.γ c < D :=
    lt_of_le_of_lt
      ((le_max_left
        (paperDMin p.χ Q κ kappaTilde p.m p.γ c)
          (max (Bfun kappaTilde) (1 + C))).trans
          (le_max_right 1 _))
      hDbase
  have hBfun : Bfun kappaTilde < D :=
    lt_of_le_of_lt
      ((le_max_left (Bfun kappaTilde) (1 + C)).trans
        ((le_max_right
          (paperDMin p.χ Q κ kappaTilde p.m p.γ c) _).trans
          (le_max_right 1 _)))
      hDbase
  have honeCD : 1 + C < D :=
    lt_of_le_of_lt
      ((le_max_right (Bfun kappaTilde) (1 + C)).trans
        ((le_max_right
          (paperDMin p.χ Q κ kappaTilde p.m p.γ c) _).trans
          (le_max_right 1 _)))
      hDbase
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one hDone
  let X : ℝ := lowerBarrierXPlus κ kappaTilde D
  have hspliceDelta : Real.exp (-κ * X) ≤ delta := by
    exact hspliceSmall.trans (min_le_left _ _)
  have hspliceMiddle : Real.exp (-κ * X) ≤ middleFloor := by
    exact hspliceSmall.trans
      ((min_le_right delta _).trans (min_le_left _ _))
  have hspliceR : Real.exp (-κ * X) ≤ Real.exp (-κ * R) := by
    exact hspliceSmall.trans
      ((min_le_right delta _).trans
        ((min_le_right middleFloor _).trans (min_le_left _ _)))
  have hspliceChi : Real.exp (-κ * X) ≤ 1 / (1 + |p.χ|) := by
    exact hspliceSmall.trans
      ((min_le_right delta _).trans
        ((min_le_right middleFloor _).trans (min_le_right _ _)))
  have hRX : R ≤ X := by
    have hlog := Real.exp_le_exp.mp hspliceR
    dsimp [X] at hlog ⊢
    nlinarith
  have hplateauSplice : ∀ x,
      lowerBarrierPlateau κ kappaTilde D x ≤ Real.exp (-κ * X) := by
    intro x
    dsimp [X]
    exact lowerBarrierPlateau_le_exp_xplus hκ.le hD.le x
  have hplateauHalf :
      lowerBarrierRaw κ kappaTilde D X ≤
        (1 / 2 : ℝ) * Real.exp (-κ * X) := by
    dsimp [X]
    exact lowerBarrierRaw_xplus_le_half_exp_of_lt_two
      hκ (sub_pos.mpr hkappaTilde) hkappaTildeTwo hD
  have hthreshold : ∀ x,
      lowerBarrierPlateau κ kappaTilde D x ≤
        constantSubsolutionThreshold p.χ κ kappaTilde D := by
    intro x
    unfold constantSubsolutionThreshold
    apply le_min
    · exact (hplateauSplice x).trans hspliceChi
    · rw [← lowerBarrierRaw_xplus_eq_constantSubsolutionTail
        hκ (sub_pos.mpr hkappaTilde) hD]
      exact lowerBarrierPlateau_le_value_at_xplus
        hκ (sub_pos.mpr hkappaTilde) hD
  refine ⟨kappaTilde, D, hkappaTilde, hkappaTildeκ₁,
    hkappaTildeEta, hkappaTildeCap, hkappaTildeTwo, hcond,
    hDone, hDmin, hBfun, hthreshold, ?_⟩
  intro x
  by_cases hxL : x ≤ L
  · exact (hplateauSplice x).trans (hspliceDelta.trans (hL x hxL))
  · have hLx : L ≤ x := le_of_not_ge hxL
    by_cases hxR : x ≤ R
    · exact (hplateauSplice x).trans
        (hspliceMiddle.trans (hmiddle x ⟨hLx, hxR⟩))
    · have hRx : R ≤ x := le_of_not_ge hxR
      have hright := hR₀ x (hR₀R.trans hRx)
      by_cases hxX : x ≤ X
      · have hplateauEq :
            lowerBarrierPlateau κ kappaTilde D x =
              lowerBarrierRaw κ kappaTilde D X := by
          dsimp [X] at hxX ⊢
          exact lowerBarrierPlateau_eq_const_of_le hxX
        have hexpMono : Real.exp (-κ * X) ≤ Real.exp (-κ * x) := by
          exact Real.exp_le_exp.mpr (by nlinarith)
        rw [hplateauEq]
        exact hplateauHalf.trans
          ((mul_le_mul_of_nonneg_left hexpMono (by norm_num)).trans hright.1)
      · have hXx : X < x := lt_of_not_ge hxX
        have hxzero : 0 ≤ x := hRzero.trans hRx
        have hexpκ₁ : Real.exp (-κ₁ * x) ≤
            Real.exp (-kappaTilde * x) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hkappaTildeκ₁, hxzero]
        have hexpEta : Real.exp (-eta * x) ≤
            Real.exp (-kappaTilde * x) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [hkappaTildeEta, hxzero]
        have herrors : Real.exp (-κ₁ * x) +
              C * Real.exp (-eta * x) ≤
            D * Real.exp (-kappaTilde * x) := by
          have hCexp := mul_le_mul_of_nonneg_left hexpEta hC
          have hcoef := mul_le_mul_of_nonneg_right
            (le_of_lt honeCD) (Real.exp_nonneg (-kappaTilde * x))
          nlinarith
        have hUlower : Real.exp (-κ * x) - Real.exp (-κ₁ * x) ≤ U x := by
          have htailx :
              |U x - Real.exp (-κ * x)| ≤
                Real.exp (-κ₁ * x) := by
            simpa [hkappa_eq] using hright.2
          linarith only [neg_le_of_abs_le htailx]
        have hwlower : U x - C * Real.exp (-eta * x) ≤ w x := by
          linarith [neg_le_of_abs_le (henv x)]
        rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hXx]
        unfold lowerBarrierRaw
        linarith
