-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomain_minimal2_signal_energy_exponential_decay
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:31.318337+00:00
-- url     : https://prove2.me/submissions/e13bdacb-eae0-49c7-8cf5-e86ca68988fa

import Definitions.hex_27.hex_4b.Def_Chemotaxis_PDE_Interval_MoserDxJointContinuity
import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_ed.hex_93.Def_Chemotaxis_Paper3_EventualGlobalStability
import Definitions.hex_f9.hex_14.Def_Chemotaxis_Paper3_IntervalDomainLinearizationAtUnitExponent
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
import Mathlib
import Theorems.hex_47.hex_99.Thm_Chemotaxis_Paper3_intervalDomain_minimal_signal_pairing_slope_eq_twice

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set intervalIntegral
open scoped ENNReal Interval
noncomputable section
namespace Chemotaxis.Poincare
/-- If `g` is continuous on `[0, L]` and `∫₀ᴸ g = 0`, then `g` has a root in `[0, L]`.
This follows from the intermediate value theorem: if `g` were always positive (or always
negative), the integral would be strictly positive (resp. negative). -/
theorem continuous_zero_integral_has_root
    {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 L))
    (hg_int : ∫ x in (0 : ℝ)..L, g x = 0) :
    ∃ x₀ ∈ Icc (0 : ℝ) L, g x₀ = 0 := by
  -- g attains its min and max on [0, L]
  have hne : (Icc (0 : ℝ) L).Nonempty := ⟨0, left_mem_Icc.mpr hL.le⟩
  obtain ⟨xmin, hxmin, hmin⟩ := IsCompact.exists_isMinOn isCompact_Icc hne hg_cont
  obtain ⟨xmax, hxmax, hmax⟩ := IsCompact.exists_isMaxOn isCompact_Icc hne hg_cont
  -- The min value is ≤ 0 and max value is ≥ 0 (from ∫g = 0)
  have hmin_le : g xmin ≤ 0 := by
    by_contra hc
    push Not at hc
    have hpos : ∀ x ∈ Ioc (0 : ℝ) L, 0 ≤ g x := by
      intro x hx
      exact le_of_lt (lt_of_lt_of_le hc (hmin (Ioc_subset_Icc_self hx)))
    have : 0 < ∫ x in (0 : ℝ)..L, g x :=
      integral_pos hL hg_cont hpos ⟨xmin, hxmin, hc⟩
    linarith
  have hmax_ge : 0 ≤ g xmax := by
    by_contra hc
    push Not at hc
    -- g xmax < 0, and g x ≤ g xmax for all x ∈ [0,L], so g x < 0 everywhere
    have hneg : ∀ x ∈ Ioc (0 : ℝ) L, 0 ≤ -g x := by
      intro x hx
      have h1 : g x ≤ g xmax := hmax (Ioc_subset_Icc_self hx)
      linarith
    have hng : 0 < ∫ x in (0 : ℝ)..L, -g x :=
      integral_pos hL hg_cont.neg hneg ⟨xmax, hxmax, neg_pos.mpr hc⟩
    have heq : ∫ x in (0 : ℝ)..L, -g x = -(∫ x in (0 : ℝ)..L, g x) :=
      intervalIntegral.integral_neg
    linarith
  -- By IVT, g has a root between xmin and xmax (or at one of them)
  rcases eq_or_lt_of_le hmin_le with heq | hlt
  · exact ⟨xmin, hxmin, heq⟩
  -- g xmin < 0
  rcases eq_or_lt_of_le hmax_ge with heq | hlt2
  · exact ⟨xmax, hxmax, heq.symm⟩
  -- g xmin < 0 < g xmax, use IVT
  rcases le_or_gt xmin xmax with hle | hgt
  · have hIcc_sub : Icc xmin xmax ⊆ Icc 0 L :=
      Icc_subset_Icc hxmin.1 hxmax.2
    have hcont_sub : ContinuousOn g (Icc xmin xmax) :=
      hg_cont.mono hIcc_sub
    have := intermediate_value_Icc hle hcont_sub
    have hmem : (0 : ℝ) ∈ Icc (g xmin) (g xmax) :=
      ⟨hlt.le, hlt2.le⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := this hmem
    exact ⟨x₀, hIcc_sub hx₀_mem, hx₀_eq⟩
  · have hIcc_sub : Icc xmax xmin ⊆ Icc 0 L :=
      Icc_subset_Icc hxmax.1 hxmin.2
    have hcont_sub : ContinuousOn g (Icc xmax xmin) :=
      hg_cont.mono hIcc_sub
    have := intermediate_value_Icc' hgt.le hcont_sub
    have hmem : (0 : ℝ) ∈ Icc (g xmin) (g xmax) :=
      ⟨hlt.le, hlt2.le⟩
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := this hmem
    exact ⟨x₀, hIcc_sub hx₀_mem, hx₀_eq⟩
/-- Cauchy–Schwarz for interval integrals:
  `(∫₀ᴸ |h|)² ≤ L · ∫₀ᴸ h²` -/
theorem integral_abs_sq_le_length_mul_integral_sq
    {L : ℝ} (hL : 0 < L)
    {h : ℝ → ℝ}
    (hh_int : IntervalIntegrable h volume 0 L)
    (hh_sq_int : IntervalIntegrable (fun x => h x ^ 2) volume 0 L) :
    (∫ x in (0 : ℝ)..L, |h x|) ^ 2 ≤ L * ∫ x in (0 : ℝ)..L, h x ^ 2 := by
  set A := ∫ x in (0 : ℝ)..L, |h x|
  set B := ∫ x in (0 : ℝ)..L, h x ^ 2
  -- Key identity: |h x|² = h x²
  have habs_sq : ∀ x, |h x| ^ 2 = h x ^ 2 := fun x => sq_abs (h x)
  -- The integrand |h|² is integrable
  have habs_sq_int : IntervalIntegrable (fun x => |h x| ^ 2) volume 0 L :=
    hh_sq_int.congr_ae ((ae_restrict_mem measurableSet_uIoc).mono
      fun x _ => (habs_sq x).symm)
  -- For any t, ∫(t - |h|)² ≥ 0
  have hkey : ∀ t : ℝ, 0 ≤ t ^ 2 * L - 2 * t * A + B := by
    intro t
    -- The quadratic integrand (t - |h x|)² is nonneg
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..L, (t - |h x|) ^ 2 := by
      apply integral_nonneg_of_forall hL.le
      intro x; exact sq_nonneg _
    -- Expand the integral
    have h_eq : ∫ x in (0 : ℝ)..L, (t - |h x|) ^ 2 =
        t ^ 2 * L - 2 * t * A + B := by
      -- Rewrite integrand as sum
      have h_rw : (fun x => (t - |h x|) ^ 2) = (fun x => t ^ 2 - 2 * t * |h x| + |h x| ^ 2) :=
        funext fun x => by ring
      rw [h_rw]
      -- Split the integral
      have h_int1 : IntervalIntegrable (fun _ => t ^ 2) volume 0 L :=
        intervalIntegrable_const
      have h_int2 : IntervalIntegrable (fun x => 2 * t * |h x|) volume 0 L :=
        (hh_int.norm).const_mul (2 * t)
      rw [show (fun x => t ^ 2 - 2 * t * |h x| + |h x| ^ 2) =
        (fun x => (t ^ 2 - 2 * t * |h x|) + |h x| ^ 2) from funext fun x => by ring]
      rw [integral_add (h_int1.sub h_int2) habs_sq_int]
      rw [integral_sub h_int1 h_int2]
      rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [sub_zero, smul_eq_mul]
      -- Now we have: t² * L - 2t * ∫|h| + ∫|h|²
      -- and ∫|h|² = ∫h² = B
      have : ∫ x in (0 : ℝ)..L, |h x| ^ 2 = B := by
        congr 1; ext x; exact habs_sq x
      rw [this]
      ring
    linarith
  -- Substitute t = A / L
  have hspec := hkey (A / L)
  have hsimp : (A / L) ^ 2 * L - 2 * (A / L) * A + B = B - A ^ 2 / L := by
    field_simp
    ring
  rw [hsimp] at hspec
  -- hspec : 0 ≤ B - A² / L, so A² / L ≤ B, so A² ≤ L * B
  rw [sub_nonneg, div_le_iff₀ hL] at hspec
  linarith
/-- **Poincaré inequality on [0, L]**.  For `f` continuously differentiable on `[0, L]`,
  with mean `f̄ = (1/L) ∫₀ᴸ f`, we have
  `∫₀ᴸ (f - f̄)² ≤ L² · ∫₀ᴸ (f')²`. -/
theorem poincare_interval
    {L : ℝ} (hL : 0 < L)
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 L))
    (hf_deriv : ∀ x ∈ Icc 0 L, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 L)
    (hf'_sq_int : IntervalIntegrable (fun x => f' x ^ 2) volume 0 L) :
    let fbar := (1 / L) * ∫ x in (0 : ℝ)..L, f x
    ∫ x in (0 : ℝ)..L, (f x - fbar) ^ 2 ≤
      L ^ 2 * ∫ x in (0 : ℝ)..L, f' x ^ 2 := by
  intro fbar
  -- Step 1: let g x = f x - fbar; then g' = f' and ∫g = 0
  set g : ℝ → ℝ := fun x => f x - fbar with hg_def
  have hg_cont : ContinuousOn g (Icc 0 L) :=
    hf_cont.sub continuousOn_const
  have hg_deriv : ∀ x ∈ Icc 0 L, HasDerivAt g (f' x) x := by
    intro x hx
    have h := (hf_deriv x hx).sub (hasDerivAt_const x fbar)
    simp only [sub_zero] at h
    exact h
  have hg_int_zero : ∫ x in (0 : ℝ)..L, g x = 0 := by
    simp only [g]
    rw [integral_sub (hf_cont.intervalIntegrable_of_Icc hL.le) intervalIntegrable_const]
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, fbar]
    field_simp
    ring
  -- Step 2: find x₀ with g(x₀) = 0
  obtain ⟨x₀, hx₀, hgx₀⟩ := continuous_zero_integral_has_root hL hg_cont hg_int_zero
  -- Step 3: pointwise bound |g(x)| ≤ ∫₀ᴸ |f'|
  have hpointwise : ∀ x ∈ Icc (0 : ℝ) L, g x ^ 2 ≤ L * ∫ s in (0 : ℝ)..L, f' s ^ 2 := by
    intro x hx
    -- FTC: g(x) = g(x₀) + ∫_{x₀}^x f'(s) ds = ∫_{x₀}^x f'(s) ds
    have huIcc_sub : uIcc x₀ x ⊆ Icc 0 L := uIcc_subset_Icc hx₀ hx
    have hftc : g x = ∫ s in x₀..x, f' s := by
      have := integral_eq_sub_of_hasDerivAt
        (fun s hs => hg_deriv s (huIcc_sub hs))
        (hf'_int.mono (uIcc_subset_uIcc
          (Icc_subset_uIcc hx₀) (Icc_subset_uIcc hx)) le_rfl)
      rw [this, hgx₀, sub_zero]
    -- |g(x)| = |∫_{x₀}^x f'| ≤ ∫₀ᴸ |f'|
    have habs_bound : |g x| ≤ ∫ s in (0 : ℝ)..L, |f' s| := by
      rw [hftc]
      rcases le_or_gt x₀ x with hle | hgt
      · calc |∫ s in x₀..x, f' s|
            ≤ ∫ s in x₀..x, |f' s| := abs_integral_le_integral_abs hle
          _ ≤ ∫ s in (0 : ℝ)..L, |f' s| :=
              integral_mono_interval hx₀.1 hle hx.2
                (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                hf'_int.norm
      · rw [integral_symm, abs_neg]
        calc |∫ s in x..x₀, f' s|
            ≤ ∫ s in x..x₀, |f' s| := abs_integral_le_integral_abs hgt.le
          _ ≤ ∫ s in (0 : ℝ)..L, |f' s| :=
              integral_mono_interval hx.1 hgt.le hx₀.2
                (Filter.Eventually.of_forall fun _ => abs_nonneg _)
                hf'_int.norm
    -- g(x)² = |g(x)|² ≤ (∫|f'|)² ≤ L · ∫f'² (by Cauchy-Schwarz)
    have hCS := integral_abs_sq_le_length_mul_integral_sq hL hf'_int hf'_sq_int
    calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ s in (0 : ℝ)..L, |f' s|) ^ 2 := by
          apply sq_le_sq'
          · linarith [abs_nonneg (g x)]
          · exact habs_bound
      _ ≤ L * ∫ s in (0 : ℝ)..L, f' s ^ 2 := hCS
  -- Step 4: integrate the pointwise bound
  -- ∫g² ≤ ∫(L · ∫f'²) = L · ∫f'² · L = L² · ∫f'²
  have hg_sq_int : IntervalIntegrable (fun x => g x ^ 2) volume 0 L :=
    (hg_cont.pow 2).intervalIntegrable_of_Icc hL.le
  calc ∫ x in (0 : ℝ)..L, g x ^ 2
      ≤ ∫ _x in (0 : ℝ)..L, L * ∫ s in (0 : ℝ)..L, f' s ^ 2 := by
        apply integral_mono_on hL.le hg_sq_int intervalIntegrable_const
        exact hpointwise
    _ = L * (∫ s in (0 : ℝ)..L, f' s ^ 2) * L := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        ring
    _ = L ^ 2 * ∫ s in (0 : ℝ)..L, f' s ^ 2 := by ring
/-- Coarse Neumann-Poincaré inequality on the unit interval.

The sharp constant is `1 / π²`; this theorem keeps the already proved
constant `1`, which is enough for the downstream absorbing estimate because it
is still a positive Poincaré constant. -/
theorem poincare_unit_interval_coarse
    {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (0 : ℝ) 1))
    (hf_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' x) x)
    (hf'_int : IntervalIntegrable f' volume 0 1)
    (hf'_sq_int : IntervalIntegrable (fun x => f' x ^ 2) volume 0 1) :
    let fbar := ∫ x in (0 : ℝ)..1, f x
    ∫ x in (0 : ℝ)..1, (f x - fbar) ^ 2 ≤
      ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
  intro fbar
  have h := poincare_interval (L := 1) (f := f) (f' := f')
    (by norm_num) hf_cont hf_deriv hf'_int hf'_sq_int
  change ∫ x in (0 : ℝ)..1,
      (f x - ((1 / 1) * ∫ x in (0 : ℝ)..1, f x)) ^ 2 ≤
        1 ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2 at h
  simpa using h
end Chemotaxis.Poincare
end
end

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Topology
open Set
open Chemotaxis.IntervalDomain
open scoped Interval
namespace Chemotaxis.Paper3
noncomputable section
/-- If a differentiable energy has nonpositive time derivative on `(0,∞)`,
then it is antitone there. -/
theorem energy_antitoneOn_Ioi_of_hasDerivAt_nonpos
    {E E' : ℝ → ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hnonpos : ∀ t, 0 < t → E' t ≤ 0) :
    AntitoneOn E (Ioi (0 : ℝ)) := by
  have hdiff : DifferentiableOn ℝ E (Ioi (0 : ℝ)) := by
    intro t ht
    exact (hderiv t ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn E (Ioi (0 : ℝ)) := hdiff.continuousOn
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hcont ?_ ?_
  · simpa using hdiff
  · intro t ht
    have ht' : 0 < t := by simpa using ht
    rw [(hderiv t ht').deriv]
    exact hnonpos t ht'
/-- If `E'(t) ≤ -rate E(t)` on `(0,∞)`, then
`exp(rate t) E(t)` is antitone on `(0,∞)`. -/
theorem weighted_energy_antitoneOn_Ioi_of_hasDerivAt_le_neg_mul
    {E E' : ℝ → ℝ} {rate : ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hle : ∀ t, 0 < t → E' t ≤ -rate * E t) :
    AntitoneOn (fun t => Real.exp (rate * t) * E t) (Ioi (0 : ℝ)) := by
  apply energy_antitoneOn_Ioi_of_hasDerivAt_nonpos
      (E := fun t => Real.exp (rate * t) * E t)
      (E' := fun t => Real.exp (rate * t) * (rate * E t + E' t))
  · intro t ht
    have hlin : HasDerivAt (fun tau : ℝ => rate * tau) rate t := by
      simpa using (hasDerivAt_id t).const_mul rate
    have hexp : HasDerivAt (fun tau : ℝ => Real.exp (rate * tau))
        (Real.exp (rate * t) * rate) t := hlin.exp
    convert hexp.mul (hderiv t ht) using 1 <;> (try rfl)
    ring_nf
  · intro t ht
    have hsum : rate * E t + E' t ≤ 0 := by
      linarith [hle t ht]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hsum
/-- Exponential decay estimate obtained from the differential inequality
`E'(t) ≤ -rate E(t)`. -/
theorem energy_decay_estimate_of_hasDerivAt_le_neg_mul
    {E E' : ℝ → ℝ} {rate : ℝ}
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hle : ∀ t, 0 < t → E' t ≤ -rate * E t) :
    ∀ s t, 0 < s → s ≤ t →
      E t ≤ E s * Real.exp (-rate * (t - s)) := by
  intro s t hs hst
  have ht : 0 < t := lt_of_lt_of_le hs hst
  have hweighted :=
    weighted_energy_antitoneOn_Ioi_of_hasDerivAt_le_neg_mul hderiv hle
  have hW :
      Real.exp (rate * t) * E t ≤ Real.exp (rate * s) * E s :=
    hweighted hs ht hst
  have hpos : 0 < Real.exp (rate * t) := Real.exp_pos _
  calc
    E t = (Real.exp (rate * t) * E t) / Real.exp (rate * t) := by
      field_simp [ne_of_gt hpos]
    _ ≤ (Real.exp (rate * s) * E s) / Real.exp (rate * t) :=
      div_le_div_of_nonneg_right hW hpos.le
    _ = E s * Real.exp (-rate * (t - s)) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.exp_neg]
      calc
        Real.exp (rate * s) * (E s * Real.exp (-(rate * t)))
            = E s * (Real.exp (rate * s) * Real.exp (-(rate * t))) := by
              ring_nf
        _ = E s * Real.exp (rate * s + -(rate * t)) := by
              rw [← Real.exp_add]
        _ = E s * Real.exp (-rate * (t - s)) := by
              congr 1
              ring_nf
/-- Exponential energy decay from a differential dissipation inequality and a
Poincare-type control.  This is the abstract core of the Paper3 estimate
`(8.14) -> (8.15)`.

Point 17 status: conditional theorem, state ③, for the same reason as
`energy_weighted_antitoneOn_Ioi_of_dissipation_control`. -/
theorem energy_exponential_decay_of_dissipation_control
    {E E' G : ℝ → ℝ} {c K : ℝ}
    (hc : 0 < c) (hK : 0 < K)
    (hderiv : ∀ t, 0 < t → HasDerivAt E (E' t) t)
    (hdiss : ∀ t, 0 < t → (1 / 2 : ℝ) * E' t + c * G t ≤ 0)
    (hcontrol : ∀ t, 0 < t → E t ≤ K * G t) :
    ∀ s t, 0 < s → s ≤ t →
      E t ≤ E s * Real.exp (-(2 * c / K) * (t - s)) := by
  refine energy_decay_estimate_of_hasDerivAt_le_neg_mul hderiv ?_
  intro t ht
  have hd : E' t + 2 * c * G t ≤ 0 := by
    linarith [hdiss t ht]
  have hcoef_nonneg : 0 ≤ 2 * c / K := by positivity
  have hcontrol' :
      (2 * c / K) * E t ≤ (2 * c / K) * (K * G t) :=
    mul_le_mul_of_nonneg_left (hcontrol t ht) hcoef_nonneg
  have hright : (2 * c / K) * (K * G t) = 2 * c * G t := by
    field_simp [ne_of_gt hK]
  have hrateE : (2 * c / K) * E t ≤ 2 * c * G t := by
    simpa [hright] using hcontrol'
  linarith
end
end Chemotaxis.Paper3
end

section
open MeasureTheory Filter Topology Set
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
/-- **Choosing a ball inside `(0,T)`.**  If `τ ∈ Ioo 0 T` then there is a
positive radius `δ` with `Metric.ball τ δ ⊆ Ioo 0 T`.  This is the geometric
fact that makes the localization work: on this ball, every time is an interior
time, so the `.2.2.2.1` differentiability conjunct of
`intervalDomainClassicalRegularity` applies at *every* `s` in the ball, giving
the (D1) hypothesis of `intervalIntegral_hasDerivAt_time_of_local`. -/
theorem exists_ball_subset_Ioo
    {τ T : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball τ δ ⊆ Set.Ioo (0 : ℝ) T := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) T) := isOpen_Ioo
  obtain ⟨δ, hδpos, hsub⟩ := Metric.isOpen_iff.mp hopen τ hτ
  exact ⟨δ, hδpos, hsub⟩
end Chemotaxis.IntervalUnderIntegralLeibniz
end
end

section
open Chemotaxis.IntervalDomain MeasureTheory
open Chemotaxis.IntervalUnderIntegralLeibniz
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
/-- A jointly-continuous space-time field on the open-time/closed-space slab,
restricted to a fixed interior time, is continuous in space on `[0,1]`. -/
theorem intervalDomain_continuousOn_timeSlice
    {g : ℝ → ℝ → ℝ} {T t : ℝ}
    (hg : ContinuousOn (Function.uncurry g)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1))
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (fun x => g t x) (Set.Icc (0 : ℝ) 1) := by
  have hmap : ContinuousOn (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hsub : Set.MapsTo (fun x : ℝ => (t, x)) (Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun x hx => Set.mk_mem_prod ht hx
  exact hg.comp hmap hsub
/-- A closed time-slab `[t−δ,t+δ] ⊆ (0,T)` together with the open ball, for a
positive radius `δ`. -/
theorem exists_closedSlab_subset
    {t T : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball t δ ⊆ Set.Ioo (0 : ℝ) T ∧
      Set.Icc (t - δ) (t + δ) ⊆ Set.Ioo (0 : ℝ) T := by
  obtain ⟨δ', hδ'pos, hsub'⟩ := exists_ball_subset_Ioo ht
  refine ⟨δ' / 2, by positivity, ?_, ?_⟩
  · exact subset_trans (Metric.ball_subset_ball (by linarith)) hsub'
  · intro x hx
    apply hsub'
    rw [Metric.mem_ball, Real.dist_eq]
    rw [Set.mem_Icc] at hx
    rw [abs_lt]
    constructor <;> linarith [hx.1, hx.2]
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.CosineSpectrum
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalCosineCoeffDecay Chemotaxis.IntervalCosineInversion
open Chemotaxis.HeatKernelGradientEstimates Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.ResolventEstimate Chemotaxis.CosineParsevalTransfer
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.Paper3 (unitIntervalNeumannSpectrum)
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Range boundedness of `|u t ·|` for a classical solution at an interior time.**

For an `IsPaper2ClassicalSolution` and every interior time `t ∈ (0,T)`, the
absolute-value range `{|u t x| : x : intervalDomainPoint}` is bounded above.

Proof: conjunct (7) of `intervalDomainClassicalRegularity` provides
`ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc 0 1)`, hence
`ContinuousOn (intervalDomainLift (u t)) (Icc 0 1)`; composing with `|·|`
gives a continuous function on the compact `Icc 0 1`, whose image is bounded
above.  For every `x : intervalDomainPoint`, `intervalDomainLift (u t) x.1 =
u t x` (since `x.1 ∈ Icc 0 1`), so the absolute-value range over the subtype
embeds into the absolute-value image over `Icc 0 1`, which is bounded.

This is the internal discharge for the `hrangeBounded` data hypothesis of the
`no_hreach` umbrella in `IntervalDomainTheorem11Umbrella.lean`. -/
theorem classicalSolution_u_range_bddAbove
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    BddAbove (Set.range (fun x : intervalDomainPoint => |u t x|)) := by
  classical
  -- conjunct (7): closed-domain `C²` regularity of the lift on `Icc 0 1`.
  have hcont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0:ℝ) 1) :=
    ((hsol.regularity.2.2.2.2.1 t ht).1.1).continuousOn
  -- image of `|lift (u t)|` over the compact `Icc 0 1` is bounded above.
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc.image_of_continuousOn hcont.abs).bddAbove
  refine ⟨B, ?_⟩
  rintro _ ⟨x, rfl⟩
  -- bound at `x.1 ∈ Icc 0 1`.
  have hBx : |intervalDomainLift (u t) x.1| ≤ B := hB ⟨x.1, x.2, rfl⟩
  -- `intervalDomainLift (u t) x.1 = u t x`.
  have hlift : intervalDomainLift (u t) x.1 = u t x :=
    intervalDomainLift_coe_apply _ _
  simpa only [hlift] using hBx
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalResolverGradientTransfer
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
open Chemotaxis.Paper2 (IsPaper2ClassicalSolution)
/-- **Continuity of `deriv (lift (u τ))` on the CLOSED `[0,1]`** for a classical
solution.  Interior continuity is from `C²` (conjunct from `.2.2.1`); endpoint
continuity (within `[0,1]`) is the genuine one-sided Neumann limit
`deriv(lift u) → 0` (conjunct 6) glued with the recorded endpoint value
`deriv(lift u) e = 0` (conjunct 7) — both sides agree with the value `0`. -/
theorem solution_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Icc (0:ℝ) 1) := by
  classical
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have h6 := (hsol.regularity.2.2.2.1 τ hτ).1
  obtain ⟨htend0, htend1⟩ := h6
  have hbc0 : deriv (intervalDomainLift (u τ)) 0 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.1
  have hbc1 : deriv (intervalDomainLift (u τ)) 1 = 0 :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.2.2
  -- interior continuity of `deriv` (C² ⇒ `deriv` continuous on the open interior).
  have hint : ContinuousOn (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  -- now glue continuity at the endpoints.
  intro e he
  rcases eq_or_lt_of_le he.1 with he0 | he0
  · -- e = 0.
    subst he0
    rw [ContinuousWithinAt]
    rw [hbc0, nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0:ℝ) < 1)]
    -- `𝓝[≥] 0 = 𝓝[>] 0 ⊔ pure 0`; tendsto along each.
    have hsplit : 𝓝[Set.Ici (0:ℝ)] 0 = 𝓝[Set.Ioi (0:ℝ)] 0 ⊔ 𝓝[{(0:ℝ)}] 0 := by
      rw [← nhdsWithin_union, Set.Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨htend0, ?_⟩
    rw [nhdsWithin_singleton]
    have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (0:ℝ)
    rwa [hbc0] at this
  · rcases eq_or_lt_of_le he.2 with he1 | he1
    · -- e = 1.
      subst he1
      rw [ContinuousWithinAt]
      rw [hbc1, nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0:ℝ) < 1)]
      have hsplit : 𝓝[Set.Iic (1:ℝ)] 1 = 𝓝[Set.Iio (1:ℝ)] 1 ⊔ 𝓝[{(1:ℝ)}] 1 := by
        rw [← nhdsWithin_union, Set.Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨htend1, ?_⟩
      rw [nhdsWithin_singleton]
      have := tendsto_pure_nhds (deriv (intervalDomainLift (u τ))) (1:ℝ)
      rwa [hbc1] at this
    · -- interior.
      have hcw : ContinuousWithinAt (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) e :=
        hint e ⟨he0, he1⟩
      exact hcw.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds isOpen_Ioo ⟨he0, he1⟩))
/-- Interior `HasDerivAt` of the lift of a `u`-difference (and of its derivative
field) for a classical solution, with the second derivative the abstract Laplacian.
The genuine input is the `C²` interior regularity (`.2.2.1`). -/
theorem lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (u τ)) (deriv (intervalDomainLift (u τ)) x) x
      ∧ HasDerivAt (deriv (intervalDomainLift (u τ)))
          (deriv (fun z => deriv (intervalDomainLift (u τ)) z) x) x := by
  have hC1 : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have hd1 : DifferentiableAt ℝ (intervalDomainLift (u τ)) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1d : ContDiffOn ℝ 1 (deriv (intervalDomainLift (u τ))) (Set.Ioo (0:ℝ) 1) :=
    hC1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hd2 : DifferentiableAt ℝ (deriv (intervalDomainLift (u τ))) x :=
    (hC1d.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨hd1.hasDerivAt, hd2.hasDerivAt⟩
/-- **Open-interior flux integration-by-parts** (the chemotaxis cousin of
`intervalEnergyByParts_open`).  Requires only continuity of `φ, F` on `[0,1]`,
interior `HasDerivAt`, integrability, and the flux endpoint vanishing
`F 0 = F 1 = 0`.  `∫₀¹ φ·F' = − ∫₀¹ φ'·F`. -/
theorem intervalFluxByParts_open
    {φ φ' F F' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.uIcc (0 : ℝ) 1))
    (hF_cont : ContinuousOn F (Set.uIcc (0 : ℝ) 1))
    (hφ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (φ' x) x)
    (hF : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x)
    (hφ'int : IntervalIntegrable φ' MeasureTheory.volume 0 1)
    (hF'int : IntervalIntegrable F' MeasureTheory.volume 0 1)
    (hbc0 : F 0 = 0) (hbc1 : F 1 = 0) :
    (∫ x in (0 : ℝ)..1, φ x * F' x) = - ∫ x in (0 : ℝ)..1, φ' x * F x := by
  classical
  have hmm : Set.Ioo (min (0:ℝ) 1) (max 0 1) = Set.Ioo (0:ℝ) 1 := by
    rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  have hφ_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt φ (φ' x) x := by
    rw [hmm]; exact hφ
  have hF_io : ∀ x ∈ Set.Ioo (min (0:ℝ) 1) (max 0 1), HasDerivAt F (F' x) x := by
    rw [hmm]; exact hF
  have hIBP :
      (∫ x in (0:ℝ)..1, φ x * F' x) =
        φ 1 * F 1 - φ 0 * F 0 - ∫ x in (0:ℝ)..1, φ' x * F x :=
    integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hφ_cont hF_cont hφ_io hF_io hφ'int hF'int
  rw [hIBP, hbc0, hbc1]; ring
/-- Interval-integrability of `deriv (deriv (lift (u τ)))` over `[0,1]` (closed-`Icc`
`C²` ⇒ `derivWithin²` continuous; `deriv² = derivWithin²` on the interior). -/
theorem solution_lap_lift_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y) volume 0 1 := by
  classical
  have hCc : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 τ hτ).1.1
  have hCo : ContDiffOn ℝ 2 (intervalDomainLift (u τ)) (Set.Ioo (0:ℝ) 1) :=
    (hsol.regularity.1 τ hτ).1
  have huniq : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  set ddIcc : ℝ → ℝ := derivWithin (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
    (Set.Icc (0:ℝ) 1) with hddIcc
  have hd1 : ContDiffOn ℝ 1 (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1))
      (Set.Icc (0:ℝ) 1) := hCc.derivWithin huniq (by norm_num)
  have hddIccCont : ContinuousOn ddIcc (Set.Icc (0:ℝ) 1) :=
    hd1.continuousOn_derivWithin huniq (by norm_num)
  have hddIccInt : IntervalIntegrable ddIcc volume 0 1 := by
    have : ContinuousOn ddIcc (Set.uIcc (0:ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact hddIccCont
    exact this.intervalIntegrable
  have heq : Set.EqOn (fun y => deriv (fun z => deriv (intervalDomainLift (u τ)) z) y)
      ddIcc (Set.Ioo (0:ℝ) 1) := by
    intro y hy
    have hinner : ∀ z ∈ Set.Ioo (0:ℝ) 1,
        deriv (intervalDomainLift (u τ)) z
          = derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1) z := by
      intro z hz
      have hd : DifferentiableAt ℝ (intervalDomainLift (u τ)) z :=
        (hCo.differentiableOn (by norm_num)).differentiableAt (IsOpen.mem_nhds isOpen_Ioo hz)
      rw [hd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hz))]
    have hO : deriv (fun z => deriv (intervalDomainLift (u τ)) z) y
        = deriv (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz using hinner z hz
    have hdd : DifferentiableAt ℝ (derivWithin (intervalDomainLift (u τ)) (Set.Icc (0:ℝ) 1)) y :=
      (hd1.differentiableOn (by norm_num)).differentiableAt
        (mem_nhds_iff.2 ⟨Set.Ioo (0:ℝ) 1, Set.Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
    change deriv (fun z => deriv (intervalDomainLift (u τ)) z) y = ddIcc y
    rw [hO, hddIcc, hdd.derivWithin (huniq.uniqueDiffWithinAt (Set.Ioo_subset_Icc_self hy))]
  refine hddIccInt.congr_ae ?_
  rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1:ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [Set.mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [Set.mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
end
end Chemotaxis.Paper2
end

section
open Filter MeasureTheory Set Topology
open scoped Topology Interval
namespace Chemotaxis.Paper3
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
noncomputable section
 theorem liftRepr_eq_left
    (w : intervalDomainPoint → ℝ) {x : ℝ} (hx : x ≤ 0) :
    liftRepr w x = intervalDomainLift w 0 := by
  have hmin : min (1 : ℝ) x = x := min_eq_right (by linarith)
  simp [liftRepr, clamp01, hmin, max_eq_left hx]
 theorem liftRepr_eq_right
    (w : intervalDomainPoint → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    liftRepr w x = intervalDomainLift w 1 := by
  have hmin : min (1 : ℝ) x = 1 := min_eq_left hx
  simp [liftRepr, clamp01, hmin]
/-- The clamped representative of a Neumann `C²` profile has the physical
spatial derivative at every point of the closed interval. -/
theorem liftRepr_hasDerivAt_Icc_of_neumann
    {w : intervalDomainPoint → ℝ}
    (hw : ContDiffOn ℝ 2 (intervalDomainLift w) (Icc (0 : ℝ) 1))
    (hneu0 : derivWithin (intervalDomainLift w) (Icc (0 : ℝ) 1) 0 = 0)
    (hneu1 : derivWithin (intervalDomainLift w) (Icc (0 : ℝ) 1) 1 = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivAt (liftRepr w) (deriv (intervalDomainLift w) x) x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · have hleft : HasDerivWithinAt (liftRepr w) 0 (Iic (0 : ℝ)) 0 := by
      exact (hasDerivAt_const (0 : ℝ) (intervalDomainLift w 0)).hasDerivWithinAt.congr
        (fun y hy ↦ liftRepr_eq_left w hy) (by simp [liftRepr_eq_on_Icc])
    have hright0 : HasDerivWithinAt (intervalDomainLift w) 0
        (Icc (0 : ℝ) 1) 0 := by
      simpa [hneu0] using
        (hw.differentiableOn (by norm_num) 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt
    have hright : HasDerivWithinAt (liftRepr w) 0
        (Icc (0 : ℝ) 1) 0 :=
      hright0.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) ⟨le_rfl, zero_le_one⟩
    have hunion := hleft.union hright
    have hnhds : Iic (0 : ℝ) ∪ Icc (0 : ℝ) 1 ∈ nhds (0 : ℝ) := by
      apply mem_of_superset (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
      intro y hy
      by_cases hy0 : y ≤ 0
      · exact Or.inl hy0
      · exact Or.inr ⟨le_of_not_ge hy0, hy⟩
    have hzero : HasDerivAt (liftRepr w) 0 0 := hunion.hasDerivAt hnhds
    simpa [deriv_intervalDomainLift_eq_zero_at_zero] using hzero
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · have hleft0 : HasDerivWithinAt (intervalDomainLift w) 0
          (Icc (0 : ℝ) 1) 1 := by
        simpa [hneu1] using
          (hw.differentiableOn (by norm_num) 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
      have hleft : HasDerivWithinAt (liftRepr w) 0
          (Icc (0 : ℝ) 1) 1 :=
        hleft0.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) ⟨zero_le_one, le_rfl⟩
      have hright : HasDerivWithinAt (liftRepr w) 0 (Ici (1 : ℝ)) 1 := by
        exact (hasDerivAt_const (1 : ℝ) (intervalDomainLift w 1)).hasDerivWithinAt.congr
          (fun y hy ↦ liftRepr_eq_right w hy) (by simp [liftRepr_eq_on_Icc])
      have hunion := hleft.union hright
      have hnhds : Icc (0 : ℝ) 1 ∪ Ici (1 : ℝ) ∈ nhds (1 : ℝ) := by
        apply mem_of_superset (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num))
        intro y hy
        by_cases hy1 : y ≤ 1
        · exact Or.inl ⟨hy, hy1⟩
        · exact Or.inr (le_of_not_ge hy1)
      have hone : HasDerivAt (liftRepr w) 0 1 := hunion.hasDerivAt hnhds
      simpa [deriv_intervalDomainLift_eq_zero_at_one] using hone
    · have hwithin :=
        (hw.differentiableOn (by norm_num) x hx).hasDerivWithinAt
      rw [deriv_eq_derivWithin_interior ⟨hx0, hx1⟩]
      exact (hwithin.congr_of_mem (fun y hy ↦ liftRepr_eq_on_Icc hy) hx).hasDerivAt
        (Icc_mem_nhds hx0 hx1)
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped ENNReal Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2
/-- The second derivative of the classical chemical slice has zero integral,
by the two Neumann endpoint conditions. -/
lemma intervalDomain_v_secondDeriv_integral_eq_zero
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    (∫ x in (0 : ℝ)..1,
      deriv (deriv (intervalDomainLift (v t))) x) = 0 := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV2 : ContDiffOn ℝ 2 V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hdVcont : ContinuousOn (deriv V) (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using
      (resolverGradReal_contDiffOn_Icc hsol ht).continuousOn.congr
        (fun x hx => solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx)
  have hV2deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (deriv V) (deriv (deriv V) x) x := by
    intro x hx
    exact (Chemotaxis.MinPersistenceAtoms.contDiffOn_two_hasDerivAt_pair
      isOpen_Ioo (hV2.mono Set.Ioo_subset_Icc_self) hx).2
  have hV2int : IntervalIntegrable (deriv (deriv V)) volume 0 1 :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hV2
  have hNeu0 : deriv V 0 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.1
  have hNeu1 : deriv V 1 = 0 := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.2.2
  have hmain :
      (∫ x in (0 : ℝ)..1, (1 : ℝ) * deriv (deriv V) x) =
        -∫ x in (0 : ℝ)..1, (0 : ℝ) * deriv V x :=
    intervalFluxByParts_open continuous_const.continuousOn
      (by simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hdVcont)
      (fun x _ => hasDerivAt_const x (1 : ℝ)) hV2deriv
      intervalIntegrable_const hV2int hNeu0 hNeu1
  simpa [V] using hmain
/-- The integrated elliptic equation, including the endpoint exponent
`q = 1` needed by Proposition 2.1. -/
lemma intervalDomain_chemical_mass_identity
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    p.μ * (∫ x in (0 : ℝ)..1, intervalDomainLift (v t) x) =
      p.ν * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ p.γ) := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let U : ℝ → ℝ := intervalDomainLift (u t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hVcont : ContinuousOn V (Set.Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hUcont : ContinuousOn U (Set.Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hUpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < U x := by
    intro x hx
    simpa [U] using solution_lift_pos hsol ht x hx
  have hUint : IntervalIntegrable (fun x => U x ^ p.γ) volume 0 1 := by
    have hc : ContinuousOn (fun x => U x ^ p.γ) (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hUcont.rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    exact hc.intervalIntegrable
  have hVint : IntervalIntegrable V volume 0 1 := by
    have hc : ContinuousOn V (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hVcont
    exact hc.intervalIntegrable
  have hPDE :
      (∫ x in (0 : ℝ)..1, deriv (deriv V) x) =
        ∫ x in (0 : ℝ)..1, p.μ * V x - p.ν * U x ^ p.γ := by
    apply intervalIntegral.integral_congr_ae
    rw [Set.uIoc_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := by simp
    refine (MeasureTheory.ae_iff).2 (measure_mono_null ?_ hnull)
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    push Not at hx
    obtain ⟨hxIoc, hne⟩ := hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1
    have hxoo : x ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hxIoc.1, lt_of_le_of_ne hxIoc.2 hx1⟩
    apply hne
    simpa [V, U] using
      intervalDomain_v_xx_eq_reaction_lift hsol ht0 htT hxoo.1 hxoo.2
  have hlap := intervalDomain_v_secondDeriv_integral_eq_zero hsol ht0 htT
  have hsplit :
      (∫ x in (0 : ℝ)..1, p.μ * V x - p.ν * U x ^ p.γ) =
        p.μ * (∫ x in (0 : ℝ)..1, V x) -
          p.ν * (∫ x in (0 : ℝ)..1, U x ^ p.γ) := by
    rw [intervalIntegral.integral_sub (hVint.const_mul p.μ)
        (hUint.const_mul p.ν),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [hPDE, hsplit] at hlap
  dsimp [V, U] at hlap ⊢
  linarith
end Chemotaxis.Paper2
end
end

section
open MeasureTheory Set
open scoped BigOperators Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
/-- For a classical interval solution, the concrete sup norm controls the
closed-interval lift pointwise. -/
theorem intervalDomainLift_le_supNorm_of_classical
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {τ x : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalDomainLift (u τ) x ≤ intervalDomain.supNorm (u τ) := by
  have hbdd :
      BddAbove (Set.range (fun y : intervalDomainPoint => |u τ y|)) :=
    Chemotaxis.Paper2.classicalSolution_u_range_bddAbove hsol hτ
  have habs :
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤ intervalDomain.supNorm (u τ) := by
    change
      |u τ (⟨x, hx⟩ : intervalDomainPoint)| ≤
        intervalDomainSupNorm (u τ)
    unfold intervalDomainSupNorm
    exact le_csSup hbdd ⟨(⟨x, hx⟩ : intervalDomainPoint), rfl⟩
  have hlift :
      intervalDomainLift (u τ) x = u τ (⟨x, hx⟩ : intervalDomainPoint) := by
    simp [intervalDomainLift, hx]
  rw [hlift]
  exact (le_abs_self _).trans habs
end Chemotaxis.Paper2.IntervalChiNegH1PhysicalResolverSupBounds
end
end

section
namespace Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.IntervalUnderIntegralLeibniz
noncomputable section
/-- Closed-interval continuity of the spatial derivative of the signal slice. -/
theorem intervalDomain_solution_v_deriv_lift_continuousOn_Icc
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Icc (0 : ℝ) 1) := by
  classical
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have hlimits := (hsol.regularity.2.2.2.1 t ht).2
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  have hinterior :
      ContinuousOn (deriv (intervalDomainLift (v t))) (Ioo (0 : ℝ) 1) :=
    hC2.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [ContinuousWithinAt, hzero.2.1,
      nhdsWithin_Icc_eq_nhdsGE (by norm_num : (0 : ℝ) < 1)]
    have hsplit :
        𝓝[Ici (0 : ℝ)] 0 = 𝓝[Ioi (0 : ℝ)] 0 ⊔ 𝓝[{(0 : ℝ)}] 0 := by
      rw [← nhdsWithin_union, Ioi_union_left]
    rw [hsplit, Filter.tendsto_sup]
    refine ⟨hlimits.1, ?_⟩
    rw [nhdsWithin_singleton]
    have h := tendsto_pure_nhds (deriv (intervalDomainLift (v t))) (0 : ℝ)
    rwa [hzero.2.1] at h
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [ContinuousWithinAt, hzero.2.2,
        nhdsWithin_Icc_eq_nhdsLE (by norm_num : (0 : ℝ) < 1)]
      have hsplit :
          𝓝[Iic (1 : ℝ)] 1 = 𝓝[Iio (1 : ℝ)] 1 ⊔ 𝓝[{(1 : ℝ)}] 1 := by
        rw [← nhdsWithin_union, Iio_union_right]
      rw [hsplit, Filter.tendsto_sup]
      refine ⟨hlimits.2, ?_⟩
      rw [nhdsWithin_singleton]
      have h := tendsto_pure_nhds (deriv (intervalDomainLift (v t))) (1 : ℝ)
      rwa [hzero.2.2] at h
    · exact (hinterior x ⟨hx0, hx1⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds
          (IsOpen.mem_nhds isOpen_Ioo ⟨hx0, hx1⟩))
/-- Interior first- and second-spatial derivatives of a signal slice. -/
theorem intervalDomain_solution_v_lift_hasDerivAt_interior
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (intervalDomainLift (v t))
        (deriv (intervalDomainLift (v t)) x) x ∧
      HasDerivAt (deriv (intervalDomainLift (v t)))
        (deriv (fun z => deriv (intervalDomainLift (v t)) z) x) x := by
  have hC2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have h1 : DifferentiableAt ℝ (intervalDomainLift (v t)) x :=
    (hC2.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  have hC1 : ContDiffOn ℝ 1 (deriv (intervalDomainLift (v t)))
      (Ioo (0 : ℝ) 1) :=
    hC2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have h2 : DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) x :=
    (hC1.differentiableOn (by norm_num)).differentiableAt
      (IsOpen.mem_nhds isOpen_Ioo hx)
  exact ⟨h1.hasDerivAt, h2.hasDerivAt⟩
/-- The second spatial derivative of a classical signal slice is interval
integrable. -/
theorem intervalDomain_solution_v_lap_lift_intervalIntegrable
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y)
      volume 0 1 := by
  classical
  have hCc : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1
  have hCo : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hsol.regularity.1 t ht).2
  have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  let ddIcc : ℝ → ℝ :=
    derivWithin (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1)
  have hC1 : ContDiffOn ℝ 1
      (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1))
      (Icc (0 : ℝ) 1) := hCc.derivWithin huniq (by norm_num)
  have hddCont : ContinuousOn ddIcc (Icc (0 : ℝ) 1) :=
    hC1.continuousOn_derivWithin huniq (by norm_num)
  have hddInt : IntervalIntegrable ddIcc volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hddCont
  have heq : EqOn
      (fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y)
      ddIcc (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hinner : ∀ z ∈ Ioo (0 : ℝ) 1,
        deriv (intervalDomainLift (v t)) z =
          derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) z := by
      intro z hz
      have hd : DifferentiableAt ℝ (intervalDomainLift (v t)) z :=
        (hCo.differentiableOn (by norm_num)).differentiableAt
          (IsOpen.mem_nhds isOpen_Ioo hz)
      rw [hd.derivWithin
        (huniq.uniqueDiffWithinAt (Ioo_subset_Icc_self hz))]
    have hout :
        deriv (fun z => deriv (intervalDomainLift (v t)) z) y =
          deriv (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1)) y := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hy] with z hz
      exact hinner z hz
    have hd : DifferentiableAt ℝ
        (derivWithin (intervalDomainLift (v t)) (Icc (0 : ℝ) 1)) y :=
      (hC1.differentiableOn (by norm_num)).differentiableAt
        (mem_nhds_iff.2
          ⟨Ioo (0 : ℝ) 1, Ioo_subset_Icc_self, isOpen_Ioo, hy⟩)
    change deriv (fun z => deriv (intervalDomainLift (v t)) z) y = ddIcc y
    rw [hout]
    simpa [ddIcc] using (hd.derivWithin
      (huniq.uniqueDiffWithinAt (Ioo_subset_Icc_self hy))).symm
  refine hddInt.congr_ae ?_
  rw [uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
  refine (ae_iff).2 (measure_mono_null ?_ hnull)
  intro y hy
  simp only [mem_ofPred_eq] at hy
  push Not at hy
  obtain ⟨hyIoc, hne⟩ := hy
  simp only [mem_singleton_iff]
  by_contra hy1
  exact hne ((heq ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩).symm)
/-- Neumann integration by parts between two signal slices. -/
theorem intervalDomain_minimal_signal_cross_ibp
    {p : CM2Params} {T s t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v s) y - vStar) *
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v s)) y *
          deriv (intervalDomainLift (v t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v s) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v s)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 s hs).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol hs hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol hs
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  simpa [phi, phi', F, F'] using
    (intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2)
/-- At `γ = 1`, subtracting the constant equilibrium from the elliptic
equation gives `ν(u-u*) = μ(v-v*) - vₓₓ` on the open interval. -/
theorem intervalDomain_minimal_elliptic_difference
    {p : CM2Params} {T t uStar vStar y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    p.ν * (intervalDomainLift (u t) y - uStar) =
      p.μ * (intervalDomainLift (v t) y - vStar) -
        deriv (fun z => deriv (intervalDomainLift (v t)) z) y := by
  let x : intervalDomainPoint := ⟨y, Ioo_subset_Icc_self hy⟩
  have hpde := hsol.pde_v ht.1 ht.2 (x := x) hy
  have hu : u t x = intervalDomainLift (u t) y := by
    simp [x, intervalDomainLift, Ioo_subset_Icc_self hy]
  have hv : v t x = intervalDomainLift (v t) y := by
    simp [x, intervalDomainLift, Ioo_subset_Icc_self hy]
  have hlap : intervalDomain.laplacian (v t) x =
      deriv (fun z => deriv (intervalDomainLift (v t)) z) y := rfl
  have heq' : p.μ * vStar = p.ν * uStar := by
    simpa [hgamma] using heq.elliptic_relation
  rw [hlap, hu, hv, hgamma, Real.rpow_one] at hpde
  linarith
/-- The squared signal Laplacian is integrable on a classical `γ = 1` slice;
the elliptic equation represents it by continuous zeroth-order fields. -/
theorem intervalDomain_minimal_signal_lap_sq_intervalIntegrable
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    IntervalIntegrable
      (fun y =>
        (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2)
      volume 0 1 := by
  let U : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hUCont : ContinuousOn U (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWCont : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hrepCont : ContinuousOn
      (fun y => p.μ * W y - p.ν * U y) (uIcc (0 : ℝ) 1) :=
    (hWCont.const_mul p.μ).sub (hUCont.const_mul p.ν)
  have hrepSqInt : IntervalIntegrable
      (fun y => (p.μ * W y - p.ν * U y) ^ 2) volume 0 1 :=
    (hrepCont.pow 2).intervalIntegrable
  have hLapSqInt : IntervalIntegrable (fun y => (Lap y) ^ 2) volume 0 1 := by
    refine hrepSqInt.congr_ae ?_
    rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    simp only [mem_singleton_iff]
    by_contra hy1
    have hdiff := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
    apply hne
    dsimp [U, W, Lap]
    have hrearranged :
        p.μ * (intervalDomainLift (v t) y - vStar) -
            p.ν * (intervalDomainLift (u t) y - uStar) =
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y := by
      linarith
    rw [hrearranged]
  simpa [Lap] using hLapSqInt
/-- The scaled cross pairing has the symmetric resolvent representation. -/
theorem intervalDomain_minimal_signal_pairing_scaled
    {p : CM2Params} {T s t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (hs : s ∈ Ioo (0 : ℝ) T) (ht : t ∈ Ioo (0 : ℝ) T) :
    p.ν * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          (intervalDomainLift (v s) y - vStar)) =
      p.μ * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          (intervalDomainLift (v s) y - vStar)) +
        ∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (v t)) y *
            deriv (intervalDomainLift (v s)) y := by
  let A : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let Ws : ℝ → ℝ := fun y => intervalDomainLift (v s) y - vStar
  let Wt : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lapt : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hACont : ContinuousOn A (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWsCont : ContinuousOn Ws (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 s hs).2.1.continuousOn).sub
      continuousOn_const
  have hWtCont : ContinuousOn Wt (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hAInt : IntervalIntegrable A volume 0 1 := hACont.intervalIntegrable
  have hWsInt : IntervalIntegrable Ws volume 0 1 := hWsCont.intervalIntegrable
  have hWtInt : IntervalIntegrable Wt volume 0 1 := hWtCont.intervalIntegrable
  have hLapInt : IntervalIntegrable Lapt volume 0 1 := by
    simpa [Lapt] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hAWs : IntervalIntegrable (fun y => A y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hAInt.continuousOn_mul hWsCont
  have hWtWs : IntervalIntegrable (fun y => Wt y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hWtInt.continuousOn_mul hWsCont
  have hLapWs : IntervalIntegrable (fun y => Lapt y * Ws y) volume 0 1 :=
    by simpa [mul_comm] using hLapInt.continuousOn_mul hWsCont
  have hpoint : EqOn (fun y => p.ν * (A y * Ws y))
      (fun y => p.μ * (Wt y * Ws y) - Lapt y * Ws y)
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have h := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht hy
    calc
      p.ν * (A y * Ws y) = (p.ν * A y) * Ws y := by ring
      _ = (p.μ * Wt y - Lapt y) * Ws y := by rw [h]
      _ = p.μ * (Wt y * Ws y) - Lapt y * Ws y := by ring
  have hscaled :
      p.ν * (∫ y in (0 : ℝ)..1, A y * Ws y) =
        p.μ * (∫ y in (0 : ℝ)..1, Wt y * Ws y) -
          ∫ y in (0 : ℝ)..1, Lapt y * Ws y := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (hWtWs.const_mul p.μ) hLapWs]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
  have hibp := intervalDomain_minimal_signal_cross_ibp
    (vStar := vStar) hsol hs ht
  have hLapComm : (∫ y in (0 : ℝ)..1, Lapt y * Ws y) =
      ∫ y in (0 : ℝ)..1, Ws y * Lapt y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have hGradComm : (∫ y in (0 : ℝ)..1,
      deriv (intervalDomainLift (v s)) y *
        deriv (intervalDomainLift (v t)) y) =
      ∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (v s)) y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hLapComm, hibp, hGradComm] at hscaled
  dsimp [A, Ws, Wt] at hscaled
  linarith
/-- On a classical `γ = 1` slice, the physical signal energy is the positive
elliptic pairing `ν∫(u-u*)(v-v*)`. -/
theorem intervalDomain_chemotaxisSignalEnergy_eq_pairing
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
      p.ν * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          (intervalDomainLift (v t) y - vStar)) := by
  have hscaled := intervalDomain_minimal_signal_pairing_scaled
    hgamma heq hsol ht ht
  rw [show (∫ y in (0 : ℝ)..1,
      deriv (intervalDomainLift (v t)) y *
        deriv (intervalDomainLift (v t)) y) =
      ∫ y in (0 : ℝ)..1, (deriv (intervalDomainLift (v t)) y) ^ 2 from by
        apply intervalIntegral.integral_congr
        intro y _
        ring] at hscaled
  have henergy :
      chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
        p.μ * (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (v t) y - vStar) *
            (intervalDomainLift (v t) y - vStar)) +
          ∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 := by
    have hvalueCont : ContinuousOn
        (fun y => intervalDomainLift (v t) y - vStar) (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
        continuousOn_const
    have hvalueInt : IntervalIntegrable
        (fun y => p.μ *
          ((intervalDomainLift (v t) y - vStar) *
            (intervalDomainLift (v t) y - vStar))) volume 0 1 := by
      exact ((hvalueCont.mul hvalueCont).const_mul p.μ).intervalIntegrable
    have hgradCont : ContinuousOn
        (fun y => (deriv (intervalDomainLift (v t)) y) ^ 2)
        (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]
      exact (intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht).pow 2
    have hgradInt : IntervalIntegrable
        (fun y => (deriv (intervalDomainLift (v t)) y) ^ 2) volume 0 1 :=
      hgradCont.intervalIntegrable
    unfold chemotaxisSignalEnergy intervalDomain intervalDomainIntegral
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add hvalueInt hgradInt]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    have hyIoo : y ∈ Ioo (0 : ℝ) 1 :=
      ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩
    have hliftDiff :
        (fun z => intervalDomainLift (fun x => v t x - vStar) z) =ᶠ[𝓝 y]
          fun z => intervalDomainLift (v t) z - vStar := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hyIoo] with z hz
      have hzIcc := Ioo_subset_Icc_self hz
      simp [intervalDomainLift, hzIcc]
    have hderiv :
        deriv (intervalDomainLift (fun x => v t x - vStar)) y =
          deriv (intervalDomainLift (v t)) y := by
      rw [hliftDiff.deriv_eq]
      simp
    have hyIcc := Ioo_subset_Icc_self hyIoo
    apply hne
    simp only [intervalDomainLift, hyIcc, dif_pos, intervalDomainGradNorm]
    rw [hderiv, sq_abs]
    ring
  exact henergy.trans hscaled.symm
/-- A reusable closed-slab Leibniz rule for jointly continuous scalar fields on
the unit interval. -/
theorem intervalDomain_joint_intervalIntegral_hasDerivAt
    {T t : ℝ} {F F' : ℝ → ℝ → ℝ}
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hF : ContinuousOn (Function.uncurry F)
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
    (hF' : ContinuousOn (Function.uncurry F')
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => F r y) (F' s y) s) :
    HasDerivAt (fun s => ∫ y in (0 : ℝ)..1, F s y)
      (∫ y in (0 : ℝ)..1, F' t y) t := by
  obtain ⟨delta, hdelta, hball, hIcc⟩ :=
    Chemotaxis.Paper2.exists_closedSlab_subset ht
  have hslab := hF'.mono (Set.prod_mono hIcc (le_refl _))
  obtain ⟨bound, hboundInt, hbound⟩ :=
    exists_bound_of_continuousOn_slab hdelta hslab
  have hFint : IntervalIntegrable (F t) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF ht
  have hFmeas : ∀ᶠ s in 𝓝 t,
      AEStronglyMeasurable (F s) intervalDomainInteriorMeasure := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ((Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF hs).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hF'meas : AEStronglyMeasurable (F' t)
      intervalDomainInteriorMeasure :=
    ((Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice hF' ht).mono
      Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hdiffAE : ∀ᵐ y ∂intervalDomainInteriorMeasure,
      ∀ s ∈ Metric.ball t delta,
        HasDerivAt (fun r => F r y) (F' s y) s := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    exact Filter.Eventually.of_forall fun y hy s hs =>
      hdiff s (hball hs) y hy
  exact intervalIntegral_hasDerivAt_time_of_local hdelta hFmeas hFint
    hF'meas hbound hboundInt hdiffAE
/-- Genuine time derivative of the diagonal signal pairing. -/
theorem intervalDomain_minimal_signal_pairing_hasDerivAt
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (intervalDomainMinimalSignalPairing u v uStar vStar)
      (∫ y in (0 : ℝ)..1,
        intervalDomainMinimalSignalPairingTimeIntegrand
          u v uStar vStar t y) t := by
  let F : ℝ → ℝ → ℝ :=
    intervalDomainMinimalSignalPairingIntegrand u v uStar vStar
  let F' : ℝ → ℝ → ℝ :=
    intervalDomainMinimalSignalPairingTimeIntegrand u v uStar vStar
  have hU := hsol.regularity.2.2.2.2.2.2.1
  have hV := hsol.regularity.2.2.2.2.2.2.2
  have hUt := hsol.regularity.2.2.2.2.2.1.1
  have hVt := hsol.regularity.2.2.2.2.2.1.2
  have hF : ContinuousOn (Function.uncurry F)
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun q : ℝ × ℝ =>
      (intervalDomainLift (u q.1) q.2 - uStar) *
        (intervalDomainLift (v q.1) q.2 - vStar)) _
    exact (hU.sub continuousOn_const).mul (hV.sub continuousOn_const)
  have hF' : ContinuousOn (Function.uncurry F')
      (Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1) := by
    change ContinuousOn (fun q : ℝ × ℝ =>
      deriv (fun r => intervalDomainLift (u r) q.2) q.1 *
          (intervalDomainLift (v q.1) q.2 - vStar) +
        (intervalDomainLift (u q.1) q.2 - uStar) *
          deriv (fun r => intervalDomainLift (v r) q.2) q.1) _
    exact (hUt.mul (hV.sub continuousOn_const)).add
      ((hU.sub continuousOn_const).mul hVt)
  have hdiff : ∀ s ∈ Ioo (0 : ℝ) T, ∀ y ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun r => F r y) (F' s y) s := by
    intro s hs y hy
    have hyIcc := Ioo_subset_Icc_self hy
    let x : intervalDomainPoint := ⟨y, hyIcc⟩
    have hu : HasDerivAt (fun r => intervalDomainLift (u r) y)
        (deriv (fun r => intervalDomainLift (u r) y) s) s := by
      have heq : (fun r => intervalDomainLift (u r) y) = fun r => u r x := by
        funext r
        simp [intervalDomainLift, hyIcc, x]
      rw [heq]
      exact (hsol.regularity.2.1 x s hs).1.1.hasDerivAt
    have hv : HasDerivAt (fun r => intervalDomainLift (v r) y)
        (deriv (fun r => intervalDomainLift (v r) y) s) s := by
      have heq : (fun r => intervalDomainLift (v r) y) = fun r => v r x := by
        funext r
        simp [intervalDomainLift, hyIcc, x]
      rw [heq]
      exact (hsol.regularity.2.1 x s hs).1.2.hasDerivAt
    exact (hu.sub_const uStar).mul (hv.sub_const vStar)
  exact intervalDomain_joint_intervalIntegral_hasDerivAt ht hF hF' hdiff
/-- Concrete signal-energy derivative identity for Theorem 2.5(ii), obtained
without assuming a signal-energy derivative interface. -/
theorem intervalDomain_minimal_signal_energy_hasDerivAt
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s)
      (2 * p.ν * (∫ y in (0 : ℝ)..1,
        deriv (fun r => intervalDomainLift (u r) y) t *
          (intervalDomainLift (v t) y - vStar))) t := by
  have hpair := intervalDomain_minimal_signal_pairing_hasDerivAt
    (uStar := uStar) (vStar := vStar) hsol ht
  have hslope := intervalDomain_minimal_signal_pairing_slope_eq_twice
    hgamma heq hsol ht
  have hscaled := hpair.const_mul p.ν
  have hlocal :
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s) =ᶠ[𝓝 t]
        fun s => p.ν * intervalDomainMinimalSignalPairing
          u v uStar vStar s := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    simpa [intervalDomainMinimalSignalPairing,
      intervalDomainMinimalSignalPairingIntegrand] using
        intervalDomain_chemotaxisSignalEnergy_eq_pairing
          hgamma heq hsol hs
  apply hlocal.hasDerivAt_iff.2
  refine hscaled.congr_deriv ?_
  rw [hslope]
  ring
/-- Pointwise minimal-model parabolic equation in lifted coordinates. -/
theorem intervalDomain_minimal_u_timeDeriv_pde
    {p : CM2Params} {T t y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv (fun r => intervalDomainLift (u r) y) t =
      deriv (fun z => deriv (intervalDomainLift (u t)) z) y -
        p.χ₀ * deriv (intervalFlux p (u t) (v t)) y := by
  let x : intervalDomainPoint := ⟨y, Ioo_subset_Icc_self hy⟩
  have htime :
      deriv (fun r => intervalDomainLift (u r) y) t =
        intervalDomain.timeDeriv u t x := by
    have heq : (fun r => intervalDomainLift (u r) y) = fun r => u r x := by
      funext r
      simp [intervalDomainLift, x, Ioo_subset_Icc_self hy]
    rw [heq]
    rfl
  have hpde := hsol.pde_u ht.1 ht.2 (x := x) hy
  rw [htime, hpde]
  change
    intervalDomainLaplacian (u t) x -
      p.χ₀ * intervalDomainChemotaxisDiv p (u t) (v t) x +
        u t x * (p.a - p.b * (u t x) ^ p.α) = _
  simp only [intervalDomainLaplacian, intervalDomainChemotaxisDiv]
  have hu : u t x = intervalDomainLift (u t) y := by
    simp [intervalDomainLift, x, Ioo_subset_Icc_self hy]
  rw [hu, ha0, hb0]
  dsimp [x]
  have hfluxeq :
      (fun yy : ℝ => intervalDomainLift (u t) yy *
        deriv (intervalDomainLift (v t)) yy /
          (1 + intervalDomainLift (v t) yy) ^ p.β) =
        intervalFlux p (u t) (v t) := rfl
  rw [hfluxeq]
  ring
/-- Cross integration by parts between the signal difference and the
parabolic Laplacian. -/
theorem intervalDomain_minimal_signal_u_lap_cross_ibp
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          deriv (fun z => deriv (intervalDomainLift (u t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (u t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (u t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (u t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      solution_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using (lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using solution_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).1
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2
/-- Cross integration by parts for the chemotaxis divergence. -/
theorem intervalDomain_minimal_signal_flux_cross_ibp
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) *
          deriv (intervalFlux p (u t) (v t)) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          intervalFlux p (u t) (v t) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F : ℝ → ℝ := intervalFlux p (u t) (v t)
  let F' : ℝ → ℝ := fun y => deriv F y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (flux_contDiffOn_Icc hsol ht).continuousOn
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).1.sub_const vStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    exact (((flux_contDiffOn_Ioo_of_solution hsol ht).differentiableOn
      (by norm_num)).differentiableAt
        (IsOpen.mem_nhds isOpen_Ioo hy)).hasDerivAt
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F, F'] using solution_deriv_flux_intervalIntegrable hsol ht
  have hzero := flux_endpoint_zero hsol ht
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.1 hzero.2
/-- Testing the minimal parabolic equation against `v-vStar`. -/
theorem intervalDomain_minimal_signal_ut_pairing_pde
    {p : CM2Params} {T t vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        deriv (fun r => intervalDomainLift (u r) y) t *
          (intervalDomainLift (v t) y - vStar)) =
      -(∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y) +
        p.χ₀ * (∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β) := by
  let Ut : ℝ → ℝ :=
    fun y => deriv (fun r => intervalDomainLift (u r) y) t
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (u t)) z) y
  let Fd : ℝ → ℝ := fun y => deriv (intervalFlux p (u t) (v t)) y
  have hUtCont : ContinuousOn Ut (Icc (0 : ℝ) 1) := by
    simpa [Ut] using Chemotaxis.Paper2.intervalDomain_continuousOn_timeSlice
      hsol.regularity.2.2.2.2.2.1.1 ht
  have hWCont : ContinuousOn W (Icc (0 : ℝ) 1) := by
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hWContU : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one] using hWCont
  have hLapInt : IntervalIntegrable Lap volume 0 1 := by
    simpa [Lap] using solution_lap_lift_intervalIntegrable hsol ht
  have hFdInt : IntervalIntegrable Fd volume 0 1 := by
    simpa [Fd] using solution_deriv_flux_intervalIntegrable hsol ht
  have hUtWInt : IntervalIntegrable (fun y => Ut y * W y) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hUtCont.mul hWCont; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢; exact hsimpa
  have hWLapInt : IntervalIntegrable (fun y => W y * Lap y) volume 0 1 :=
    hLapInt.continuousOn_mul hWContU
  have hWFdInt : IntervalIntegrable (fun y => W y * Fd y) volume 0 1 :=
    hFdInt.continuousOn_mul hWContU
  have hpoint : EqOn (fun y => Ut y * W y)
      (fun y => W y * Lap y - p.χ₀ * (W y * Fd y))
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have h := intervalDomain_minimal_u_timeDeriv_pde
      ha0 hb0 hsol ht hy
    dsimp [Ut, W, Lap, Fd]
    rw [h]
    ring
  have hintegral :
      (∫ y in (0 : ℝ)..1, Ut y * W y) =
        (∫ y in (0 : ℝ)..1, W y * Lap y) -
          p.χ₀ * (∫ y in (0 : ℝ)..1, W y * Fd y) := by
    calc
      (∫ y in (0 : ℝ)..1, Ut y * W y) =
          ∫ y in (0 : ℝ)..1,
            W y * Lap y - p.χ₀ * (W y * Fd y) := by
        apply intervalIntegral.integral_congr_ae
        have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
        refine (ae_iff).2 (measure_mono_null ?_ hnull)
        intro y hy
        simp only [mem_ofPred_eq] at hy
        push Not at hy
        obtain ⟨hyIoc, hne⟩ := hy
        rw [uIoc_of_le zero_le_one] at hyIoc
        simp only [mem_singleton_iff]
        by_contra hy1
        exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
      _ = (∫ y in (0 : ℝ)..1, W y * Lap y) -
          ∫ y in (0 : ℝ)..1, p.χ₀ * (W y * Fd y) := by
        rw [intervalIntegral.integral_sub hWLapInt (hWFdInt.const_mul p.χ₀)]
      _ = (∫ y in (0 : ℝ)..1, W y * Lap y) -
          p.χ₀ * (∫ y in (0 : ℝ)..1, W y * Fd y) := by
        rw [intervalIntegral.integral_const_mul]
  have hlap := intervalDomain_minimal_signal_u_lap_cross_ibp
    (vStar := vStar) hsol ht
  have hflux := intervalDomain_minimal_signal_flux_cross_ibp
    (vStar := vStar) hsol ht
  have hchem :
      (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          intervalFlux p (u t) (v t) y) =
        ∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β := by
    apply intervalIntegral.integral_congr
    intro y _
    unfold intervalFlux
    ring
  rw [hlap, hflux, hchem] at hintegral
  dsimp [Ut, W, Lap, Fd] at hintegral
  have hgradComm :
      (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (v t)) y *
          deriv (intervalDomainLift (u t)) y) =
        ∫ y in (0 : ℝ)..1,
          deriv (intervalDomainLift (u t)) y *
            deriv (intervalDomainLift (v t)) y := by
    apply intervalIntegral.integral_congr
    intro y _
    ring
  rw [hgradComm] at hintegral
  linarith
/-- Cross integration by parts between the population difference and the
signal Laplacian. -/
theorem intervalDomain_minimal_u_signal_lap_cross_ibp
    {p : CM2Params} {T t uStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (u t) y - uStar) *
          deriv (fun z => deriv (intervalDomainLift (v t)) z) y) =
      -∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y := by
  let phi : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let phi' : ℝ → ℝ := fun y => deriv (intervalDomainLift (u t)) y
  let F : ℝ → ℝ := fun y => deriv (intervalDomainLift (v t)) y
  let F' : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hphiCont : ContinuousOn phi (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hFCont : ContinuousOn F (uIcc (0 : ℝ) 1) := by
    simpa [uIcc_of_le zero_le_one, F] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hphi : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt phi (phi' y) y := by
    intro y hy
    simpa [phi, phi'] using
      (lift_hasDerivAt_interior hsol ht hy).1.sub_const uStar
  have hF : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' y) y := by
    intro y hy
    simpa [F, F'] using
      (intervalDomain_solution_v_lift_hasDerivAt_interior hsol ht hy).2
  have hphiInt : IntervalIntegrable phi' volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one, phi'] using
      solution_deriv_lift_continuousOn_Icc hsol ht
  have hFInt : IntervalIntegrable F' volume 0 1 := by
    simpa [F'] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hzero := (hsol.regularity.2.2.2.2.1 t ht).2
  simpa [phi, phi', F, F'] using
    intervalFluxByParts_open hphiCont hFCont hphi hF hphiInt hFInt
      hzero.2.1 hzero.2.2
/-- The `γ = 1` elliptic equation converts the population--signal gradient
pairing into the two coercive signal terms. -/
theorem intervalDomain_minimal_signal_diffusion_pairing
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    -p.ν * (∫ y in (0 : ℝ)..1,
        deriv (intervalDomainLift (u t)) y *
          deriv (intervalDomainLift (v t)) y) =
      -(∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        p.μ * (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  let U : ℝ → ℝ := fun y => intervalDomainLift (u t) y - uStar
  let W : ℝ → ℝ := fun y => intervalDomainLift (v t) y - vStar
  let Lap : ℝ → ℝ :=
    fun y => deriv (fun z => deriv (intervalDomainLift (v t)) z) y
  have hUCont : ContinuousOn U (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn).sub
      continuousOn_const
  have hWCont : ContinuousOn W (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ((hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn).sub
      continuousOn_const
  have hLapInt : IntervalIntegrable Lap volume 0 1 := by
    simpa [Lap] using intervalDomain_solution_v_lap_lift_intervalIntegrable hsol ht
  have hULapInt : IntervalIntegrable (fun y => U y * Lap y) volume 0 1 := by
    simpa [mul_comm] using hLapInt.continuousOn_mul hUCont
  have hWLapInt : IntervalIntegrable (fun y => W y * Lap y) volume 0 1 := by
    simpa [mul_comm] using hLapInt.continuousOn_mul hWCont
  have hLapSqInt : IntervalIntegrable (fun y => (Lap y) ^ 2) volume 0 1 := by
    simpa [Lap] using intervalDomain_minimal_signal_lap_sq_intervalIntegrable
      hgamma heq hsol ht
  have hpoint : EqOn (fun y => p.ν * (U y * Lap y))
      (fun y => p.μ * (W y * Lap y) - (Lap y) ^ 2)
      (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hdiff := intervalDomain_minimal_elliptic_difference
      hgamma heq hsol ht hy
    calc
      p.ν * (U y * Lap y) = (p.ν * U y) * Lap y := by ring
      _ = (p.μ * W y - Lap y) * Lap y := by rw [hdiff]
      _ = p.μ * (W y * Lap y) - (Lap y) ^ 2 := by ring
  have hscaled :
      p.ν * (∫ y in (0 : ℝ)..1, U y * Lap y) =
        p.μ * (∫ y in (0 : ℝ)..1, W y * Lap y) -
          ∫ y in (0 : ℝ)..1, (Lap y) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub
        (hWLapInt.const_mul p.μ) hLapSqInt]
    apply intervalIntegral.integral_congr_ae
    have hnull : volume ({(1 : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
    refine (ae_iff).2 (measure_mono_null ?_ hnull)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨hyIoc, hne⟩ := hy
    rw [uIoc_of_le zero_le_one] at hyIoc
    simp only [mem_singleton_iff]
    by_contra hy1
    exact hne (hpoint ⟨hyIoc.1, lt_of_le_of_ne hyIoc.2 hy1⟩)
  have huCross := intervalDomain_minimal_u_signal_lap_cross_ibp
    (uStar := uStar) hsol ht
  have hvCross := intervalDomain_minimal_signal_cross_ibp
    (vStar := vStar) hsol ht ht
  rw [huCross, hvCross] at hscaled
  dsimp [U, W, Lap] at hscaled
  ring_nf at hscaled ⊢
  linarith
/-- Exact signal-energy dissipation identity for the minimal `γ = 1` model. -/
theorem intervalDomain_minimal_signal_energy_hasDerivAt_pde
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt
      (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s)
      (-2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        2 * p.μ * (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) +
        2 * p.ν * p.χ₀ * (∫ y in (0 : ℝ)..1,
          intervalDomainLift (u t) y *
            (deriv (intervalDomainLift (v t)) y) ^ 2 /
              (1 + intervalDomainLift (v t) y) ^ p.β)) t := by
  have henergy := intervalDomain_minimal_signal_energy_hasDerivAt
    hgamma heq hsol ht
  have hut := intervalDomain_minimal_signal_ut_pairing_pde
    (vStar := vStar) ha0 hb0 hsol ht
  have hdiff := intervalDomain_minimal_signal_diffusion_pairing
    hgamma heq hsol ht
  convert henergy using 1
  rw [hut]
  ring_nf at hdiff ⊢
  linarith
/-- The literal second threshold in Theorem 2.5 leaves a positive signal
gradient coefficient. -/
theorem minimal2SignalCoefficient_pos
    (p : CM2Params) {uBar vLower : ℝ}
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : p.χ₀ < chiMinimal2Formula p uBar vLower) :
    0 < minimal2SignalCoefficient p uBar vLower := by
  let B : ℝ := (1 + vLower) ^ p.β
  have hB : 0 < B := by
    exact Real.rpow_pos_of_pos (by linarith) _
  have hden : 0 < p.ν * uBar := mul_pos p.hν huBar
  have hthird : p.χ₀ < p.μ * B / (p.ν * uBar) := by
    exact hchi.trans_le (by
      unfold chiMinimal2Formula
      exact min_le_right _ _)
  have hmul : p.χ₀ * (p.ν * uBar) < p.μ * B :=
    (lt_div_iff₀ hden).1 hthird
  have hnum : p.ν * p.χ₀ * uBar < p.μ * B := by
    nlinarith
  have hquot : p.ν * p.χ₀ * uBar / B < p.μ :=
    (div_lt_iff₀ hB).2 (by simpa [mul_comm] using hnum)
  simpa [minimal2SignalCoefficient, B] using sub_pos.mpr hquot
/-- On one classical slice in the eventual box, the chemotaxis integral is
bounded by the constant box ratio times the signal-gradient energy. -/
theorem intervalDomain_minimal_signal_chemotaxis_integral_le
    {p : CM2Params} {T t uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hbeta : 1 ≤ p.β) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    (∫ y in (0 : ℝ)..1,
        intervalDomainLift (u t) y *
          (deriv (intervalDomainLift (v t)) y) ^ 2 /
            (1 + intervalDomainLift (v t) y) ^ p.β) ≤
      (uBar / (1 + vLower) ^ p.β) *
        (∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let Vx : ℝ → ℝ := deriv V
  let B : ℝ := (1 + vLower) ^ p.β
  have hUCont : ContinuousOn U (Icc (0 : ℝ) 1) := by
    simpa [U] using (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hVCont : ContinuousOn V (Icc (0 : ℝ) 1) := by
    simpa [V] using (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hVxCont : ContinuousOn Vx (Icc (0 : ℝ) 1) := by
    simpa [V, Vx] using
      intervalDomain_solution_v_deriv_lift_continuousOn_Icc hsol ht
  have hbasePos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < 1 + V y := by
    intro y hy
    have hv : 0 ≤ V y := by
      simpa [V, intervalDomainLift, hy] using
        hsol.v_nonneg (x := (⟨y, hy⟩ : intervalDomainPoint)) ht.1 ht.2
    linarith
  have hdenCont : ContinuousOn (fun y => (1 + V y) ^ p.β)
      (Icc (0 : ℝ) 1) :=
    (continuousOn_const.add hVCont).rpow_const
      (fun y hy => Or.inl (ne_of_gt (hbasePos y hy)))
  have hleftCont : ContinuousOn
      (fun y => U y * (Vx y) ^ 2 / (1 + V y) ^ p.β)
      (Icc (0 : ℝ) 1) :=
    (hUCont.mul (hVxCont.pow 2)).div hdenCont
      (fun y hy => ne_of_gt (Real.rpow_pos_of_pos (hbasePos y hy) _))
  have hrightCont : ContinuousOn
      (fun y => (uBar / B) * (Vx y) ^ 2) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (hVxCont.pow 2)
  have hleftInt : IntervalIntegrable
      (fun y => U y * (Vx y) ^ 2 / (1 + V y) ^ p.β)
      volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hleftCont
  have hrightInt : IntervalIntegrable
      (fun y => (uBar / B) * (Vx y) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hrightCont
  have hBPos : 0 < B := Real.rpow_pos_of_pos (by linarith) _
  have hpoint : ∀ y ∈ Icc (0 : ℝ) 1,
      U y * (Vx y) ^ 2 / (1 + V y) ^ p.β ≤
        (uBar / B) * (Vx y) ^ 2 := by
    intro y hy
    have hUPos : 0 < U y := by
      simpa [U, intervalDomainLift, hy] using
        hsol.u_pos_prime (x := (⟨y, hy⟩ : intervalDomainPoint)) ht.1 ht.2
    have hUUpper : U y ≤ uBar := by
      simpa [U, intervalDomainLift, hy] using
        hupper (⟨y, hy⟩ : intervalDomainPoint)
    have hVFloor : vLower ≤ V y := by
      simpa [V, intervalDomainLift, hy] using
        hfloor (⟨y, hy⟩ : intervalDomainPoint)
    have hbaseLe : 1 + vLower ≤ 1 + V y := by linarith
    have hdenLe : B ≤ (1 + V y) ^ p.β := by
      exact Real.rpow_le_rpow (by linarith) hbaseLe (by linarith)
    have hratio : U y / (1 + V y) ^ p.β ≤ uBar / B :=
      div_le_div₀ huBar.le hUUpper hBPos hdenLe
    calc
      U y * (Vx y) ^ 2 / (1 + V y) ^ p.β =
          (U y / (1 + V y) ^ p.β) * (Vx y) ^ 2 := by ring
      _ ≤ (uBar / B) * (Vx y) ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  have hmono := intervalIntegral.integral_mono_on
    (by norm_num : (0 : ℝ) ≤ 1) hleftInt hrightInt hpoint
  dsimp [U, V, Vx, B] at hmono ⊢
  rw [intervalIntegral.integral_const_mul] at hmono
  exact hmono
/-- Eventual-box absorption turns the exact PDE identity into a coercive
signal-energy slope estimate. -/
theorem intervalDomain_minimal_signal_energy_slope_le
    {p : CM2Params} {T t uStar vStar uBar vLower : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hbeta : 1 ≤ p.β) (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hupper : ∀ x : intervalDomainPoint, u t x ≤ uBar)
    (hfloor : ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    deriv (fun s => chemotaxisSignalEnergy intervalDomain p.μ vStar v s) t ≤
      -2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v t)) z) y) ^ 2) -
        2 * minimal2SignalCoefficient p uBar vLower *
          (∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  have hder := intervalDomain_minimal_signal_energy_hasDerivAt_pde
    ha0 hb0 hgamma heq hsol ht
  have hchem := intervalDomain_minimal_signal_chemotaxis_integral_le
    hsol ht hbeta huBar hvLower hupper hfloor
  have hscale : 0 ≤ 2 * p.ν * p.χ₀ := by
    exact mul_nonneg (mul_nonneg (by norm_num) p.hν.le) hchi.le
  have hscaled := mul_le_mul_of_nonneg_left hchem hscale
  rw [hder.deriv]
  unfold minimal2SignalCoefficient
  ring_nf at hscaled ⊢
  linarith
/-- At `γ = 1`, conserved population mass and the integrated elliptic
equation force the signal perturbation to have zero mean. -/
theorem intervalDomain_minimal_signal_mean_zero
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hmass : intervalDomain.integral (u t) = uStar) :
    (∫ y in (0 : ℝ)..1,
        intervalDomainLift (v t) y - vStar) = 0 := by
  have hchem := intervalDomain_chemical_mass_identity hsol ht.1 ht.2
  have hchem' :
      p.μ * (∫ y in (0 : ℝ)..1, intervalDomainLift (v t) y) =
        p.ν * (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y) := by
    simpa [hgamma] using hchem
  have hmassLift :
      (∫ y in (0 : ℝ)..1, intervalDomainLift (u t) y) = uStar := by
    simpa [intervalDomain, intervalDomainIntegral] using hmass
  rw [hmassLift] at hchem'
  have heqRel : p.μ * vStar = p.ν * uStar := by
    simpa [hgamma] using heq.elliptic_relation
  have hvMean :
      (∫ y in (0 : ℝ)..1, intervalDomainLift (v t) y) = vStar := by
    nlinarith [p.hμ, hchem']
  have hVInt : IntervalIntegrable (intervalDomainLift (v t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using
      (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  rw [intervalIntegral.integral_sub hVInt intervalIntegrable_const,
    hvMean, intervalIntegral.integral_const]
  norm_num [smul_eq_mul]
/-- Coarse unit-interval Poincare control for the `γ = 1` signal
perturbation with conserved equilibrium mass. -/
theorem intervalDomain_minimal_signal_poincare
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hmass : intervalDomain.integral (u t) = uStar) :
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) ^ 2) ≤
      ∫ y in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) y) ^ 2 := by
  let hsolM := isPaper2ClassicalSolution_intervalDomainM_of_m_eq_one p hm hsol
  let V : ℝ → ℝ := intervalDomainLift (v t)
  let F : ℝ → ℝ := liftRepr (v t)
  let Vx : ℝ → ℝ := deriv V
  have hV2 : ContDiffOn ℝ 2 V (Icc (0 : ℝ) 1) := by
    simpa [V] using (hsolM.regularity.2.2.2.2.1 t ht).2.1
  have hneu0 : derivWithin V (Icc (0 : ℝ) 1) 0 = 0 := by
    simpa [V] using derivWithin_left_zero hsolM ht.1 ht.2 v (Or.inr rfl)
  have hneu1 : derivWithin V (Icc (0 : ℝ) 1) 1 = 0 := by
    simpa [V] using derivWithin_right_zero hsolM ht.1 ht.2 v (Or.inr rfl)
  have hVx1 : ContDiffOn ℝ 1 Vx (Icc (0 : ℝ) 1) := by
    simpa [V, Vx] using deriv_lift_contDiffOn_one_Icc hV2 hneu0 hneu1
  have hFCont : ContinuousOn F (Icc (0 : ℝ) 1) :=
    (liftRepr_continuous hV2.continuousOn).continuousOn
  have hFDeriv : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt F (Vx y) y := by
    intro y hy
    simpa [F, V, Vx] using
      liftRepr_hasDerivAt_Icc_of_neumann hV2 hneu0 hneu1 y hy
  have hVxInt : IntervalIntegrable Vx volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [uIcc_of_le zero_le_one] using hVx1.continuousOn
  have hVxSqInt : IntervalIntegrable (fun y => (Vx y) ^ 2) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    have hsimpa := hVx1.continuousOn.pow 2; simp only [zero_le_one, uIcc_of_le] at hsimpa ⊢;
    exact hsimpa
  have hp := poincare_unit_interval_coarse
    hFCont hFDeriv hVxInt hVxSqInt
  have hmeanZero := intervalDomain_minimal_signal_mean_zero
    hgamma heq hsol ht hmass
  have hmean : (∫ y in (0 : ℝ)..1, F y) = vStar := by
    have hVInt : IntervalIntegrable V volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      simpa [uIcc_of_le zero_le_one, V] using
        (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
    have hdiff :
        (∫ y in (0 : ℝ)..1, V y - vStar) =
          (∫ y in (0 : ℝ)..1, V y) - vStar := by
      rw [intervalIntegral.integral_sub hVInt intervalIntegrable_const,
        intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
    have hVMean : (∫ y in (0 : ℝ)..1, V y) = vStar := by
      rw [hdiff] at hmeanZero
      linarith
    calc
      (∫ y in (0 : ℝ)..1, F y) = ∫ y in (0 : ℝ)..1, V y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le zero_le_one] at hy
        exact liftRepr_eq_on_Icc hy
      _ = vStar := hVMean
  calc
    (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) ^ 2) =
        ∫ y in (0 : ℝ)..1, (F y - vStar) ^ 2 := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le zero_le_one] at hy
      change (V y - vStar) ^ 2 = (F y - vStar) ^ 2
      rw [show F y = V y by exact liftRepr_eq_on_Icc hy]
    _ ≤ ∫ y in (0 : ℝ)..1, (Vx y) ^ 2 := by
      simpa [hmean] using hp
    _ = ∫ y in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) y) ^ 2 := by rfl
/-- Raw interval representation of the signal energy on a `γ = 1` slice. -/
theorem intervalDomain_minimal_signal_energy_eq_raw
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
      p.μ * (∫ y in (0 : ℝ)..1,
        (intervalDomainLift (v t) y - vStar) ^ 2) +
        ∫ y in (0 : ℝ)..1,
          (deriv (intervalDomainLift (v t)) y) ^ 2 := by
  have hpair := intervalDomain_chemotaxisSignalEnergy_eq_pairing
    hgamma heq hsol ht
  have helliptic := intervalDomain_minimal_signal_pairing_scaled
    hgamma heq hsol ht ht
  calc
    chemotaxisSignalEnergy intervalDomain p.μ vStar v t =
        p.ν * (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (u t) y - uStar) *
            (intervalDomainLift (v t) y - vStar)) := hpair
    _ = p.μ * (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (v t) y - vStar) *
            (intervalDomainLift (v t) y - vStar)) +
          ∫ y in (0 : ℝ)..1,
            deriv (intervalDomainLift (v t)) y *
              deriv (intervalDomainLift (v t)) y := helliptic
    _ = p.μ * (∫ y in (0 : ℝ)..1,
          (intervalDomainLift (v t) y - vStar) ^ 2) +
          ∫ y in (0 : ℝ)..1,
            (deriv (intervalDomainLift (v t)) y) ^ 2 := by
      have hvalue :
          (∫ y in (0 : ℝ)..1,
            (intervalDomainLift (v t) y - vStar) *
              (intervalDomainLift (v t) y - vStar)) =
            ∫ y in (0 : ℝ)..1,
              (intervalDomainLift (v t) y - vStar) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y _
        ring
      have hgradient :
          (∫ y in (0 : ℝ)..1,
            deriv (intervalDomainLift (v t)) y *
              deriv (intervalDomainLift (v t)) y) =
            ∫ y in (0 : ℝ)..1,
              (deriv (intervalDomainLift (v t)) y) ^ 2 := by
        apply intervalIntegral.integral_congr
        intro y _
        ring
      rw [hvalue, hgradient]
/-- The signal energy is controlled by `(μ+1)` times its gradient part on
every positive mass-constrained `γ = 1` slice. -/
theorem intervalDomain_minimal_signal_energy_control
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hm : p.m = 1) (hgamma : p.γ = 1)
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T)
    (hmass : intervalDomain.integral (u t) = uStar) :
    chemotaxisSignalEnergy intervalDomain p.μ vStar v t ≤
      (p.μ + 1) * (∫ y in (0 : ℝ)..1,
        (deriv (intervalDomainLift (v t)) y) ^ 2) := by
  have hpoincare := intervalDomain_minimal_signal_poincare
    hm hgamma heq hsol ht hmass
  have hscaled := mul_le_mul_of_nonneg_left hpoincare p.hμ.le
  have henergy := intervalDomain_minimal_signal_energy_eq_raw
    hgamma heq hsol ht
  rw [henergy]
  nlinarith
end
end Chemotaxis.Paper3
end

open Chemotaxis
open Chemotaxis.Paper3
open Filter MeasureTheory Set Topology
open scoped Interval Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.Poincare
open Chemotaxis.IntervalUnderIntegralLeibniz

theorem solution
    (p : CM2Params) (hm : p.m = 1)
    (ha0 : p.a = 0) (hb0 : p.b = 0) (hgamma : p.γ = 1)
    (hbeta : 1 ≤ p.β) {uStar vStar uBar vLower : ℝ}
    (heq : Paper3ConstantEquilibrium p uStar vStar)
    (huBar : 0 < uBar) (hvLower : 0 ≤ vLower)
    (hchi : 0 < p.χ₀)
    (hthreshold : p.χ₀ < chiMinimal2Formula p uBar vLower)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomain p u v)
    (hmass : HasEquilibriumMassOnPositiveTimes intervalDomain u uStar)
    (hupper : ∀ᶠ t : ℝ in atTop,
      intervalDomain.supNorm (u t) ≤ uBar)
    (hfloor : ∀ᶠ t : ℝ in atTop,
      ∀ x : intervalDomainPoint, vLower ≤ v t x) :
    ∃ s > 0, ∃ rate > 0, ∀ t, s ≤ t →
      chemotaxisSignalEnergy intervalDomain p.μ vStar v t ≤
        chemotaxisSignalEnergy intervalDomain p.μ vStar v s *
          Real.exp (-rate * (t - s)) := by
  let c : ℝ := minimal2SignalCoefficient p uBar vLower
  let K : ℝ := p.μ + 1
  have hc : 0 < c := by
    simpa [c] using minimal2SignalCoefficient_pos
      p huBar hvLower hthreshold
  have hK : 0 < K := by
    dsimp [K]
    linarith [p.hμ]
  rcases eventually_atTop.1 hupper with ⟨Tu, hTu⟩
  rcases eventually_atTop.1 hfloor with ⟨Tv, hTv⟩
  let Tbase : ℝ := max (max Tu Tv) 1
  have hTbase : 0 < Tbase :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTuLe : Tu ≤ Tbase :=
    (le_max_left Tu Tv).trans (le_max_left (max Tu Tv) 1)
  have hTvLe : Tv ≤ Tbase :=
    (le_max_right Tu Tv).trans (le_max_left (max Tu Tv) 1)
  have hboxAt : ∀ q : ℝ, Tbase ≤ q →
      ∃ hsol : IsPaper2ClassicalSolution intervalDomain p (q + 1) u v,
        q ∈ Ioo (0 : ℝ) (q + 1) ∧
        intervalDomain.integral (u q) = uStar ∧
        (∀ x : intervalDomainPoint, u q x ≤ uBar) ∧
        (∀ x : intervalDomainPoint, vLower ≤ v q x) := by
    intro q hq
    have hq0 : 0 < q := lt_of_lt_of_le hTbase hq
    have hH : 0 < q + 1 := by linarith
    let hsol := huv.classical (q + 1) hH
    have hqmem : q ∈ Ioo (0 : ℝ) (q + 1) := ⟨hq0, by linarith⟩
    have hsup : intervalDomain.supNorm (u q) ≤ uBar :=
      hTu q (hTuLe.trans hq)
    have hpoint : ∀ x : intervalDomainPoint, u q x ≤ uBar := by
      intro x
      have hx :=
        IntervalChiNegH1PhysicalResolverSupBounds.intervalDomainLift_le_supNorm_of_classical
          hsol hqmem x.property
      have hx' : u q x ≤ intervalDomain.supNorm (u q) := by
        simpa [intervalDomainLift, x.property] using hx
      exact hx'.trans hsup
    have hmassQ : intervalDomain.integral (u q) = uStar := by
      simpa [HasEquilibriumMassOnPositiveTimes, intervalDomain] using
        hmass q hq0
    exact ⟨hsol, hqmem, hmassQ, hpoint,
      hTv q (hTvLe.trans hq)⟩
  let E : ℝ → ℝ := fun r =>
    chemotaxisSignalEnergy intervalDomain p.μ vStar v (r + Tbase)
  let G : ℝ → ℝ := fun r => ∫ y in (0 : ℝ)..1,
    (deriv (intervalDomainLift (v (r + Tbase))) y) ^ 2
  have hderiv : ∀ r, 0 < r → HasDerivAt E (deriv E r) r := by
    intro r hr
    let q : ℝ := r + Tbase
    obtain ⟨hsol, hqmem, _hmassQ, _hpoint, _hVfloor⟩ :=
      hboxAt q (by dsimp [q]; linarith)
    have horig := intervalDomain_minimal_signal_energy_hasDerivAt_pde
      ha0 hb0 hgamma heq hsol hqmem
    have hinner : HasDerivAt (fun z : ℝ => z + Tbase) 1 r := by
      simpa using (hasDerivAt_id r).add_const Tbase
    have hcomp := horig.comp r hinner
    have hdiff : DifferentiableAt ℝ E r := by
      exact hcomp.differentiableAt
    exact hdiff.hasDerivAt
  have hdiss : ∀ r, 0 < r →
      (1 / 2 : ℝ) * deriv E r + c * G r ≤ 0 := by
    intro r hr
    let q : ℝ := r + Tbase
    obtain ⟨hsol, hqmem, _hmassQ, hpoint, hVfloor⟩ :=
      hboxAt q (by dsimp [q]; linarith)
    have horig := intervalDomain_minimal_signal_energy_hasDerivAt_pde
      ha0 hb0 hgamma heq hsol hqmem
    have hinner : HasDerivAt (fun z : ℝ => z + Tbase) 1 r := by
      simpa using (hasDerivAt_id r).add_const Tbase
    have hcomp := horig.comp r hinner
    have hslope := intervalDomain_minimal_signal_energy_slope_le
      ha0 hb0 hgamma heq hsol hqmem hbeta huBar hvLower hchi
        hpoint hVfloor
    rw [horig.deriv] at hslope
    have hLapNonneg : 0 ≤
        ∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v q)) z) y) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    have hslopeShift : deriv E r ≤
        -2 * (∫ y in (0 : ℝ)..1,
          (deriv (fun z => deriv (intervalDomainLift (v q)) z) y) ^ 2) -
          2 * c * G r := by
      calc
        deriv E r = _ := by (exact hcomp.deriv)
        _ ≤ -2 * (∫ y in (0 : ℝ)..1,
              (deriv (fun z => deriv (intervalDomainLift (v q)) z) y) ^ 2) -
            2 * c * G r := by
          simpa [G, q, c] using hslope
    linarith
  have hcontrol : ∀ r, 0 < r → E r ≤ K * G r := by
    intro r hr
    let q : ℝ := r + Tbase
    obtain ⟨hsol, hqmem, hmassQ, _hpoint, _hVfloor⟩ :=
      hboxAt q (by dsimp [q]; linarith)
    have h := intervalDomain_minimal_signal_energy_control
      hm hgamma heq hsol hqmem hmassQ
    simpa [E, G, K, q] using h
  have hdecay := energy_exponential_decay_of_dissipation_control
    hc hK hderiv hdiss hcontrol
  let s : ℝ := Tbase + 1
  let rate : ℝ := 2 * c / K
  have hs : 0 < s := by dsimp [s]; linarith
  have hrate : 0 < rate := by
    dsimp [rate]
    positivity
  refine ⟨s, hs, rate, hrate, ?_⟩
  intro t hst
  have htShift : 1 ≤ t - Tbase := by
    dsimp [s] at hst
    linarith
  have h := hdecay 1 (t - Tbase) zero_lt_one htShift
  dsimp [E] at h
  have hleftTime : t - Tbase + Tbase = t := by ring
  have honeTime : (1 : ℝ) + Tbase = s := by
    dsimp [s]
    ring
  have htimeDiff : t - Tbase - 1 = t - s := by
    dsimp [s]
    ring
  rw [hleftTime, honeTime, htimeDiff] at h
  simpa [rate] using h
