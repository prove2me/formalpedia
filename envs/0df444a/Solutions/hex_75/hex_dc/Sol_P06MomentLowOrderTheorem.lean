-- Prove2me | solution 1 for P06MomentLowOrderTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T02:05:47.391868+00:00
-- url     : https://prove2.me/submissions/f1086ed3-a7b1-4aec-b71a-c20660f46966

module
public import Definitions.hex_b8.hex_fc.Def_P06MomentLowOrder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases

@[expose] public section
set_option Elab.async false

-- Source: MomentGeneralDual.lean

/-! A conditional dual certificate for every moment order. This proves
optimality when the displayed threshold density is itself feasible; it does
not establish the feasibility or value of any proposed Chebyshev density. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentGeneralDual
open MeasureTheory

def moment (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, x^k * f x

def mass (f : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, |f x|

def Feasible (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f = T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def FeasibleBudget (m : ℕ) (T : ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (-1 : ℝ) 1, |f x| ≤ 1) ∧
  mass f ≤ T ∧
  (∀ k < m, moment f k = 0) ∧
  IntervalIntegrable f volume (-1) 1

def residual (m : ℕ) (a : Fin m → ℝ) (x : ℝ) : ℝ :=
  x^m - ∑ i : Fin m, a i * x^(i : ℕ)

def threshold (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) (x : ℝ) : ℝ :=
  if γ < residual m a x then 1 else if residual m a x < -γ then -1 else 0

def lag (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  residual m a x * f x - γ * |f x|

theorem threshold_bound (m : ℕ) (a : Fin m → ℝ) (γ x : ℝ) :
    |threshold m a γ x| ≤ 1 := by
  unfold threshold
  split_ifs <;> norm_num

theorem threshold_measurable (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) :
    Measurable (threshold m a γ) := by
  have hr : Continuous (residual m a) := by
    unfold residual
    fun_prop
  unfold threshold
  exact Measurable.ite (measurableSet_lt measurable_const hr.measurable) measurable_const
    (Measurable.ite (measurableSet_lt hr.measurable measurable_const)
      measurable_const measurable_const)

theorem threshold_integrable (m : ℕ) (a : Fin m → ℝ) (γ : ℝ) :
    IntervalIntegrable (threshold m a γ) volume (-1) 1 := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound ?_ (threshold_measurable m a γ).aestronglyMeasurable.restrict 1
  · exact Filter.Eventually.of_forall (fun x => by
      simpa only [Real.norm_eq_abs] using threshold_bound m a γ x)
  · simp

theorem threshold_feasible_of_mass_moments (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hmass : mass (threshold m a γ) = T)
    (hmoments : ∀ k < m, moment (threshold m a γ) k = 0) :
    Feasible m T (threshold m a γ) :=
  ⟨fun x _ => threshold_bound m a γ x, hmass, hmoments, threshold_integrable m a γ⟩

private theorem scalar {p γ y : ℝ} (hγ : 0 ≤ γ) (hy : |y| ≤ 1) :
    (p ≤ -γ → p*y-γ*|y| ≤ p*(-1)-γ*|(-1:ℝ)|) ∧
    (γ ≤ p → p*y-γ*|y| ≤ p*1-γ*|(1:ℝ)|) ∧
    (-γ ≤ p → p ≤ γ → p*y-γ*|y| ≤ p*0-γ*|(0:ℝ)|) := by
  have yl := (abs_le.mp hy).1
  have yr := (abs_le.mp hy).2
  refine ⟨fun h => ?_, fun h => ?_, fun l h => ?_⟩
  · rw [abs_neg, abs_one]
    nlinarith [mul_nonneg (by linarith : 0 ≤ -γ-p) (by linarith : 0 ≤ y+1),
      mul_le_mul_of_nonneg_left (neg_le_abs y) hγ]
  · rw [abs_one]
    nlinarith [mul_nonneg (by linarith : 0 ≤ p-γ) (by linarith : 0 ≤ 1-y),
      mul_le_mul_of_nonneg_left (le_abs_self y) hγ]
  · simp only [abs_zero, mul_zero, sub_self]
    rcases le_total 0 y with u | u
    · rw [abs_of_nonneg u]; nlinarith
    · rw [abs_of_nonpos u]; nlinarith

theorem threshold_pointwise (m : ℕ) (a : Fin m → ℝ) (γ x y : ℝ)
    (hγ : 0 ≤ γ) (hy : |y| ≤ 1) :
    residual m a x*y - γ*|y| ≤ lag m a γ (threshold m a γ) x := by
  obtain ⟨hn, hp, hz⟩ := scalar (p := residual m a x) hγ hy
  unfold lag threshold
  split_ifs with hpos hneg
  · exact hp (le_of_lt hpos)
  · exact hn (le_of_lt hneg)
  · exact hz (by linarith) (by linarith)

private theorem power_integrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)

private theorem lower_integrable {m : ℕ} (a : Fin m → ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun x => ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) volume (-1) 1 := by
  have hfun :
      (∑ i : Fin m, fun x => a i * (x^(i : ℕ)*f x)) =
        (fun x => ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) := by
    funext x
    simp only [Finset.sum_apply]
  have h := IntervalIntegrable.sum (Finset.univ : Finset (Fin m))
    (fun i _ => (power_integrable hf (i : ℕ)).const_mul (a i))
  rw [hfun] at h
  exact h

theorem lag_integrable {m : ℕ} (a : Fin m → ℝ) (γ : ℝ) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (lag m a γ f) volume (-1) 1 := by
  have e : lag m a γ f = fun x =>
      x^m*f x - (∑ i : Fin m, a i * (x^(i : ℕ)*f x)) - γ*|f x| := by
    funext x
    simp only [lag, residual, sub_mul, Finset.sum_mul, mul_assoc]
  rw [e]
  exact ((power_integrable hf m).sub (lower_integrable a hf)).sub (hf.abs.const_mul γ)

theorem lag_integral {m : ℕ} (a : Fin m → ℝ) (γ : ℝ) {T : ℝ}
    {f : ℝ → ℝ} (hf : Feasible m T f) :
    (∫ x in (-1 : ℝ)..1, lag m a γ f x) = moment f m - γ*T := by
  obtain ⟨_, hmass, hzero, hint⟩ := hf
  have e : lag m a γ f = fun x =>
      x^m*f x - (∑ i : Fin m, a i * (x^(i : ℕ)*f x)) - γ*|f x| := by
    funext x
    simp only [lag, residual, sub_mul, Finset.sum_mul, mul_assoc]
  have hsum : (∫ x in (-1 : ℝ)..1, ∑ i : Fin m, a i * (x^(i : ℕ)*f x)) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
      apply Finset.sum_eq_zero
      intro i _
      rw [show (∫ x in (-1 : ℝ)..1, x^(i : ℕ)*f x) = 0 from hzero i i.isLt, mul_zero]
    · intro i _
      exact (power_integrable hint i).const_mul (a i)
  rw [e, intervalIntegral.integral_sub ((power_integrable hint m).sub (lower_integrable a hint))
      (hint.abs.const_mul γ),
      intervalIntegral.integral_sub (power_integrable hint m) (lower_integrable a hint),
      hsum, sub_zero, intervalIntegral.integral_const_mul]
  change moment f m - γ * mass f = _
  rw [hmass]

private theorem compare {m : ℕ} (a : Fin m → ℝ) {γ T : ℝ}
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    {f : ℝ → ℝ} (hf : Feasible m T f) :
    moment f m ≤ moment (threshold m a γ) m := by
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (lag_integrable a γ hf.2.2.2) (lag_integrable a γ hz.2.2.2)
    (fun x hx => threshold_pointwise m a γ x (f x) hγ
      (hf.1 x ⟨hx.1.le, hx.2.le⟩))
  rw [lag_integral a γ hf, lag_integral a γ hz] at h
  linarith

private theorem moment_neg (f : ℝ → ℝ) (k : ℕ) :
    moment (fun x => -f x) k = -moment f k := by
  simp only [moment, mul_neg, intervalIntegral.integral_neg]

private theorem feasible_neg {m : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (hf : Feasible m T f) : Feasible m T (fun x => -f x) := by
  refine ⟨fun x hx => by simpa using hf.1 x hx, ?_, fun k hk => ?_, hf.2.2.2.neg⟩
  · simpa [mass] using hf.2.1
  · rw [moment_neg, hf.2.2.1 k hk, neg_zero]

/-- A feasible signed-threshold density attains the absolute-moment optimum.
The hypotheses explicitly require all lower moments and the mass constraint;
they do not assume optimality. -/
theorem feasible_threshold_is_optimal (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    (f : ℝ → ℝ) (hf : Feasible m T f) :
    |moment f m| ≤ moment (threshold m a γ) m := by
  have hpos := compare a hγ hz hf
  have hneg := compare a hγ hz (feasible_neg hf)
  rw [moment_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

private theorem compare_budget {m : ℕ} (a : Fin m → ℝ) {γ T : ℝ}
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    {f : ℝ → ℝ} (hf : FeasibleBudget m T f) :
    moment f m ≤ moment (threshold m a γ) m := by
  have hactual : Feasible m (mass f) f := ⟨hf.1, rfl, hf.2.2⟩
  have h := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (-1 : ℝ) ≤ 1)
    (lag_integrable a γ hf.2.2.2) (lag_integrable a γ hz.2.2.2)
    (fun x hx => threshold_pointwise m a γ x (f x) hγ
      (hf.1 x ⟨hx.1.le, hx.2.le⟩))
  rw [lag_integral a γ hactual, lag_integral a γ hz] at h
  have hmass := mul_le_mul_of_nonneg_left hf.2.1 hγ
  linarith

private theorem feasibleBudget_neg {m : ℕ} {T : ℝ} {f : ℝ → ℝ}
    (hf : FeasibleBudget m T f) : FeasibleBudget m T (fun x => -f x) := by
  refine ⟨fun x hx => by simpa using hf.1 x hx, ?_, fun k hk => ?_, hf.2.2.2.neg⟩
  · simpa [mass] using hf.2.1
  · rw [moment_neg, hf.2.2.1 k hk, neg_zero]

/-- A feasible threshold using all the budget is optimal even against
competitors allowed to use less than the available mass. -/
theorem feasible_threshold_budget_is_optimal (m : ℕ) (a : Fin m → ℝ) (γ T : ℝ)
    (hγ : 0 ≤ γ) (hz : Feasible m T (threshold m a γ))
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m a γ) m := by
  have hpos := compare_budget a hγ hz hf
  have hneg := compare_budget a hγ hz (feasibleBudget_neg hf)
  rw [moment_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

end TwelveSeats.MomentGeneralDual

-- Source: LightweightPowerIntegral.lean

/-! A lightweight proof of the interval power integral, avoiding the broad
special-functions integration import. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.LightweightPowerIntegral
open MeasureTheory

theorem integral_pow (u v : ℝ) (k : ℕ) :
    (∫ x in u..v, x^k) = (v^(k+1)-u^(k+1))/((k:ℝ)+1) := by
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => t^(k+1)/((k:ℝ)+1)) (x^k) x := by
    intro x
    simpa [Nat.cast_add, Nat.cast_one, hk] using
      (hasDerivAt_pow (k+1) x).div_const ((k:ℝ)+1)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hderiv x) ((continuous_id.pow k).intervalIntegrable u v)
  simpa only [sub_div] using heq

end TwelveSeats.LightweightPowerIntegral

-- Source: MomentTwoCandidate.lean

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentOrderTwo
open MeasureTheory TwelveSeats.MomentGeneralDual

def b (κ : ℝ) := (1-κ)/2
def c (κ : ℝ) := (1+κ)/2
def coeff (κ : ℝ) (i : Fin 2) := if i = 0 then (1+κ^2)/4 else 0
def candidate (κ : ℝ) : ℝ → ℝ := threshold 2 (coeff κ) (κ/2)

theorem candidate_two (κ x : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    candidate κ x = if c κ < |x| then 1 else if |x| < b κ then -1 else 0 := by
  have hb : 0 ≤ b κ := by unfold b; linarith
  have hc : 0 ≤ c κ := by unfold c; linarith
  have hx : 0 ≤ |x| := abs_nonneg x
  have hx2 : |x|^2 = x^2 := sq_abs x
  have hr : TwelveSeats.MomentGeneralDual.residual 2 (coeff κ) x = x^2-(1+κ^2)/4 := by
    norm_num [TwelveSeats.MomentGeneralDual.residual, coeff, Fin.sum_univ_two]
  have hp : κ/2 < TwelveSeats.MomentGeneralDual.residual 2 (coeff κ) x ↔ c κ < |x| := by
    rw [hr]
    unfold c
    constructor <;> intro h <;> nlinarith [sq_nonneg (|x|-(1+κ)/2)]
  have hn : TwelveSeats.MomentGeneralDual.residual 2 (coeff κ) x < -(κ/2) ↔ |x| < b κ := by
    rw [hr]
    unfold b
    constructor <;> intro h <;> nlinarith [sq_nonneg (|x|-(1-κ)/2)]
  simp only [candidate, threshold, hp, hn]

def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1:ℝ))
def band (κ x : ℝ) := box (c κ) 1 x + box (-1) (-c κ) x - box (-b κ) (b κ) x

theorem parameter_bounds (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    0 ≤ b κ ∧ b κ ≤ c κ ∧ c κ ≤ 1 ∧ b κ+c κ=1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [b, c] <;> linarith

theorem band_match (κ x : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1)
    (hx : x ∈ Set.Ioc (-1:ℝ) 1) (h1 : x ≠ -c κ) (h2 : x ≠ b κ) :
    candidate κ x = band κ x := by
  obtain ⟨hb, hbc, hc, _⟩ := parameter_bounds κ hk hk1
  have hcpos : 0 < c κ := by unfold c; linarith
  rcases hx with ⟨hl, hu⟩
  rw [candidate_two κ x hk hk1]
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    have hleft : ¬(-1 < x ∧ x ≤ -c κ) := by intro h; linarith [h.2]
    simp only [if_neg hleft, add_zero]
    by_cases hpos : c κ < x
    · have hright : c κ < x ∧ x ≤ 1 := ⟨hpos, hu⟩
      have hmid : ¬(-b κ < x ∧ x ≤ b κ) := by intro h; linarith [h.2]
      simp [hpos, hright, hmid]
    · have hright : ¬(c κ < x ∧ x ≤ 1) := by intro h; exact hpos h.1
      by_cases hmid : x < b κ
      · have hcenter : -b κ < x ∧ x ≤ b κ := by constructor <;> linarith
        simp [hpos, hright, hmid, hcenter]
      · have hcenter : ¬(-b κ < x ∧ x ≤ b κ) := by
          intro h
          have : x = b κ := by linarith [h.2]
          exact h2 this
        simp [hpos, hright, hmid, hcenter]
  · rw [abs_of_nonpos hx]
    have hright : ¬(c κ < x ∧ x ≤ 1) := by intro h; linarith [h.1]
    simp only [if_neg hright, zero_add]
    by_cases hpos : c κ < -x
    · have hleft : -1 < x ∧ x ≤ -c κ := by constructor <;> linarith
      have hmid : ¬(-b κ < x ∧ x ≤ b κ) := by intro h; linarith [h.1]
      simp [hpos, hleft, hmid]
    · have hleft : ¬(-1 < x ∧ x ≤ -c κ) := by
        intro h
        have : x = -c κ := by linarith [h.2]
        exact h1 this
      by_cases hmid : -x < b κ
      · have hcenter : -b κ < x ∧ x ≤ b κ := by constructor <;> linarith
        simp [hpos, hleft, hmid, hcenter]
      · have hcenter : ¬(-b κ < x ∧ x ≤ b κ) := by intro h; linarith [h.1]
        simp [hpos, hleft, hmid, hcenter]

theorem band_abs (κ x : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    |band κ x| = box (c κ) 1 x + box (-1) (-c κ) x + box (-b κ) (b κ) x := by
  obtain ⟨hb, hbc, hc, _⟩ := parameter_bounds κ hk hk1
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  split_ifs <;> norm_num at * <;> (try simp_all) <;> linarith

theorem candidate_band_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1)
    (g : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, g x * candidate κ x) =
      ∫ x in (-1:ℝ)..1, g x * band κ x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-c κ), volume.ae_ne (b κ)] with x h1 h2 hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi h1 h2]

theorem candidate_abs_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = ∫ x in (-1:ℝ)..1, |band κ x| := by
  unfold mass
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-c κ), volume.ae_ne (b κ)] with x h1 h2 hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi h1 h2]

theorem boxInt (u v : ℝ) : IntervalIntegrable (box u v) volume (-1) 1 :=
  intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
theorem pw {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)
end TwelveSeats.MomentOrderTwo

-- Source: MomentOrderTwo.lean

/-! The second-order instance of the continuous bounded-moment optimization.
The proof does not assert the all-order statement. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentOrderTwo
open MeasureTheory TwelveSeats.MomentGeneralDual

private theorem integrateBox {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) (k : ℕ) :
    (∫ x in (-1:ℝ)..1, x^k * box u v x) =
      (v^(k+1)-u^(k+1))/((k:ℝ)+1) := by
  have h : (fun x => x^k * box u v x) = (Set.Ioc u v).indicator (fun x => x^k) := by
    funext x; by_cases e : x ∈ Set.Ioc u v <;> simp [box,e]
  have sub := Set.Ioc_subset_Ioc hl hr
  rw [h, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub, ← intervalIntegral.integral_of_le hu,
    TwelveSeats.LightweightPowerIntegral.integral_pow]

private theorem mass_exact (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = 2*(1-κ) := by
  obtain ⟨hb, hbc, hc, e⟩ := parameter_bounds κ hk hk1
  rw [candidate_abs_integral κ hk hk1]
  have hfun : (fun x => |band κ x|) =
      (fun x => box (c κ) 1 x + box (-1) (-c κ) x + box (-b κ) (b κ) x) :=
    funext (fun x => band_abs κ x hk hk1)
  rw [hfun, intervalIntegral.integral_add ((boxInt _ _).add (boxInt _ _)) (boxInt _ _),
    intervalIntegral.integral_add (boxInt _ _) (boxInt _ _)]
  have h1 := integrateBox (show -1 ≤ c κ by linarith) hc le_rfl 0
  have h2 := integrateBox (show (-1:ℝ) ≤ -1 by rfl) (show -1 ≤ -c κ by linarith)
    (show -c κ ≤ 1 by linarith) 0
  have h3 := integrateBox (show -1 ≤ -b κ by linarith) (show -b κ ≤ b κ by linarith)
    (show b κ ≤ 1 by linarith) 0
  norm_num at h1 h2 h3
  rw [h1,h2,h3]
  unfold b c
  ring

private theorem candidate_moment (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) (k : ℕ) :
    moment (candidate κ) k =
      (1^(k+1)-(c κ)^(k+1))/((k:ℝ)+1) +
      ((-c κ)^(k+1)-(-1)^(k+1))/((k:ℝ)+1) -
      ((b κ)^(k+1)-(-b κ)^(k+1))/((k:ℝ)+1) := by
  obtain ⟨hb, hbc, hc, e⟩ := parameter_bounds κ hk hk1
  unfold moment
  rw [candidate_band_integral κ hk hk1 (fun x => x^k)]
  simp only [band, mul_sub, mul_add]
  rw [intervalIntegral.integral_sub ((pw (boxInt _ _) k).add (pw (boxInt _ _) k))
      (pw (boxInt _ _) k),
    intervalIntegral.integral_add (pw (boxInt _ _) k) (pw (boxInt _ _) k),
    integrateBox (show -1 ≤ c κ by linarith) hc le_rfl,
    integrateBox le_rfl (show -1 ≤ -c κ by linarith) (show -c κ ≤ 1 by linarith),
    integrateBox (show -1 ≤ -b κ by linarith) (show -b κ ≤ b κ by linarith)
      (show b κ ≤ 1 by linarith)]

theorem second_order_full_budget (T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 2) :
    ∃ z : ℝ → ℝ, Feasible 2 T z ∧ moment z 2 = T/2-T^2/8 ∧
      ∀ f, FeasibleBudget 2 T f → |moment f 2| ≤ moment z 2 := by
  let κ := 1-T/2
  have hk : 0 ≤ κ := by dsimp [κ]; linarith
  have hk1 : κ ≤ 1 := by dsimp [κ]; linarith
  have hm : mass (candidate κ) = T := by
    rw [mass_exact κ hk hk1]
    dsimp [κ]; ring
  have hz : Feasible 2 T (candidate κ) := by
    apply threshold_feasible_of_mass_moments
    · exact hm
    · intro k hk'
      change moment (candidate κ) k = 0
      rw [candidate_moment κ hk hk1 k]
      interval_cases k <;> norm_num <;> simp only [b, c] <;> ring
  refine ⟨candidate κ, hz, ?_, ?_⟩
  · rw [candidate_moment κ hk hk1 2]
    norm_num
    unfold b c κ
    ring
  · intro f hf
    exact feasible_threshold_budget_is_optimal 2 (coeff κ) (κ/2) T (by positivity) hz f hf

end TwelveSeats.MomentOrderTwo

-- Source: MomentOrderOne.lean

/-! The first-order full-budget instance of the all-order candidate. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentOrderOne
open MeasureTheory TwelveSeats.MomentGeneralDual

def candidate (κ : ℝ) : ℝ → ℝ := threshold 1 (fun _ => 0) κ
def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1:ℝ))
def band (κ x : ℝ) := box κ 1 x - box (-1) (-κ) x

private theorem candidate_one (κ x : ℝ) :
    candidate κ x = if κ < x then 1 else if x < -κ then -1 else 0 := by
  simp [candidate, threshold, TwelveSeats.MomentGeneralDual.residual]

private theorem candidate_odd (κ x : ℝ) (hk : 0 ≤ κ) :
    candidate κ (-x) = -candidate κ x := by
  rw [candidate_one, candidate_one]
  split_ifs <;> norm_num <;> linarith

private theorem candidate_zero_moment (κ : ℝ) (hk : 0 ≤ κ) :
    moment (candidate κ) 0 = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := (1:ℝ))
    (fun x => candidate κ x)
  simp only [neg_neg] at h
  simp_rw [candidate_odd κ _ hk, intervalIntegral.integral_neg] at h
  unfold moment
  simp only [pow_zero, one_mul]
  linarith

private theorem band_match (κ x : ℝ) (hk : 0 ≤ κ) (_hk1 : κ ≤ 1)
    (hx : x ∈ Set.Ioc (-1:ℝ) 1) (hne : x ≠ -κ) :
    candidate κ x = band κ x := by
  rw [candidate_one]
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  rcases hx with ⟨hl, hu⟩
  rcases lt_or_gt_of_ne hne with hn | hn <;>
    split_ifs <;> norm_num at * <;> (try simp_all) <;> linarith

private theorem band_abs (κ x : ℝ) (hk : 0 ≤ κ) (_hk1 : κ ≤ 1) :
    |band κ x| = box κ 1 x + box (-1) (-κ) x := by
  unfold band box
  simp only [Set.indicator, Set.mem_Ioc]
  split_ifs <;> norm_num at * <;> linarith

private theorem candidate_band_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1)
    (g : ℝ → ℝ) :
    (∫ x in (-1:ℝ)..1, g x * candidate κ x) =
      ∫ x in (-1:ℝ)..1, g x * band κ x := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-κ)] with x hne hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi hne]

private theorem candidate_abs_integral (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = ∫ x in (-1:ℝ)..1, |band κ x| := by
  unfold mass
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (-κ)] with x hne hx
  have hxi : x ∈ Set.Ioc (-1:ℝ) 1 := by
    simpa [Set.uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] using hx
  rw [band_match κ x hk hk1 hxi hne]

private theorem boxInt (u v : ℝ) : IntervalIntegrable (box u v) volume (-1) 1 :=
  intervalIntegrable_iff.mpr ((integrableOn_const (by simp)).indicator measurableSet_Ioc)
private theorem pw {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-1) 1) (k : ℕ) :
    IntervalIntegrable (fun x => x^k*f x) volume (-1) 1 :=
  hf.continuousOn_mul (by fun_prop)
private theorem integral_linear (u v : ℝ) :
    (∫ x in u..v, x) = (v^2-u^2)/2 := by
  have h := intervalIntegral.integral_comp_sub_left (a := u) (b := v)
    (fun x : ℝ => x) (u+v)
  have hu : u+v-v = u := by ring
  have hv : u+v-u = v := by ring
  simp only [hu, hv] at h
  have hs := intervalIntegral.integral_sub (μ := volume) (f := fun _ : ℝ => u+v)
    (g := fun x : ℝ => x) intervalIntegrable_const (continuous_id.intervalIntegrable u v)
  rw [intervalIntegral.integral_const] at hs
  simp only [smul_eq_mul] at hs
  rw [hs] at h
  nlinarith

private theorem integrateBox0 {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) :
    (∫ x in (-1:ℝ)..1, box u v x) = v-u := by
  have sub := Set.Ioc_subset_Ioc hl hr
  unfold box
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_const]
  simp [smul_eq_mul]

private theorem integrateBox1 {u v : ℝ} (hl : -1 ≤ u) (hu : u ≤ v) (hr : v ≤ 1) :
    (∫ x in (-1:ℝ)..1, x * box u v x) = (v^2-u^2)/2 := by
  have h : (fun x => x * box u v x) = (Set.Ioc u v).indicator (fun x => x) := by
    funext x; by_cases e : x ∈ Set.Ioc u v <;> simp [box,e]
  have sub := Set.Ioc_subset_Ioc hl hr
  rw [h, intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    MeasureTheory.integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_self_of_subset_left sub, ← intervalIntegral.integral_of_le hu, integral_linear]

theorem candidate_mass (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    mass (candidate κ) = 2*(1-κ) := by
  rw [candidate_abs_integral κ hk hk1]
  have hfun : (fun x => |band κ x|) = (fun x => box κ 1 x + box (-1) (-κ) x) :=
    funext (fun x => band_abs κ x hk hk1)
  rw [hfun, intervalIntegral.integral_add (boxInt _ _) (boxInt _ _)]
  have h1 := integrateBox0 (show -1 ≤ κ by linarith) hk1 le_rfl
  have h2 := integrateBox0 (show (-1:ℝ) ≤ -1 by rfl) (show -1 ≤ -κ by linarith)
    (show -κ ≤ 1 by linarith)
  norm_num at h1 h2
  rw [h1,h2]
  ring

theorem candidate_first_moment (κ : ℝ) (hk : 0 ≤ κ) (hk1 : κ ≤ 1) :
    moment (candidate κ) 1 = 1-κ^2 := by
  unfold moment
  rw [candidate_band_integral κ hk hk1 (fun x => x^1)]
  simp only [band, mul_sub]
  rw [intervalIntegral.integral_sub (pw (boxInt _ _) 1) (pw (boxInt _ _) 1)]
  have h1 := integrateBox1 (show -1 ≤ κ by linarith) hk1 le_rfl
  have h2 := integrateBox1 (show (-1:ℝ) ≤ -1 by rfl) (show -1 ≤ -κ by linarith)
    (show -κ ≤ 1 by linarith)
  norm_num at h1 h2
  simp only [pow_one]
  rw [h1,h2]
  ring

/-- Exact first-moment optimum under a total-variation budget, with attainment.
The all-order theorem is not asserted here. -/
theorem first_order_full_budget (T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 2) :
    ∃ z : ℝ → ℝ, Feasible 1 T z ∧ moment z 1 = T-T^2/4 ∧
      ∀ f, FeasibleBudget 1 T f → |moment f 1| ≤ moment z 1 := by
  let κ := 1-T/2
  have hk : 0 ≤ κ := by dsimp [κ]; linarith
  have hk1 : κ ≤ 1 := by dsimp [κ]; linarith
  have hm : mass (candidate κ) = T := by
    rw [candidate_mass κ hk hk1]
    dsimp [κ]; ring
  have hz : Feasible 1 T (candidate κ) := by
    apply threshold_feasible_of_mass_moments
    · exact hm
    · intro k hk'
      have k0 : k = 0 := by omega
      subst k
      exact candidate_zero_moment κ hk
  refine ⟨candidate κ, hz, ?_, ?_⟩
  · rw [candidate_first_moment κ hk hk1]
    dsimp [κ]; ring
  · intro f hf
    exact feasible_threshold_budget_is_optimal 1 (fun _ => 0) κ T hk hz f hf

end TwelveSeats.MomentOrderOne
theorem solution (T : ℝ) (hT : 0 ≤ T) (hT2 : T ≤ 2) :
    P06LowMoments.Sharp 1 T (T-T^2/4) ∧
    P06LowMoments.Sharp 2 T (T/2-T^2/8) := by
  obtain ⟨f, hf, hv, hupper⟩ := TwelveSeats.MomentOrderOne.first_order_full_budget T hT hT2
  obtain ⟨g, hg, hw, hupper2⟩ := TwelveSeats.MomentOrderTwo.second_order_full_budget T hT hT2
  constructor
  · refine ⟨⟨f, hf, hv⟩, ?_⟩
    intro q hq
    change |TwelveSeats.MomentGeneralDual.moment q 1| ≤ T-T^2/4
    simpa [hv] using hupper q hq
  · refine ⟨⟨g, hg, hw⟩, ?_⟩
    intro q hq
    change |TwelveSeats.MomentGeneralDual.moment q 2| ≤ T/2-T^2/8
    simpa [hw] using hupper2 q hq

#print axioms solution
