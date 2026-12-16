-- Prove2me | solution 1 for P06MomentLevelRootsTheorem
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T23:47:14.728689+00:00
-- url     : https://prove2.me/submissions/23b47dc8-b43a-4dde-9db7-bee8f394934f

module
public import Definitions.hex_59.hex_25.Def_P06MomentLevelRoots
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Splits
public import Lean.Elab.Tactic.Omega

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

-- Source: MomentBandSupport.lean

/-! Threshold nesting for the cubic continuous moment optimizer's four-band
construction. This does not yet establish higher-order Chebyshev results. -/

noncomputable section
namespace TwelveSeats.MomentBandSupport

def BandSet (b c w : ℝ) : Set ℝ :=
  {x | (w < x ∧ x ≤ 1) ∨ (-c < x ∧ x ≤ -b) ∨
       (-1 < x ∧ x ≤ -w) ∨ (b < x ∧ x ≤ c)}

def box (u v : ℝ) := (Set.Ioc u v).indicator (fun _ => (1 : ℝ))
def band (b c w : ℝ) := fun x =>
  box w 1 x + box (-c) (-b) x - box (-1) (-w) x - box b c x

theorem band_support (b c w : ℝ) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hcw : c ≤ w) (hw : w ≤ 1) :
    {x | band b c w x ≠ 0} = BandSet b c w := by
  ext x
  simp only [Set.mem_setOf_eq]
  unfold band box BandSet
  simp only [Set.mem_setOf_eq, Set.indicator, Set.mem_Ioc]
  split_ifs <;> norm_num at * <;> simp_all <;> linarith

/-- Convexity of the squared threshold expression rules out loss of support.
No root enumeration or differentiability assumption is needed. -/
theorem threshold_monotone (a b k₁ k₂ : ℝ) (hab : |a-b| ≤ 2)
    (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ < |a-k₁^2*b|) :
    2*k₂ < |a-k₂^2*b| := by
  have hk₁0 : 0 ≤ k₁ := le_trans hk₂ hk
  have hk₁lt : k₁ < 1 := by
    by_contra hn
    have e : k₁ = 1 := by linarith
    subst k₁
    norm_num at active
    linarith
  have hbound : (a-b)^2 - 4 ≤ 0 := by
    have hmul : 0 ≤ (2-|a-b|)*(2+|a-b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-b); linarith)
    have heq : |a-b|^2 = (a-b)^2 := sq_abs (a-b)
    nlinarith
  have hq₁ : 0 < (a-k₁^2*b)^2 - 4*k₁^2 := by
    have hmul : 0 < (|a-k₁^2*b|-2*k₁)*(|a-k₁^2*b|+2*k₁) :=
      mul_pos (by linarith) (by have := abs_nonneg (a-k₁^2*b); linarith)
    have heq : |a-k₁^2*b|^2 = (a-k₁^2*b)^2 := sq_abs (a-k₁^2*b)
    nlinarith
  by_contra hn
  have hq₂ : (a-k₂^2*b)^2 - 4*k₂^2 ≤ 0 := by
    have hmul : 0 ≤ (2*k₂-|a-k₂^2*b|)*(2*k₂+|a-k₂^2*b|) :=
      mul_nonneg (by linarith) (by have := abs_nonneg (a-k₂^2*b); linarith)
    have heq : |a-k₂^2*b|^2 = (a-k₂^2*b)^2 := sq_abs (a-k₂^2*b)
    nlinarith
  have hdiff : 0 ≤ k₁^2-k₂^2 := by nlinarith [sq_nonneg (k₁-k₂)]
  have hone₁ : 0 ≤ 1-k₁^2 := by nlinarith [sq_nonneg (1-k₁)]
  have hone₂ : 0 < 1-k₂^2 := by nlinarith [sq_nonneg (1-k₂)]
  have hleft : 0 < (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) := mul_pos hone₂ hq₁
  have hfirst : (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hone₁ hq₂
  have hsecond : (k₁^2-k₂^2)*((a-b)^2-4) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hdiff hbound
  have hthird : 0 ≤ b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg b) (le_of_lt hone₂)) hdiff) hone₁
  have ident :
      (1-k₂^2)*((a-k₁^2*b)^2-4*k₁^2) =
      (1-k₁^2)*((a-k₂^2*b)^2-4*k₂^2) +
      (k₁^2-k₂^2)*((a-b)^2-4) -
      b^2*(1-k₂^2)*(k₁^2-k₂^2)*(1-k₁^2) := by ring
  linarith

/-- The reported Chebyshev threshold sets nest for every integer order,
including every positive moment order. -/
theorem chebyshev_support_nesting (m : ℤ) (x k₁ k₂ : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ k₂) (hk : k₂ ≤ k₁) (hk₁ : k₁ ≤ 1)
    (active : 2*k₁ <
      |(Polynomial.Chebyshev.U ℝ m).eval x -
        k₁^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x|) :
    2*k₂ < |(Polynomial.Chebyshev.U ℝ m).eval x -
      k₂^2*(Polynomial.Chebyshev.U ℝ (m-2)).eval x| := by
  have hpoly : 2 * Polynomial.Chebyshev.T ℝ m =
      Polynomial.Chebyshev.U ℝ m - Polynomial.Chebyshev.U ℝ (m-2) := by
    simpa using Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ (m-2)
  have heval : 2*(Polynomial.Chebyshev.T ℝ m).eval x =
      (Polynomial.Chebyshev.U ℝ m).eval x -
        (Polynomial.Chebyshev.U ℝ (m-2)).eval x := by
    have h := congrArg (fun p : Polynomial ℝ => p.eval x) hpoly
    simpa using h
  have hT : |(Polynomial.Chebyshev.T ℝ m).eval x| ≤ 1 := by
    have h := abs_le.mp hx
    rw [← Real.cos_arccos h.1 h.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  apply threshold_monotone _ _ k₁ k₂ ?_ hk₂ hk hk₁ active
  rw [← heval, abs_mul]
  norm_num
  linarith

theorem parameter_monotone (b₁ b₂ w₁ w₂ : ℝ)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hbb : b₂ ≤ b₁)
    (hw₁ : 2*b₁ ≤ w₁) (hw₂ : 2*b₂ ≤ w₂)
    (he₁ : 2*w₁*(w₁-b₁) = 1) (he₂ : 2*w₂*(w₂-b₂) = 1) :
    w₂ ≤ w₁ ∧ w₁-b₁ ≤ w₂-b₂ := by
  have hw₁p : 0 < w₁ := by nlinarith
  have hw₂p : 0 < w₂ := by nlinarith
  have hc₁ : 0 ≤ w₁-b₁ := by linarith
  have hw : w₂ ≤ w₁ := by
    by_contra hn
    have hpos : 0 < (w₂-w₁)*(w₁+w₂-b₁) :=
      mul_pos (by linarith) (by linarith)
    have hnonneg : 0 ≤ (b₁-b₂)*w₂ :=
      mul_nonneg (by linarith) (le_of_lt hw₂p)
    nlinarith
  refine ⟨hw, ?_⟩
  by_contra hn
  have hpos : 0 < w₂*((w₁-b₁)-(w₂-b₂)) :=
    mul_pos hw₂p (by linarith)
  have hnonneg : 0 ≤ (w₁-w₂)*(w₁-b₁) :=
    mul_nonneg (by linarith) hc₁
  nlinarith

theorem bandSet_mono (b₁ b₂ c₁ c₂ w₁ w₂ : ℝ)
    (hb : b₂ ≤ b₁) (hc : c₁ ≤ c₂) (hw : w₂ ≤ w₁) :
    BandSet b₁ c₁ w₁ ⊆ BandSet b₂ c₂ w₂ := by
  intro x hx
  rcases hx with hx | hx | hx | hx
  · exact Or.inl ⟨by linarith [hx.1], hx.2⟩
  · exact Or.inr (Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hx.1, by linarith [hx.2]⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩))

theorem optimal_bandSet_mono (t₁ t₂ w₁ w₂ : ℝ)
    (ht₂ : t₂ ≤ 2) (ht : t₁ ≤ t₂)
    (hw₁ : 2*((1-t₁/2)/2) ≤ w₁)
    (hw₂ : 2*((1-t₂/2)/2) ≤ w₂)
    (he₁ : 2*w₁*(w₁-(1-t₁/2)/2) = 1)
    (he₂ : 2*w₂*(w₂-(1-t₂/2)/2) = 1) :
    BandSet ((1-t₁/2)/2) (w₁-(1-t₁/2)/2) w₁ ⊆
      BandSet ((1-t₂/2)/2) (w₂-(1-t₂/2)/2) w₂ := by
  have hp := parameter_monotone ((1-t₁/2)/2) ((1-t₂/2)/2) w₁ w₂
    (by linarith) (by linarith) (by linarith) hw₁ hw₂ he₁ he₂
  exact bandSet_mono _ _ _ _ _ _ (by linarith) hp.2 hp.1

theorem optimal_band_support_mono (t₁ t₂ w₁ w₂ : ℝ)
    (ht₂ : t₂ ≤ 2) (ht : t₁ ≤ t₂)
    (hw₁ : 2*((1-t₁/2)/2) ≤ w₁) (hupper₁ : w₁ ≤ 1)
    (hw₂ : 2*((1-t₂/2)/2) ≤ w₂) (hupper₂ : w₂ ≤ 1)
    (he₁ : 2*w₁*(w₁-(1-t₁/2)/2) = 1)
    (he₂ : 2*w₂*(w₂-(1-t₂/2)/2) = 1) :
    {x | band ((1-t₁/2)/2) (w₁-(1-t₁/2)/2) w₁ x ≠ 0} ⊆
      {x | band ((1-t₂/2)/2) (w₂-(1-t₂/2)/2) w₂ x ≠ 0} := by
  have hb₁ : 0 ≤ (1-t₁/2)/2 := by linarith
  have hb₂ : 0 ≤ (1-t₂/2)/2 := by linarith
  rw [band_support _ _ _ hb₁ (by linarith) (by linarith) hupper₁,
      band_support _ _ _ hb₂ (by linarith) (by linarith) hupper₂]
  exact optimal_bandSet_mono t₁ t₂ w₁ w₂ ht₂ ht hw₁ hw₂ he₁ he₂

end TwelveSeats.MomentBandSupport

-- Source: MomentChebyshevBridge.lean

/-! Exact connection between the general dual-certificate criterion and the
reported Chebyshev threshold. Candidate feasibility remains an explicit
hypothesis and is not established by this file. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentChebyshevBridge
open TwelveSeats.MomentGeneralDual

private theorem residual_eq_eval (m : ℕ) (p : Polynomial ℝ)
    (hd : p.natDegree = m) (hm : p.Monic) (x : ℝ) :
    MomentGeneralDual.residual m (fun i => -p.coeff i) x = p.eval x := by
  have hc : p.coeff m = 1 := by rw [← hd]; exact hm.coeff_natDegree
  rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ, hc, one_mul]
  unfold MomentGeneralDual.residual
  simp only [neg_mul, Finset.sum_neg_distrib]
  have hs : (∑ i : Fin m, p.coeff i * x^(i : ℕ)) =
      ∑ i ∈ Finset.range m, p.coeff i * x^i :=
    Fin.sum_univ_eq_sum_range (fun i => p.coeff i * x^i) m
  rw [hs]
  ring

theorem threshold_support (m : ℕ) (a : Fin m → ℝ) (γ x : ℝ)
    (_hγ : 0 ≤ γ) :
    threshold m a γ x ≠ 0 ↔ γ < |MomentGeneralDual.residual m a x| := by
  by_cases hp : γ < MomentGeneralDual.residual m a x
  · simp only [threshold, hp, ite_true]
    constructor
    · intro _
      exact hp.trans_le (le_abs_self _)
    · intro _
      norm_num
  · by_cases hn : MomentGeneralDual.residual m a x < -γ
    · simp only [threshold, hp, hn, ite_false, ite_true]
      constructor
      · intro _
        have h := neg_le_abs (MomentGeneralDual.residual m a x)
        linarith
      · intro _
        norm_num
    · simp only [threshold, hp, hn, ite_false, ne_eq, not_true_eq_false, false_iff, not_lt]
      exact abs_le.mpr ⟨by linarith, by linarith⟩

def chebyshevPolynomial (m : ℕ) (κ : ℝ) : Polynomial ℝ :=
  Polynomial.C (((2 : ℝ)^m)⁻¹) *
    (Polynomial.Chebyshev.U ℝ (m : ℤ) -
      Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2))

def chebyshevNumerator (m : ℕ) (κ x : ℝ) : ℝ :=
  (Polynomial.Chebyshev.U ℝ (m : ℤ)).eval x -
    κ^2 * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x

/-- The candidate residual is monic of the requested order, including order one. -/
theorem chebyshev_monic (m : ℕ) (κ : ℝ) (horder : 1 ≤ m) :
    (chebyshevPolynomial m κ).natDegree = m ∧
      (chebyshevPolynomial m κ).Monic := by
  have hsmall :
      (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree < (m : WithBot ℕ) := by
    cases m with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp
      | succ n =>
        have e : (((n+2 : ℕ) : ℤ)-2) = (n : ℤ) := by omega
        rw [show (↑(n+1+1) : ℤ)-2 = (n : ℤ) from by omega,
          Polynomial.Chebyshev.degree_U_natCast]
        norm_cast
        omega
  have hlow :
      (Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree <
        (Polynomial.Chebyshev.U ℝ (m : ℤ)).degree := by
    rw [Polynomial.Chebyshev.degree_U_natCast]
    by_cases hk : κ^2 = 0
    · simp [hk]
    · rw [Polynomial.degree_C_mul hk]
      exact hsmall
  have hsub :
      (Polynomial.Chebyshev.U ℝ (m : ℤ) -
        Polynomial.C (κ^2) * Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).degree =
          (m : WithBot ℕ) := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlow,
      Polynomial.Chebyshev.degree_U_natCast]
  have hpow : (2 : ℝ)^m ≠ 0 := pow_ne_zero _ (by norm_num)
  constructor
  · apply Polynomial.natDegree_eq_of_degree_eq_some
    unfold chebyshevPolynomial
    rw [Polynomial.degree_C_mul (inv_ne_zero hpow), hsub]
  · unfold Polynomial.Monic chebyshevPolynomial
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_sub_of_degree_lt hlow,
      Polynomial.Chebyshev.leadingCoeff_U_natCast, inv_mul_cancel₀ hpow]

theorem chebyshev_residual_eval (m : ℕ) (κ x : ℝ) (horder : 1 ≤ m) :
    MomentGeneralDual.residual m (fun i => -(chebyshevPolynomial m κ).coeff i) x =
      (chebyshevPolynomial m κ).eval x := by
  obtain ⟨hd, hm⟩ := chebyshev_monic m κ horder
  exact residual_eq_eval m _ hd hm x

theorem chebyshev_support (m : ℕ) (κ x : ℝ) (hk : 0 ≤ κ)
    (hd : (chebyshevPolynomial m κ).natDegree = m)
    (hm : (chebyshevPolynomial m κ).Monic) :
    threshold m (fun i => -(chebyshevPolynomial m κ).coeff i)
      (2*κ/(2:ℝ)^m) x ≠ 0 ↔ 2*κ < |chebyshevNumerator m κ x| := by
  have hpow : (0 : ℝ) < 2^m := by positivity
  rw [threshold_support _ _ _ _ (by positivity),
      residual_eq_eval _ _ hd hm]
  simp only [chebyshevPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, chebyshevNumerator]
  have heq (z : ℝ) : |((2 : ℝ)^m)⁻¹ * z| = |z| / 2^m := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hpow), div_eq_mul_inv]
    ring
  rw [heq]
  exact (div_lt_div_iff_of_pos_right hpow)

theorem conditional_chebyshev_support_nesting (m : ℕ) (κ₁ κ₂ x : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ κ₂) (hk : κ₂ ≤ κ₁) (hk₁ : κ₁ ≤ 1)
    (hd₁ : (chebyshevPolynomial m κ₁).natDegree = m)
    (hm₁ : (chebyshevPolynomial m κ₁).Monic)
    (hd₂ : (chebyshevPolynomial m κ₂).natDegree = m)
    (hm₂ : (chebyshevPolynomial m κ₂).Monic)
    (active : threshold m (fun i => -(chebyshevPolynomial m κ₁).coeff i)
      (2*κ₁/(2:ℝ)^m) x ≠ 0) :
    threshold m (fun i => -(chebyshevPolynomial m κ₂).coeff i)
      (2*κ₂/(2:ℝ)^m) x ≠ 0 := by
  rw [chebyshev_support m κ₁ x (by linarith) hd₁ hm₁] at active
  rw [chebyshev_support m κ₂ x hk₂ hd₂ hm₂]
  exact TwelveSeats.MomentBandSupport.chebyshev_support_nesting
    (m : ℤ) x κ₁ κ₂ hx hk₂ hk hk₁ active

/-- All positive orders have nested Chebyshev threshold supports; feasibility
of those thresholds as moment optimizers is still a separate obligation. -/
theorem chebyshev_support_nesting (m : ℕ) (horder : 1 ≤ m) (κ₁ κ₂ x : ℝ)
    (hx : |x| ≤ 1) (hk₂ : 0 ≤ κ₂) (hk : κ₂ ≤ κ₁) (hk₁ : κ₁ ≤ 1)
    (active : threshold m (fun i => -(chebyshevPolynomial m κ₁).coeff i)
      (2*κ₁/(2:ℝ)^m) x ≠ 0) :
    threshold m (fun i => -(chebyshevPolynomial m κ₂).coeff i)
      (2*κ₂/(2:ℝ)^m) x ≠ 0 := by
  obtain ⟨hd₁, hm₁⟩ := chebyshev_monic m κ₁ horder
  obtain ⟨hd₂, hm₂⟩ := chebyshev_monic m κ₂ horder
  exact conditional_chebyshev_support_nesting m κ₁ κ₂ x hx hk₂ hk hk₁
    hd₁ hm₁ hd₂ hm₂ active

/-- Once the explicitly stated mass and lower-moment feasibility checks hold,
the Chebyshev threshold is a global optimizer for every positive order. -/
theorem feasible_chebyshev_is_optimal (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hz : Feasible m T (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)))
    (f : ℝ → ℝ) (hf : Feasible m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  exact feasible_threshold_is_optimal m _ _ T (by positivity) hz f hf

/-- The same optimizer also dominates every feasible density whose mass is
at most the budget, provided the candidate uses the full budget. -/
theorem feasible_chebyshev_budget_is_optimal (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hz : Feasible m T (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)))
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  exact feasible_threshold_budget_is_optimal m _ _ T (by positivity) hz f hf

/-- For optimality, only the candidate's explicit mass and lower-moment
equations remain to be checked. Its objective value is a separate calculation;
boundedness and interval integrability hold automatically. -/
theorem chebyshev_optimal_from_moments (m : ℕ) (κ T : ℝ) (hk : 0 ≤ κ)
    (hmass : mass (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) = T)
    (hmoments : ∀ k < m, moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) k = 0)
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (threshold m
      (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)) m := by
  apply feasible_chebyshev_budget_is_optimal m κ T hk
  · exact threshold_feasible_of_mass_moments _ _ _ _ hmass hmoments
  · exact hf

end TwelveSeats.MomentChebyshevBridge

-- Source: MomentChebyshevParity.lean

/-! Symmetry consequences of the reported all-order Chebyshev candidate.
These establish the parity-forced zero moments, not all moment constraints. -/

set_option Elab.async false
noncomputable section
namespace TwelveSeats.MomentChebyshevParity
open TwelveSeats.MomentGeneralDual TwelveSeats.MomentChebyshevBridge

def candidate (m : ℕ) (κ : ℝ) : ℝ → ℝ :=
  threshold m (fun i => -(chebyshevPolynomial m κ).coeff i) (2*κ/(2:ℝ)^m)

private theorem u_minus_two_parity (m : ℕ) (horder : 1 ≤ m) (x : ℝ) :
    (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval (-x) =
      (-1:ℝ)^m * (Polynomial.Chebyshev.U ℝ ((m : ℤ)-2)).eval x := by
  cases m with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp
    | succ n =>
      have hidx : ((↑(n+1+1) : ℤ)-2) = (n : ℤ) := by omega
      rw [hidx, Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast]
      simp [pow_add]

theorem numerator_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    chebyshevNumerator m κ (-x) = (-1:ℝ)^m * chebyshevNumerator m κ x := by
  unfold chebyshevNumerator
  rw [Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast,
    u_minus_two_parity m horder]
  ring

private theorem polynomial_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    (chebyshevPolynomial m κ).eval (-x) =
      (-1:ℝ)^m * (chebyshevPolynomial m κ).eval x := by
  have h := numerator_parity m horder κ x
  unfold chebyshevNumerator at h
  simp only [chebyshevPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub]
  rw [h]
  ring

private theorem residual_parity (m : ℕ) (horder : 1 ≤ m) (κ x : ℝ) :
    TwelveSeats.MomentGeneralDual.residual m
        (fun i => -(chebyshevPolynomial m κ).coeff i) (-x) =
      (-1:ℝ)^m * TwelveSeats.MomentGeneralDual.residual m
        (fun i => -(chebyshevPolynomial m κ).coeff i) x := by
  rw [chebyshev_residual_eval m κ (-x) horder,
    chebyshev_residual_eval m κ x horder, polynomial_parity m horder]

theorem candidate_even (m : ℕ) (horder : 1 ≤ m) (hm : Even m) (κ x : ℝ) :
    candidate m κ (-x) = candidate m κ x := by
  have h := residual_parity m horder κ x
  rw [hm.neg_one_pow] at h
  simp only [one_mul] at h
  simp only [candidate, threshold, h]

theorem candidate_odd (m : ℕ) (horder : 1 ≤ m) (hm : Odd m)
    (κ x : ℝ) (hk : 0 ≤ κ) : candidate m κ (-x) = -candidate m κ x := by
  have h := residual_parity m horder κ x
  rw [hm.neg_one_pow] at h
  simp only [neg_one_mul] at h
  have hg : 0 ≤ 2*κ/(2:ℝ)^m := by positivity
  simp only [candidate, threshold, h]
  split_ifs <;> norm_num <;> linarith

private theorem odd_integral_zero (g : ℝ → ℝ) (hodd : ∀ x, g (-x) = -g x) :
    (∫ x in (-1:ℝ)..1, g x) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1:ℝ)) (b := (1:ℝ)) g
  simp only [neg_neg] at h
  simp_rw [hodd, intervalIntegral.integral_neg] at h
  linarith

/-- Even order has an even candidate, so every odd lower moment vanishes. -/
theorem odd_moment_of_even_order (m k : ℕ) (horder : 1 ≤ m)
    (hm : Even m) (hk : Odd k) (κ : ℝ) : moment (candidate m κ) k = 0 := by
  unfold moment
  apply odd_integral_zero
  intro x
  rw [neg_pow, hk.neg_one_pow, candidate_even m horder hm κ x]
  ring

/-- Odd order has an odd candidate, so every even lower moment vanishes. -/
theorem even_moment_of_odd_order (m k : ℕ) (horder : 1 ≤ m)
    (hm : Odd m) (hk : Even k) (κ : ℝ) (hκ : 0 ≤ κ) :
    moment (candidate m κ) k = 0 := by
  unfold moment
  apply odd_integral_zero
  intro x
  rw [neg_pow, hk.neg_one_pow, candidate_odd m horder hm κ x hκ]
  ring

/-- Only lower moments whose parity agrees with the objective order need to be
checked explicitly; all other lower moments vanish by symmetry. -/
theorem lower_moments_from_matching_parity (m : ℕ) (horder : 1 ≤ m) (κ : ℝ)
    (hκ : 0 ≤ κ)
    (hmatch : ∀ k < m, (Even m ↔ Even k) → moment (candidate m κ) k = 0) :
    ∀ k < m, moment (candidate m κ) k = 0 := by
  intro k hk
  by_cases hm : Even m
  · by_cases hke : Even k
    · exact hmatch k hk (by simp [hm, hke])
    · exact odd_moment_of_even_order m k horder hm
        (Nat.not_even_iff_odd.mp hke) κ
  · by_cases hke : Even k
    · exact even_moment_of_odd_order m k horder
        (Nat.not_even_iff_odd.mp hm) hke κ hκ
    · exact hmatch k hk (by simp [hm, hke])

/-- Global optimality follows from the candidate's mass and its
same-parity lower moments. The exact value of the objective remains separate. -/
theorem chebyshev_optimal_from_matching_moments (m : ℕ) (horder : 1 ≤ m)
    (κ T : ℝ) (hκ : 0 ≤ κ)
    (hmass : mass (candidate m κ) = T)
    (hmatch : ∀ k < m, (Even m ↔ Even k) → moment (candidate m κ) k = 0)
    (f : ℝ → ℝ) (hf : FeasibleBudget m T f) :
    |moment f m| ≤ moment (candidate m κ) m := by
  have hmoments := lower_moments_from_matching_parity m horder κ hκ hmatch
  exact chebyshev_optimal_from_moments m κ T hκ hmass hmoments f hf

end TwelveSeats.MomentChebyshevParity

-- Source: MomentInteriorKappaSamples.lean

/-! Sampling values of the two-term Chebyshev numerator at the zeros of
`U_m`, and the strict endpoint threshold bound for interior budgets. -/

noncomputable section
namespace TwelveSeats.MomentInteriorKappaSamples

open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentChebyshevParity

def gridAngle (m j : ℕ) : ℝ := Real.pi * j / m
def gridPoint (m j : ℕ) : ℝ := Real.cos (gridAngle m j)

theorem numerator_at_grid {m j : ℕ} (hm : 2 ≤ m) (hj : 1 ≤ j) (hjm : j < m)
    (κ : ℝ) :
    chebyshevNumerator m κ (gridPoint m j) =
      (-1:ℝ)^j * (1+κ^2) := by
  let θ := gridAngle m j
  have hmR : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hjR : (0:ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hjmR : (j:ℝ) < m := by exact_mod_cast hjm
  have hθ0 : 0 < θ := by
    dsimp [θ, gridAngle]
    exact div_pos (mul_pos Real.pi_pos hjR) hmR
  have hθπ : θ < Real.pi := by
    dsimp [θ, gridAngle]
    rw [div_lt_iff₀ hmR]
    exact mul_lt_mul_of_pos_left hjmR Real.pi_pos
  have hmθ : (m:ℝ)*θ = (j:ℝ)*Real.pi := by
    dsimp [θ, gridAngle]
    have hmne : (m:ℝ) ≠ 0 := ne_of_gt hmR
    field_simp
  have hplus : ((m+1:ℕ):ℝ)*θ = (j:ℝ)*Real.pi+θ := by
    calc
      ((m+1:ℕ):ℝ)*θ = ((m:ℝ)+1)*θ := by norm_num
      _ = (m:ℝ)*θ+θ := by ring
      _ = (j:ℝ)*Real.pi+θ := by rw [hmθ]
  have hminus : ((m:ℝ)-1)*θ = (j:ℝ)*Real.pi-θ := by
    calc
      ((m:ℝ)-1)*θ = (m:ℝ)*θ-θ := by ring
      _ = (j:ℝ)*Real.pi-θ := by rw [hmθ]
  have hsinPlus : Real.sin (((m+1:ℕ):ℝ)*θ) = (-1:ℝ)^j*Real.sin θ := by
    rw [hplus, add_comm, Real.sin_add_nat_mul_pi]
  have hsinMinus : Real.sin ((j:ℝ)*Real.pi-θ) =
      (-1:ℝ)^j * (-Real.sin θ) := by
    have heq : (j:ℝ)*Real.pi-θ = -θ+(j:ℝ)*Real.pi := by ring
    rw [heq, Real.sin_add_nat_mul_pi, Real.sin_neg]
  have hUm := Polynomial.Chebyshev.U_real_cos θ (m:ℤ)
  have hUmIndex : ((m:ℤ)+1:ℝ) = ((m+1:ℕ):ℝ) := by push_cast; ring
  rw [hUmIndex, hsinPlus] at hUm
  have hsne : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ)
  have hUmval : (Polynomial.Chebyshev.U ℝ (m:ℤ)).eval (Real.cos θ) = (-1:ℝ)^j :=
    mul_right_cancel₀ hsne hUm
  have hUm2 := Polynomial.Chebyshev.U_real_cos θ ((m:ℤ)-2)
  have hUm2Index : ((↑((m:ℤ)-2):ℝ)+1) = (m:ℝ)-1 := by push_cast; ring
  rw [hUm2Index, hminus, hsinMinus] at hUm2

  have hUm2val :
      (Polynomial.Chebyshev.U ℝ ((m:ℤ)-2)).eval (Real.cos θ) = -(-1:ℝ)^j := by
    have heq : ((-1:ℝ)^j * (-Real.sin θ)) = (-(-1:ℝ)^j) * Real.sin θ := by ring
    rw [heq] at hUm2
    exact mul_right_cancel₀ hsne hUm2
  change chebyshevNumerator m κ (Real.cos θ) = _
  rw [chebyshevNumerator, hUmval, hUm2val]
  ring

theorem numerator_at_one (m : ℕ) (κ : ℝ) :
    chebyshevNumerator m κ 1 = (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
  rw [chebyshevNumerator, Polynomial.Chebyshev.U_eval_one,
    Polynomial.Chebyshev.U_eval_one]
  push_cast
  ring

theorem numerator_grid_above_threshold {m j : ℕ} (hm : 2 ≤ m)
    (hj : 1 ≤ j) (hjm : j < m) (κ : ℝ)
    (_hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ (gridPoint m j)| := by
  rw [numerator_at_grid hm hj hjm κ, abs_mul]
  have hsign : |(-1:ℝ)^j| = 1 := by norm_num
  rw [hsign, abs_of_nonneg (by positivity : 0 ≤ (1+κ^2:ℝ))]
  have hneq : κ ≠ 1 := ne_of_lt hκ1
  have hsquare : 0 < (1-κ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq.symm)
  nlinarith

theorem numerator_at_negative_one {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) :
    chebyshevNumerator m κ (-1) =
      (-1:ℝ)^m * ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by
  rw [numerator_parity m hm κ 1, numerator_at_one]


theorem numerator_endpoint_above_threshold {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ 1| := by
  rw [numerator_at_one]
  have hm' : (1:ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hf : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2*κ =
      (1-κ)*(((m:ℝ)-1)*κ+((m:ℝ)+1)) := by ring
  have hfirst : 0 < 1-κ := sub_pos.mpr hκ1
  have hsecond : 0 < ((m:ℝ)-1)*κ+((m:ℝ)+1) := by positivity
  have hpos : 2*κ < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    have hprod := mul_pos hfirst hsecond
    linarith [hf]

  rw [abs_of_pos (by linarith)]
  exact hpos

theorem numerator_negative_endpoint_above_threshold {m : ℕ} (hm : 2 ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < |chebyshevNumerator m κ (-1)| := by
  have hpar := numerator_parity m (by omega) κ 1
  rw [hpar, abs_mul]
  have hone : |(-1:ℝ)^m| = 1 := by norm_num
  rw [hone]
  simpa using numerator_endpoint_above_threshold hm κ hκ hκ1




end TwelveSeats.MomentInteriorKappaSamples
end

-- Source: MomentInteriorKappaRoots.lean

/-! Existence of each horizontal threshold crossing on the adjacent cosine
mesh intervals for the general interior-budget candidate numerator. -/

noncomputable section
namespace TwelveSeats.MomentInteriorKappaRoots

open TwelveSeats.MomentInteriorKappaSamples TwelveSeats.MomentChebyshevBridge

theorem gridPoint_succ_lt {m j : ℕ} (hm : 0 < m) (hjm : j < m) :
    gridPoint m (j+1) < gridPoint m j := by
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hjn : j+1 ≤ m := by omega
  have hangle : gridAngle m j < gridAngle m (j+1) := by
    unfold gridAngle
    rw [div_lt_div_iff_of_pos_right hmR]
    exact mul_lt_mul_of_pos_left
      (by exact_mod_cast (Nat.lt_succ_self j)) Real.pi_pos
  have hangle0 : 0 ≤ gridAngle m j := by unfold gridAngle; positivity
  have hangle1pi : gridAngle m (j+1) ≤ Real.pi := by
    unfold gridAngle
    rw [div_le_iff₀ hmR]
    have hjn' : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast hjn
    exact mul_le_mul_of_nonneg_left hjn' Real.pi_pos.le
  exact Real.cos_lt_cos_of_nonneg_of_le_pi hangle0 hangle1pi hangle

private theorem gridPoint_zero (m : ℕ) : gridPoint m 0 = 1 := by
  simp [gridPoint, gridAngle]

private theorem gridPoint_last {m : ℕ} (hm : 0 < m) : gridPoint m m = -1 := by
  have hmR : (m:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  simp only [gridPoint, gridAngle]
  have hangle : Real.pi * (m:ℝ) / (m:ℝ) = Real.pi := by field_simp
  rw [hangle, Real.cos_pi]

private theorem numerator_one_pos {m : ℕ} (hm : 2 ≤ m) (κ : ℝ)
    (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    0 < chebyshevNumerator m κ 1 := by
  rw [numerator_at_one]
  have hsq : κ^2 < 1 := by
    have hprod := mul_pos (sub_pos.mpr hκ1) (by linarith : 0 < 1+κ)
    nlinarith
  have hmpos : 0 < (m:ℝ)-1 := by
    have hmn : 1 < m := by omega
    have hmnR : (1:ℝ) < (m:ℝ) := by exact_mod_cast hmn
    linarith
  have hfactor : (m:ℝ)+1-κ^2*((m:ℝ)-1)-2 =
      ((m:ℝ)-1)*(1-κ^2) := by ring
  have hprod := mul_pos hmpos (sub_pos.mpr hsq)
  have hp2 : 2 < (m:ℝ)+1-κ^2*((m:ℝ)-1) := by
    linarith [hfactor, hprod]
  linarith


private theorem signed_grid_value {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    2*κ < (-1:ℝ)^j * chebyshevNumerator m κ (gridPoint m j) := by
  by_cases hj0 : j = 0
  · subst j
    rw [gridPoint_zero, pow_zero]
    have hp := numerator_endpoint_above_threshold hm κ hκ hκ1
    have hpos := numerator_one_pos hm κ hκ hκ1
    simpa [abs_of_pos hpos] using hp
  · by_cases hjm' : j = m
    · subst j
      have hp := numerator_endpoint_above_threshold hm κ hκ hκ1
      have hpos := numerator_one_pos hm κ hκ hκ1
      have hpar := numerator_at_negative_one (m := m) (by omega) κ
      have hpow : ((-1:ℝ)^m)^2 = 1 := by
        rw [← pow_mul]
        norm_num
      have hval :
          (-1:ℝ)^m * chebyshevNumerator m κ (-1) =
            chebyshevNumerator m κ 1 := by
        rw [hpar, numerator_at_one]
        calc
          (-1:ℝ)^m * ((-1:ℝ)^m *
              ((m:ℝ)+1-κ^2*((m:ℝ)-1))) =
              (((-1:ℝ)^m)^2) *
                ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by ring
          _ = ((m:ℝ)+1-κ^2*((m:ℝ)-1)) := by rw [hpow]; ring
      rw [gridPoint_last (by omega), hval]
      simpa [abs_of_pos hpos] using hp
    · have hjpos : 1 ≤ j := by omega
      have hjlt : j < m := by omega
      rw [numerator_at_grid hm hjpos hjlt κ]
      have hpow : ((-1:ℝ)^j)^2 = 1 := by
        rw [← pow_mul]
        norm_num
      have hneq : κ ≠ 1 := ne_of_lt hκ1
      have hsq : 0 < (1-κ)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hneq.symm)
      have hsign : (-1:ℝ)^j * (-1:ℝ)^j = 1 := by
        calc
          (-1:ℝ)^j * (-1:ℝ)^j = ((-1:ℝ)^j)^2 := by ring
          _ = 1 := hpow
      have hval :
          (-1:ℝ)^j * ((-1:ℝ)^j * (1+κ^2)) = 1+κ^2 := by
        rw [← mul_assoc, hsign]
        ring


      rw [hval]
      nlinarith

theorem grid_sign_by_parity {m j : ℕ} (hm : 2 ≤ m) (hjm : j ≤ m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (((-1:ℝ)^j = 1) →
      2*κ < chebyshevNumerator m κ (gridPoint m j)) ∧
    (((-1:ℝ)^j = -1) →
      chebyshevNumerator m κ (gridPoint m j) < -2*κ) := by
  have hs := signed_grid_value (m := m) (j := j) hm hjm κ hκ hκ1
  constructor
  · intro hp
    rw [hp] at hs
    simpa using hs
  · intro hp
    rw [hp] at hs
    linarith

private theorem grid_point_outside_threshold {m j : ℕ} (hm : 2 ≤ m)
    (hjm : j ≤ m) (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    chebyshevNumerator m κ (gridPoint m j) < -2*κ ∨
      2*κ < chebyshevNumerator m κ (gridPoint m j) := by
  have hs := signed_grid_value (m := m) (j := j) hm hjm κ hκ hκ1
  rcases neg_one_pow_eq_or ℝ j with hpos | hneg
  · rw [hpos] at hs
    exact Or.inr (by simpa using hs)
  · rw [hneg] at hs
    exact Or.inl (by linarith)

/-- Every level in the closed threshold band is achieved on each adjacent

cosine mesh interval. At κ=0 the two threshold levels coincide; this theorem
still gives the same root for both requests. -/
theorem exists_level_root {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    ∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = level := by
  have horder : gridPoint m (j+1) ≤ gridPoint m j :=
    (gridPoint_succ_lt (by omega) hjm).le
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hbasej := signed_grid_value (m := m) (j := j) hm (by omega) κ hκ hκ1
  have hbasej1 := signed_grid_value (m := m) (j := j+1) hm (by omega) κ hκ hκ1
  have hbase_even_case :
      (-1:ℝ)^j = 1 →
      chebyshevNumerator m κ (gridPoint m j) > level ∧
      chebyshevNumerator m κ (gridPoint m (j+1)) < level := by
    intro hp
    have hn : (-1:ℝ)^(j+1) = -1 := by rw [pow_succ, hp]; norm_num
    rw [hp] at hbasej
    rw [hn] at hbasej1
    constructor <;> nlinarith
  have hbase_odd_case :
      (-1:ℝ)^j = -1 →
      chebyshevNumerator m κ (gridPoint m j) < level ∧
      chebyshevNumerator m κ (gridPoint m (j+1)) > level := by
    intro hp
    have hn : (-1:ℝ)^(j+1) = 1 := by rw [pow_succ, hp]; norm_num
    rw [hp] at hbasej
    rw [hn] at hbasej1
    constructor <;> nlinarith
  rcases neg_one_pow_eq_or ℝ j with hp | hp
  · obtain ⟨hb, ha⟩ := hbase_even_case hp
    have hmem : level ∈ Set.Icc
        (chebyshevNumerator m κ (gridPoint m (j+1)))
        (chebyshevNumerator m κ (gridPoint m j)) := ⟨ha.le, hb.le⟩
    have him := (intermediate_value_Icc horder hcont.continuousOn) hmem
    rcases him with ⟨x, hx, hfx⟩
    have hleft : x ≠ gridPoint m (j+1) := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j+1) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m (j+1)) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    have hright : x ≠ gridPoint m j := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m j) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 hleft.symm,
      lt_of_le_of_ne hx.2 hright⟩, hfx⟩

  · obtain ⟨hb, ha⟩ := hbase_odd_case hp
    have hmem : level ∈ Set.Icc
        (chebyshevNumerator m κ (gridPoint m j))
        (chebyshevNumerator m κ (gridPoint m (j+1))) := ⟨hb.le, ha.le⟩
    have him := (intermediate_value_Icc' horder hcont.continuousOn) hmem

    rcases him with ⟨x, hx, hfx⟩
    have hleft : x ≠ gridPoint m (j+1) := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j+1) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m (j+1)) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    have hright : x ≠ gridPoint m j := by
      intro heq
      have hout := grid_point_outside_threshold (m := m) (j := j) hm (by omega) κ hκ hκ1
      have hfx' : chebyshevNumerator m κ (gridPoint m j) = level := by
        simpa [heq] using hfx
      rw [hfx'] at hout
      rcases hout with h | h <;> linarith
    exact ⟨x, ⟨lt_of_le_of_ne hx.1 hleft.symm,
      lt_of_le_of_ne hx.2 hright⟩, hfx⟩



/-- Both threshold levels are crossed strictly inside every mesh interval;
when κ=0 these are the same level and the two witnesses may coincide. -/
theorem exists_both_threshold_roots {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1) :
    (∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = 2*κ) ∧
    (∃ x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j),
      chebyshevNumerator m κ x = -2*κ) := by
  constructor
  · exact exists_level_root hm hjm κ (2*κ) hκ hκ1
      ⟨by linarith, le_rfl⟩
  · exact exists_level_root hm hjm κ (-2*κ) hκ hκ1
      ⟨le_rfl, by linarith⟩





end TwelveSeats.MomentInteriorKappaRoots
end

-- Source: MomentRootCount.lean

/-! If a degree-m polynomial has a root in each of m disjoint intervals,
there is at most one root in each interval. -/
noncomputable section
namespace TwelveSeats.MomentRootCount

theorem root_unique_in_disjoint_intervals {m : ℕ} (p : Polynomial ℝ)
    (hdeg : p.natDegree = m) (a b : Fin m → ℝ)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hroots : ∀ i, ∃ x ∈ Set.Ioo (a i) (b i), p.IsRoot x) :
    ∀ i x y, x ∈ Set.Ioo (a i) (b i) → y ∈ Set.Ioo (a i) (b i) →
      p.IsRoot x → p.IsRoot y → x = y := by
  classical
  intro i x y hx hy hxr hyr
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
    have hi := i.isLt
    omega
  let r : Fin m → ℝ := fun i => Classical.choose (hroots i)
  have hr : ∀ i, r i ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot (r i) :=
    fun i => Classical.choose_spec (hroots i)
  by_contra hxy
  have hextra : ∃ z, z ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot z ∧ z ≠ r i := by
    by_cases h : x = r i
    · refine ⟨y, hy, hyr, ?_⟩
      intro heq
      exact hxy (h.trans heq.symm)
    · exact ⟨x, hx, hxr, h⟩
  obtain ⟨z, hz, hzr, hzne⟩ := hextra
  have hr_ne : ∀ j, r j ≠ z := by
    intro j
    by_cases hij : j = i
    · subst j
      exact hzne.symm
    · intro heq
      have hzj : z ∈ Set.Ioo (a j) (b j) := by simpa [heq] using (hr j).1
      exact (Set.disjoint_left.mp (hdisj j i hij)) hzj hz
  let f : Fin m ⊕ Unit → ℝ
    | Sum.inl j => r j
    | Sum.inr _ => z
  have hinj : Function.Injective f := by
    intro u v huv
    cases u with
    | inl j =>
      cases v with
      | inl k =>
        have hre : r j = r k := by simpa [f] using huv
        have heq : j = k := by
          by_contra hne
          have hjk : r j ∈ Set.Ioo (a k) (b k) := by simpa [hre] using (hr k).1
          exact (Set.disjoint_left.mp (hdisj j k hne)) (hr j).1 hjk
        exact congrArg Sum.inl heq
      | inr t =>
        exfalso
        apply hr_ne j
        simpa [f] using huv
    | inr t =>
      cases v with
      | inl j =>
        exfalso
        apply hr_ne j
        simpa [f] using huv.symm
      | inr s => cases t; cases s; rfl
  have hsubset : Finset.univ.image f ⊆ p.roots.toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨v, _, rfl⟩
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hp0]
    cases v with
    | inl j => exact (hr j).2
    | inr t => exact hzr
  have hcard : (Finset.univ.image f).card = m + 1 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : m+1 ≤ p.roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hrootbound : p.roots.toFinset.card ≤ m := by
    calc
      p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ m := by
        have hc := Polynomial.card_roots hp0
        rw [Polynomial.degree_eq_natDegree hp0, hdeg] at hc
        exact_mod_cast hc
  omega

/-- Roots in m pairwise disjoint intervals exhaust a degree-m polynomial:
it splits over the base field and has no repeated roots. -/
theorem roots_split_and_simple {m : ℕ} (hm : 0 < m) (p : Polynomial ℝ)
    (hdeg : p.natDegree = m) (a b : Fin m → ℝ)
    (hdisj : ∀ i j, i ≠ j →
      Disjoint (Set.Ioo (a i) (b i)) (Set.Ioo (a j) (b j)))
    (hroots : ∀ i, ∃ x ∈ Set.Ioo (a i) (b i), p.IsRoot x) :
    p.Splits ∧ p.roots.Nodup := by
  classical
  have hp0 : p ≠ 0 := by
    intro hp
    simp [hp] at hdeg
    omega
  let r : Fin m → ℝ := fun i => Classical.choose (hroots i)
  have hr : ∀ i, r i ∈ Set.Ioo (a i) (b i) ∧ p.IsRoot (r i) :=
    fun i => Classical.choose_spec (hroots i)
  have hinj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hj : r i ∈ Set.Ioo (a j) (b j) := by simpa [hij] using (hr j).1
    exact (Set.disjoint_left.mp (hdisj i j hne)) (hr i).1 hj
  have hsubset : Finset.univ.image r ⊆ p.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hp0]
    exact (hr i).2
  have hcard : (Finset.univ.image r).card = m := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hle : m ≤ p.roots.toFinset.card := by
    rw [← hcard]
    exact Finset.card_le_card hsubset
  have hmult : p.roots.card ≤ m := by
    have h := Polynomial.card_roots' p
    simpa [hdeg] using h
  have hfin : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  have heq : p.roots.card = p.natDegree := by omega
  refine ⟨Polynomial.splits_iff_card_roots.mpr heq, ?_⟩
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  omega

end TwelveSeats.MomentRootCount
end

-- Source: MomentInteriorKappaUnique.lean

/-! The interior-budget candidate has exactly one crossing of each level
in [-2κ,2κ] on each cosine mesh interval. This alone does not establish
moment identities or optimizer feasibility. -/
noncomputable section
namespace TwelveSeats.MomentInteriorKappaUnique
open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentInteriorKappaSamples
  TwelveSeats.MomentInteriorKappaRoots TwelveSeats.MomentRootCount

theorem gridPoint_antitone {m a b : ℕ} (hm : 0 < m)
    (hab : a ≤ b) (hbm : b ≤ m) : gridPoint m b ≤ gridPoint m a := by
  induction b generalizing a with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    rfl
  | succ b ih =>
    by_cases hab' : a ≤ b
    · exact le_trans (gridPoint_succ_lt hm (by omega)).le (ih hab' (by omega))
    · have ha : a = b+1 := by omega
      subst a
      rfl

theorem mesh_intervals_disjoint {m : ℕ} (hm : 0 < m) :
    ∀ i j : Fin m, i ≠ j →
      Disjoint (Set.Ioo (gridPoint m (i.val+1)) (gridPoint m i.val))
        (Set.Ioo (gridPoint m (j.val+1)) (gridPoint m j.val)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.val+1 ≤ j.val := by omega
    have hg := gridPoint_antitone hm hle (by omega : j.val ≤ m)
    linarith [hxi.1, hxj.2]
  · have hle : j.val+1 ≤ i.val := by omega
    have hg := gridPoint_antitone hm hle (by omega : i.val ≤ m)
    linarith [hxj.1, hxi.2]

theorem unique_level_root {m j : ℕ} (hm : 2 ≤ m) (hjm : j < m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    ∃! x, x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ x = level := by
  let p : Polynomial ℝ := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
  have hpdeg : p.natDegree = m := by
    dsimp [p]
    rw [Polynomial.natDegree_sub_C, (chebyshev_monic m κ (by omega)).1]
  have hpow : (2:ℝ)^m ≠ 0 := by positivity
  have hroot (x : ℝ) : p.IsRoot x ↔ chebyshevNumerator m κ x = level := by
    have heval : p.eval x = (chebyshevNumerator m κ x - level)/(2:ℝ)^m := by
      simp only [p, chebyshevPolynomial, chebyshevNumerator, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
      <;> ring
    rw [Polynomial.IsRoot.def, heval, div_eq_zero_iff]
    simp [hpow, sub_eq_zero]
  have hroots : ∀ i : Fin m, ∃ x ∈ Set.Ioo (gridPoint m (i.val+1))
      (gridPoint m i.val), p.IsRoot x := by
    intro i
    obtain ⟨x, hx, hval⟩ := exists_level_root hm i.isLt κ level hκ hκ1 hlevel
    exact ⟨x, hx, (hroot x).2 hval⟩
  have huniq := root_unique_in_disjoint_intervals p hpdeg
    (fun i : Fin m => gridPoint m (i.val+1))
    (fun i : Fin m => gridPoint m i.val)
    (mesh_intervals_disjoint (by omega : 0 < m)) hroots
  obtain ⟨x, hx, hval⟩ := exists_level_root hm hjm κ level hκ hκ1 hlevel
  refine ⟨x, ⟨hx, hval⟩, ?_⟩
  intro y hy
  exact huniq ⟨j, hjm⟩ y x hy.1 hx ((hroot y).2 hy.2) ((hroot x).2 hval)

/-- The shifted candidate polynomial splits over the reals and all its roots
are simple. This is separate from the still-unproved integral identities. -/
theorem level_polynomial_split_simple {m : ℕ} (hm : 2 ≤ m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    let p := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
    p.Splits ∧ p.roots.Nodup := by
  let p : Polynomial ℝ := chebyshevPolynomial m κ - Polynomial.C (level/(2:ℝ)^m)
  have hpdeg : p.natDegree = m := by
    dsimp [p]
    rw [Polynomial.natDegree_sub_C, (chebyshev_monic m κ (by omega)).1]
  have hpow : (2:ℝ)^m ≠ 0 := by positivity
  have hroot (x : ℝ) : p.IsRoot x ↔ chebyshevNumerator m κ x = level := by
    have heval : p.eval x = (chebyshevNumerator m κ x - level)/(2:ℝ)^m := by
      simp only [p, chebyshevPolynomial, chebyshevNumerator, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C]
      field_simp
      <;> ring
    rw [Polynomial.IsRoot.def, heval, div_eq_zero_iff]
    simp [hpow, sub_eq_zero]
  have hroots : ∀ i : Fin m, ∃ x ∈ Set.Ioo (gridPoint m (i.val+1))
      (gridPoint m i.val), p.IsRoot x := by
    intro i
    obtain ⟨x, hx, hval⟩ := exists_level_root hm i.isLt κ level hκ hκ1 hlevel
    exact ⟨x, hx, (hroot x).2 hval⟩
  exact roots_split_and_simple (by omega) p hpdeg
    (fun i : Fin m => gridPoint m (i.val+1))
    (fun i : Fin m => gridPoint m i.val)
    (mesh_intervals_disjoint (by omega : 0 < m)) hroots

end TwelveSeats.MomentInteriorKappaUnique
end

-- Source: MomentInteriorRootOrder.lean

/-! The two threshold roots are strictly ordered within every mesh interval
when κ > 0; the order reverses with mesh parity. This is a step toward,
not a proof of, the all-budget moment identities. -/
noncomputable section
namespace TwelveSeats.MomentInteriorRootOrder

open TwelveSeats.MomentChebyshevBridge TwelveSeats.MomentInteriorKappaSamples
  TwelveSeats.MomentInteriorKappaRoots TwelveSeats.MomentInteriorKappaUnique

theorem threshold_root_order_even {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (heven : (-1:ℝ)^j = 1)
    {p q : ℝ}
    (hp : p ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ p = 2*κ)
    (hq : q ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ q = -2*κ) : q < p := by
  have hodd : (-1:ℝ)^(j+1) = -1 := by rw [pow_succ, heven]; norm_num
  have hleft := (grid_sign_by_parity (m := m) (j := j+1) hm (by omega) κ hκ.le hκ1).2 hodd
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hmem : -2*κ ∈ Set.Icc (chebyshevNumerator m κ (gridPoint m (j+1)))
      (chebyshevNumerator m κ p) := ⟨hleft.le, by rw [hp.2]; linarith⟩
  obtain ⟨x, hx, hval⟩ :=
    (intermediate_value_Icc hp.1.1.le hcont.continuousOn) hmem
  have hxleft : gridPoint m (j+1) < x := by
    have hne : x ≠ gridPoint m (j+1) := by
      intro heq
      rw [heq] at hval
      linarith
    exact lt_of_le_of_ne hx.1 hne.symm
  have hxright : x < p := by
    have hne : x ≠ p := by
      intro heq
      have hv : chebyshevNumerator m κ p = -2*κ := by simpa [heq] using hval
      linarith [hp.2]
    exact lt_of_le_of_ne hx.2 hne
  have hxmesh : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
    ⟨hxleft, lt_trans hxright hp.1.2⟩
  obtain ⟨_, _, huniq⟩ := unique_level_root hm hj κ (-2*κ) hκ.le hκ1
    ⟨le_rfl, by linarith⟩
  have hqx : q = x := (huniq q ⟨hq.1,hq.2⟩).trans (huniq x ⟨hxmesh,hval⟩).symm
  simpa [hqx] using hxright

theorem threshold_root_order_odd {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ < 1) (hodd : (-1:ℝ)^j = -1)
    {p q : ℝ}
    (hp : p ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ p = 2*κ)
    (hq : q ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) ∧
      chebyshevNumerator m κ q = -2*κ) : p < q := by
  have heven : (-1:ℝ)^(j+1) = 1 := by rw [pow_succ, hodd]; norm_num
  have hleft := (grid_sign_by_parity (m := m) (j := j+1) hm (by omega) κ hκ.le hκ1).1 heven
  have hcont : Continuous (fun x : ℝ => chebyshevNumerator m κ x) := by
    unfold chebyshevNumerator
    fun_prop
  have hmem : 2*κ ∈ Set.Icc (chebyshevNumerator m κ q)
      (chebyshevNumerator m κ (gridPoint m (j+1))) := ⟨by rw [hq.2]; linarith, hleft.le⟩
  obtain ⟨x, hx, hval⟩ :=
    (intermediate_value_Icc' hq.1.1.le hcont.continuousOn) hmem
  have hxleft : gridPoint m (j+1) < x := by
    have hne : x ≠ gridPoint m (j+1) := by intro heq; rw [heq] at hval; linarith
    exact lt_of_le_of_ne hx.1 hne.symm
  have hxright : x < q := by
    have hne : x ≠ q := by
      intro heq
      have hv : chebyshevNumerator m κ q = 2*κ := by simpa [heq] using hval
      linarith [hq.2]
    exact lt_of_le_of_ne hx.2 hne
  have hxmesh : x ∈ Set.Ioo (gridPoint m (j+1)) (gridPoint m j) :=
    ⟨hxleft, lt_trans hxright hq.1.2⟩
  obtain ⟨_, _, huniq⟩ := unique_level_root hm hj κ (2*κ) hκ.le hκ1
    ⟨by linarith, le_rfl⟩
  have hpx : p = x := (huniq p ⟨hp.1,hp.2⟩).trans (huniq x ⟨hxmesh,hval⟩).symm
  simpa [hpx] using hxright

end TwelveSeats.MomentInteriorRootOrder
end

theorem solution {m j : ℕ} (hm : 2 ≤ m) (hj : j < m)
    (κ level : ℝ) (hκ : 0 ≤ κ) (hκ1 : κ < 1)
    (hlevel : -2*κ ≤ level ∧ level ≤ 2*κ) :
    P06ThresholdCells.HasUniqueLevelRoot m j κ level ∧
      P06ThresholdCells.AllRootsRealSimple m κ level ∧
      P06ThresholdCells.ThresholdsInterlace m j κ := by
  refine ⟨TwelveSeats.MomentInteriorKappaUnique.unique_level_root hm hj κ level hκ hκ1 hlevel,
    TwelveSeats.MomentInteriorKappaUnique.level_polynomial_split_simple hm κ level hκ hκ1 hlevel, ?_⟩
  intro hκpos p q hp hq
  constructor
  · intro heven
    exact TwelveSeats.MomentInteriorRootOrder.threshold_root_order_even hm hj κ hκpos hκ1 heven hp hq
  · intro hodd
    exact TwelveSeats.MomentInteriorRootOrder.threshold_root_order_odd hm hj κ hκpos hκ1 hodd hp hq
#print axioms solution
end
