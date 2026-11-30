-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.activation_light_ratios_wider_head_and_lower_exponent
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-30T07:08:30.366935+00:00
-- url     : https://prove2.me/submissions/d25b9818-ab2e-460e-b52d-d44b44d6f02f

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Positivity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section

namespace HlawkaTwoPlusTwo

open Filter Set
open scoped Topology

noncomputable def signedPower (r x : ℝ) : ℝ := if 0 ≤ x then x^r else -(-x)^r

theorem signedPower_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    signedPower r x = -(-x)^r := by
  by_cases h : x = 0
  · subst x
    simp [signedPower,Real.zero_rpow hr.ne']
  · simp [signedPower,(lt_of_le_of_ne hx h).not_ge]

/-- Convexity orders equal-length power increments. -/
theorem translated_power_difference {r c x y : ℝ} (hr : 1 ≤ r)
    (hc : 0 ≤ c) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c+x)^r-x^r ≤ (c+y)^r-y^r := by
  rcases hxy.eq_or_lt with h | h
  · simp [h]
  let a := (y-x)/(c+y-x)
  let b := c/(c+y-x)
  have hd : 0<c+y-x := by linarith
  have ha : 0≤a := div_nonneg (sub_nonneg.mpr h.le) hd.le
  have hb : 0≤b := div_nonneg hc hd.le
  have hab : a+b=1 := by dsimp only [a,b]; field_simp; ring
  have hleft : a*x+b*(c+y)=c+x := by dsimp only [a,b]; field_simp; ring
  have hright : b*x+a*(c+y)=y := by dsimp only [a,b]; field_simp; ring
  have hy : 0 ≤ c+y := add_nonneg hc (hx.trans h.le)
  have h₁ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) ha hb hab
  have h₂ := (convexOn_rpow hr).2 (show x ∈ Set.Ici 0 from hx)
    (show c+y ∈ Set.Ici 0 from hy) hb ha (by linarith only [hab])
  simp only [smul_eq_mul,hleft,hright] at h₁ h₂
  nlinarith only [h₁,h₂,congrArg (fun z : ℝ ↦ z*x^r) hab,
    congrArg (fun z : ℝ ↦ z*(c+y)^r) hab]

theorem power_superadditive {r x y : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^r+y^r ≤ (x+y)^r := by
  have h := translated_power_difference (r:=r) (c:=x) (x:=0) (y:=y) hr hx le_rfl hy
  simp only [add_zero,Real.zero_rpow (zero_lt_one.trans_le hr).ne',sub_zero] at h
  linarith only [h]

private theorem abs_power_derivative (x : ℝ) {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun t : ℝ ↦ |t|^p) (p*signedPower (p-1) x) x := by
  have hPos (t : ℝ) (ht : 0 < t) : t^(p-2)*t=t^(p-1) := by
    calc
      _ = t^(p-2)*t^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add ht, show p-2+1=p-1 by ring]
  have hEq : |x|^(p-2)*x = signedPower (p-1) x := by
    rcases lt_trichotomy x 0 with hneg | hzero | hpos
    · rw [abs_of_neg hneg,signedPower_of_nonpos (by linarith) hneg.le, ← hPos (-x) (neg_pos.mpr hneg)]
      ring
    · subst x
      simp [signedPower,Real.zero_rpow (by linarith : p-1 ≠ 0)]
    · rw [abs_of_pos hpos,signedPower,if_pos hpos.le,hPos x hpos]
  convert hasDerivAt_abs_rpow x (by linarith : 1<p) using 1
  rw [mul_assoc,hEq]

private theorem signedPower_factor {r x : ℝ} (hr : 1<r) :
    signedPower r x=x*|x|^(r-1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos (by linarith) h.le,abs_of_neg h,
      show (-x)^r=(-x)^(1:ℝ)*(-x)^(r-1) by rw [← Real.rpow_add (neg_pos.mpr h)]; congr 1; ring,
      Real.rpow_one]
    ring
  · simp [h,signedPower,Real.zero_rpow (by linarith : r≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add h]; congr 1; ring,
      Real.rpow_one]

theorem signedPower_derivative {r x : ℝ} (hr : 1<r) :
    HasDerivAt (signedPower r) (r*|x|^(r-1)) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have d := ((Real.hasDerivAt_rpow_const (p := r) (x := -x)
      (Or.inl (neg_ne_zero.mpr h.ne))).comp x (hasDerivAt_id x).neg).neg
    have near : ∀ᶠ y in 𝓝 x, y<0 := isOpen_Iio.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ -(-y)^r) := by
      filter_upwards [near] with y hy
      exact signedPower_of_nonpos (by linarith) hy.le
    rw [abs_of_neg h]
    convert d.congr_of_eventuallyEq same using 1 <;> first | rfl | simp
  · subst x
    have rpos : 0<r-1 := by linarith
    have cont : Continuous (fun y : ℝ ↦ |y|^(r-1)) := continuous_abs.rpow_const (fun _ ↦ Or.inr rpos.le)
    have limit : Tendsto (fun y : ℝ ↦ |y|^(r-1)) (𝓝[≠] (0:ℝ)) (𝓝 (0:ℝ)) := by
      have at_zero := (cont.continuousAt (x := (0:ℝ))).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
      simpa only [ContinuousWithinAt,abs_zero,Real.zero_rpow rpos.ne'] using at_zero
    rw [abs_zero,Real.zero_rpow rpos.ne',mul_zero,hasDerivAt_iff_tendsto_slope_zero]
    refine limit.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y≠0 := hy
    simp [signedPower_factor hr,smul_eq_mul,hy']
  · have d := Real.hasDerivAt_rpow_const (p := r) (x := x) (Or.inl h.ne')
    have near : ∀ᶠ y in 𝓝 x, 0<y := isOpen_Ioi.mem_nhds h
    have same : signedPower r =ᶠ[𝓝 x] (fun y : ℝ ↦ y^r) := by
      filter_upwards [near] with y hy
      simp [signedPower,hy.le]
    rw [abs_of_pos h]
    exact d.congr_of_eventuallyEq same


/-- The perspective of the power function along a line in mass and value. -/
noncomputable def powPerspective (p a b x v t : ℝ) : ℝ :=
  (a+b*t)*|(x+v*t)/(a+b*t)|^p

noncomputable def powPerspectiveDeriv (p a b x v t : ℝ) : ℝ :=
  b*|(x+v*t)/(a+b*t)|^p +
    p*(v*a-b*x)/(a+b*t)*signedPower (p-1) ((x+v*t)/(a+b*t))

private theorem affine_derivative (a b t : ℝ) : HasDerivAt (fun s : ℝ ↦ a+b*s) b t := by
  convert ((hasDerivAt_id t).const_mul b).const_add a using 1 <;> first | rfl | simp

private theorem affine_quotient_derivative (a b x v t : ℝ) (h : a+b*t≠0) :
    HasDerivAt (fun s : ℝ ↦ (x+v*s)/(a+b*s)) ((v*a-b*x)/(a+b*t)^2) t := by
  convert (affine_derivative x v t).div (affine_derivative a b t) h using 1 <;> first | rfl | ring

theorem powPerspective_hasDerivAt (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspective p a b x v) (powPerspectiveDeriv p a b x v t) t := by
  let y := (x+v*t)/(a+b*t)
  have d := (affine_derivative a b t).mul
    ((abs_power_derivative y hp).comp t (affine_quotient_derivative a b x v t hm.ne'))
  convert d using 1 <;> try rfl
  dsimp [powPerspectiveDeriv,y]
  field_simp [hm.ne']

theorem powPerspective_hasDerivAt2 (p a b x v t : ℝ) (hp : 2<p) (hm : 0<a+b*t) :
    HasDerivAt (powPerspectiveDeriv p a b x v)
      (p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3) t := by
  let y := (x+v*t)/(a+b*t)
  have quotient := affine_quotient_derivative a b x v t hm.ne'
  have one := ((abs_power_derivative y hp).comp t quotient).const_mul b
  have inner := ((hasDerivAt_const t (p*(v*a-b*x))).div (affine_derivative a b t) hm.ne')
  have two := inner.mul ((signedPower_derivative (x := y) (r := p-1) (by linarith)).comp t quotient)
  convert one.add two using 1 <;> try rfl
  dsimp [y]
  rw [show p-1-1=p-2 by ring]
  field_simp [hm.ne']
  ring


theorem powPerspective_tangent {p a b x v s : ℝ} (hp : 2<p) (hs : 0≤s)
    (hm : ∀ t ∈ Icc 0 s, 0<a+b*t) :
    powPerspective p a b x v 0+s*powPerspectiveDeriv p a b x v 0≤powPerspective p a b x v s := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  let F := powPerspective p a b x v
  let D := powPerspectiveDeriv p a b x v
  let DD (t : ℝ) := p*(p-1)*(v*a-b*x)^2*|(x+v*t)/(a+b*t)|^(p-2)/(a+b*t)^3
  have d t ht : HasDerivAt F (D t) t := powPerspective_hasDerivAt p a b x v t hp (hm t ht)
  have dd t ht : HasDerivAt D (DD t) t := powPerspective_hasDerivAt2 p a b x v t hp (hm t ht)
  have cv : ConvexOn ℝ (Icc 0 s) F :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 s) (fun t ht ↦ (d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (d t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ (dd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by
        dsimp only [DD]
        exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
          (sq_nonneg _)) (Real.rpow_nonneg (abs_nonneg _) _)) (pow_nonneg (hm t (interior_subset ht)).le _))
  have slope := cv.le_slope_of_hasDerivAt (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩)
    (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h (d 0 ⟨le_rfl,hs⟩)
  rw [slope_def_field,sub_zero] at slope
  have scaled := (le_div_iff₀ h).mp slope
  change F 0+s*D 0≤F s
  linarith only [scaled]


theorem signedPower_mul_self {r x : ℝ} (hr : 0<r) : signedPower r x*x=|x|^(r+1) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [signedPower_of_nonpos hr h.le,abs_of_neg h,Real.rpow_add (neg_pos.mpr h),Real.rpow_one]
    ring
  · simp [h,Real.zero_rpow (by linarith : r+1≠0)]
  · rw [signedPower,if_pos h.le,abs_of_pos h,Real.rpow_add h,Real.rpow_one]

theorem zero_strip_first_variation {p u b F y c : ℝ} (hp : 2<p) (hu : 0<u) :
    powPerspectiveDeriv p u (-u) F (-c*y) 0 -
      powPerspectiveDeriv p u (b-u) F ((1-c)*y) 0 =
    (p-1)*b*|F/u|^p-p*y*signedPower (p-1) (F/u) := by
  have moment := signedPower_mul_self (x := F/u) (r := p-1) (by linarith)
  rw [show p-1+1=p by ring] at moment
  unfold powPerspectiveDeriv
  simp only [mul_zero,add_zero]
  rw [← moment]
  field_simp [hu.ne']
  ring


theorem signedPower_strong_monotone {r x y : ℝ} (hr : 1≤r) (hxy : x≤y) :
    (2:ℝ)^(1-r)*(y-x)^r≤signedPower r y-signedPower r x := by
  have hr₀ : 0<r := zero_lt_one.trans_le hr
  have hgap : 0≤y-x := sub_nonneg.mpr hxy
  have hc : (2:ℝ)^(1-r)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hdiff := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hgap r)
  rw [one_mul] at hdiff
  by_cases hx : 0≤x
  · simp only [signedPower,if_pos hx,if_pos (hx.trans hxy)]
    have h := power_superadditive hr hx hgap
    rw [show x+(y-x)=y by ring] at h
    linarith only [h,hdiff]
  by_cases hy : y≤0
  · rw [signedPower_of_nonpos hr₀ hy,signedPower_of_nonpos hr₀ (hxy.trans hy)]
    have h := power_superadditive hr (neg_nonneg.mpr hy) hgap
    rw [show -y+(y-x)= -x by ring] at h
    linarith only [h,hdiff]
  · have hx' := neg_nonneg.mpr (le_of_not_ge hx)
    have hy' := (le_of_not_ge hy : 0≤y)
    have convex := (convexOn_rpow hr).2 (show -x∈Ici 0 from hx') (show y∈Ici 0 from hy')
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at convex
    rw [show (1/2:ℝ)* -x+1/2*y=(y-x)/2 by ring,Real.div_rpow hgap (by norm_num)] at convex
    have scale : (2:ℝ)^(1-r)=2/(2:ℝ)^r := by
      rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),Real.rpow_one]
    rw [scale,div_mul_eq_mul_div,signedPower_of_nonpos hr₀ (le_of_not_ge hx),signedPower,if_pos hy']
    rw [show 2*(y-x)^r/(2:ℝ)^r=2*((y-x)^r/(2:ℝ)^r) by ring]
    linarith only [convex]

private theorem power_bregman_of_le {p a b : ℝ} (hp : 2<p) (hab : a≤b) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*(b-a)^p≤|b|^p := by
  rcases hab.eq_or_lt with h | h
  · subst b
    simp [Real.zero_rpow (by linarith : p≠0)]
  let C := (2:ℝ)^(2-p)
  let F (t : ℝ) := |t|^p-|a|^p-p*signedPower (p-1) a*(t-a)-C*(t-a)^p
  have df (t : ℝ) : HasDerivAt F
      (p*signedPower (p-1) t-p*signedPower (p-1) a-C*(p*(t-a)^(p-1))) t := by
    have linear := (hasDerivAt_id t).sub_const a
    have constant := (abs_power_derivative t hp).sub_const (|a|^p)
    have power := (Real.hasDerivAt_rpow_const (x := t-a) (p := p) (Or.inr (by linarith))).comp t linear
    convert (constant.sub (linear.const_mul (p*signedPower (p-1) a))).sub (power.const_mul C) using 1 <;>
      first | rfl | ring
  have mono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t _ ↦ (df t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (df t).hasDerivWithinAt)
    intro t ht
    have hat : a≤t := (interior_subset ht).1
    have bound := signedPower_strong_monotone (r := p-1) (by linarith) hat
    rw [show 1-(p-1)=2-p by ring] at bound
    change C*(t-a)^(p-1)≤_ at bound
    have scaled := mul_le_mul_of_nonneg_left bound (by linarith : 0≤p)
    nlinarith only [scaled]
  have hF : F a≤F b := mono ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩ h.le
  dsimp only [F,C] at hF
  simp only [sub_self,mul_zero,Real.zero_rpow (by linarith : p≠0)] at hF
  linarith only [hF]

/-- A uniform lower bound for the power divergence, valid across zero. -/
theorem power_bregman {p a b : ℝ} (hp : 2<p) :
    |a|^p+p*signedPower (p-1) a*(b-a)+(2:ℝ)^(2-p)*|b-a|^p≤|b|^p := by
  rcases le_total a b with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact power_bregman_of_le hp h
  · have hNeg := power_bregman_of_le hp (neg_le_neg h)
    rw [abs_neg,abs_neg,show -b-(-a)=a-b by ring] at hNeg
    rw [abs_of_nonpos (sub_nonpos.mpr h),show -(b-a)=a-b by ring]
    simp only [signedPower_factor (show 1<p-1 by linarith),abs_neg] at hNeg ⊢
    nlinarith only [hNeg]



end HlawkaTwoPlusTwo

end

section

open Set
open scoped BigOperators

namespace HlawkaDualInterpolation

theorem convex_negative_power {r : ℝ} (hr : r≤0) :
    ConvexOn ℝ (Ioi (0:ℝ)) (fun x : ℝ ↦ x^r) := by
  have slope (x : ℝ) (hx : 0<x) : HasDerivAt (fun x : ℝ ↦ x^r) (r*x^(r-1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have differentiable : DifferentiableOn ℝ (fun x : ℝ ↦ x^r) (Ioi 0) :=
    fun x hx ↦ (slope x hx).differentiableAt.differentiableWithinAt
  apply MonotoneOn.convexOn_of_deriv (convex_Ioi (0:ℝ)) differentiable.continuousOn
  · simpa only [interior_Ioi] using differentiable
  · rw [interior_Ioi]
    intro x hx y hy hxy
    rw [(slope x hx).deriv,(slope y hy).deriv]
    exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hr

theorem negative_power_tangent {r x c : ℝ} (hr : r≤0) (hx : 0<x) (hc : 0<c) :
    c^r+(r*c^(r-1))*(x-c)≤x^r := by
  have convex := convex_negative_power hr
  have derivative : HasDerivAt (fun t : ℝ ↦ t^r) (r*c^(r-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc.ne')
  rcases lt_trichotomy c x with h | h | h
  · have secant := convex.le_slope_of_hasDerivAt (by exact hc) (by exact hx) h derivative
    rw [slope_def_field] at secant
    have inequality := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]
  · subst x
    simp
  · have secant := convex.slope_le_of_hasDerivAt (by exact hx) (by exact hc) h derivative
    rw [slope_def_field] at secant
    have inequality := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [inequality]

private theorem quadratic_derivative (M x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (M/2)*y^2) (M*x) x := by
  convert ((hasDerivAt_id x).pow 2).const_mul (M/2) using 1 <;> first | rfl | (simp only [id_eq]; ring)

private theorem concave_sub_quadratic {lo hi M : ℝ} {F D DD : ℝ → ℝ}
    (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    ConcaveOn ℝ (Icc lo hi) (fun x : ℝ ↦ F x-(M/2)*x^2) := by
  have linear (x : ℝ) : HasDerivAt (fun y : ℝ ↦ M*y) M x := by
    simpa using (hasDerivAt_id x).const_mul M
  exact
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun x ↦ D x-M*x) (f'' := fun x ↦ DD x-M)
      (convex_Icc lo hi) (hF.sub ((continuous_const.mul (continuous_id.pow 2)).continuousOn))
      (fun x hx ↦ (hD x hx).sub (quadratic_derivative M x).hasDerivWithinAt)
      (fun x hx ↦ (hDD x hx).sub (linear x).hasDerivWithinAt)
      (fun x hx ↦ sub_nonpos.mpr (hBound x hx))

/-- An upper bound on the second derivative controls the loss from using
endpoint lower bounds. -/
theorem lower_chord_of_second_derivative {lo hi M t : ℝ} {F D DD : ℝ → ℝ}
    (hInt : lo≤hi) (ht : 0≤t) (ht₁ : t≤1) (hM : 0≤M) (hF : ContinuousOn F (Icc lo hi))
    (hD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt F (D x) (interior (Icc lo hi)) x)
    (hDD : ∀ x ∈ interior (Icc lo hi), HasDerivWithinAt D (DD x) (interior (Icc lo hi)) x)
    (hBound : ∀ x ∈ interior (Icc lo hi), DD x≤M) :
    (1-t)*F lo+t*F hi-M*(hi-lo)^2/8 ≤ F ((1-t)*lo+t*hi) := by
  have concave := concave_sub_quadratic hF hD hDD hBound
  have h := concave.2 (show lo ∈ Icc lo hi from ⟨le_rfl,hInt⟩) (show hi ∈ Icc lo hi from ⟨hInt,le_rfl⟩)
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at h
  have hVariance : (1-t)*lo^2+t*hi^2-((1-t)*lo+t*hi)^2=t*(1-t)*(hi-lo)^2 := by ring
  have hMax : t*(1-t)≤1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have hScale := mul_le_mul_of_nonneg_left hMax (mul_nonneg (by positivity : 0≤M/2) (sq_nonneg (hi-lo)))
  nlinarith only [h,hScale,congrArg (fun x : ℝ ↦ M/2*x) hVariance]

theorem upper_taylor_of_second_derivative {s M : ℝ} {F D DD : ℝ → ℝ}
    (hs : 0≤s) (hF : ContinuousOn F (Icc 0 s)) (hD₀ : HasDerivAt F (D 0) 0)
    (hD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt F (D x) (interior (Icc 0 s)) x)
    (hDD : ∀ x ∈ interior (Icc 0 s), HasDerivWithinAt D (DD x) (interior (Icc 0 s)) x)
    (hBound : ∀ x ∈ interior (Icc 0 s), DD x≤M) :
    F s≤F 0+s*D 0+(M/2)*s^2 := by
  rcases hs.eq_or_lt with h | h
  · simp [← h]
  have concave := concave_sub_quadratic hF hD hDD hBound
  have secant := concave.slope_le_of_hasDerivAt
    (show (0:ℝ) ∈ Icc 0 s from ⟨le_rfl,hs⟩) (show s ∈ Icc 0 s from ⟨hs,le_rfl⟩) h
    (hD₀.sub (quadratic_derivative M 0))
  rw [slope_def_field,sub_zero,zero_pow (by decide : 2≠0),mul_zero,sub_zero,mul_zero,sub_zero] at secant
  have scaled := (div_le_iff₀ h).mp secant
  linarith only [scaled]


/-- A lower bound on the scalar cap from the light weight and a cyclic trial. -/
theorem light_cap_lower {q K w : ℝ} (hq : 1≤q) (hK : 1≤K) (hw : 0≤w) (hw₂ : w≤1/2) :
    1+q*((1-2*w)*(1-1/K))≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have Kpos : 0<K := zero_lt_one.trans_le hK
  have inv_nonneg : 0≤1/K := div_nonneg zero_le_one Kpos.le
  have inv_le : 1/K≤1 := (div_le_iff₀ Kpos).2 (by simpa using hK)
  have bi := (convexOn_rpow hq).2 (show (1/K)∈Ici 0 from inv_nonneg)
    (show (2-1/K)∈Ici 0 by exact sub_nonneg.mpr (inv_le.trans (by norm_num)))
    hw (by linarith : 0≤1-w) (by ring : w+(1-w)=1)
  simp only [smul_eq_mul] at bi
  have change_mean : w*(1/K)+(1-w)*(2-1/K)=1+(1-2*w)*(1-1/K) := by ring
  rw [change_mean] at bi
  have mean_change : 0≤(1-2*w)*(1-1/K) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr inv_le)
  exact (one_add_mul_self_le_rpow_one_add (by linarith only [mean_change]) hq).trans bi


theorem light_cap_centered_quadratic {q K w : ℝ} (hqL : 1≤q) (hqU : q≤2)
    (hK : 1≤K) (hw : w≤1/2) :
    1+(q*(q-1)/2)*(1-1/K)^2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  let d := 1-1/K
  have hK₀ : 0<K := zero_lt_one.trans_le hK
  have hd : 0≤d := sub_nonneg.mpr ((div_le_iff₀ hK₀).2 (by simpa using hK))
  have hd₁ : d<1 := by dsimp only [d]; linarith only [one_div_pos.mpr hK₀]
  let F (t : ℝ) := ((1-t)^q+(1+t)^q)/2
  let D (t : ℝ) := (-q*(1-t)^(q-1)+q*(1+t)^(q-1))/2
  let DD (t : ℝ) := q*(q-1)*((1-t)^(q-2)+(1+t)^(q-2))/2
  have positive {t : ℝ} (ht : t∈Icc 0 d) : 0<1-t ∧ 0<1+t :=
    ⟨sub_pos.mpr (ht.2.trans_lt hd₁),by linarith only [ht.1]⟩
  have leftSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1-z)^r) (-r*(1-t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_sub 1).rpow_const (p := r) (Or.inl (positive ht).1.ne'))
  have rightSide (t : ℝ) (ht : t∈Icc 0 d) (r : ℝ) :
      HasDerivAt (fun z : ℝ ↦ (1+z)^r) (r*(1+t)^(r-1)) t := by
    simpa using (((hasDerivAt_id t).const_add 1).rpow_const (p := r) (Or.inl (positive ht).2.ne'))
  have first (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt F (D t) t :=
    ((leftSide t ht q).add (rightSide t ht q)).div_const 2
  have second (t : ℝ) (ht : t∈Icc 0 d) : HasDerivAt D (DD t) t := by
    have h := (((leftSide t ht (q-1)).const_mul (-q)).add
      ((rightSide t ht (q-1)).const_mul q)).div_const 2
    have identity : DD t=((-q)*(-(q-1)*(1-t)^(q-1-1))+q*((q-1)*(1+t)^(q-1-1)))/2 := by
      dsimp only [DD]
      rw [show q-1-1=q-2 by ring]
      ring
    rw [identity]
    exact h
  have bound (t : ℝ) (ht : t∈Icc 0 d) : q*(q-1)≤DD t := by
    have nq : q-2≤0 := sub_nonpos.mpr hqU
    have a := negative_power_tangent nq (positive ht).1 (zero_lt_one : (0:ℝ)<1)
    have b := negative_power_tangent nq (positive ht).2 (zero_lt_one : (0:ℝ)<1)
    simp only [Real.one_rpow, mul_one] at a b
    have average : 1≤((1-t)^(q-2)+(1+t)^(q-2))/2 := by linarith only [a,b]
    have h := mul_le_mul_of_nonneg_left average (by positivity : 0≤q*(q-1))
    dsimp only [DD]
    linarith only [h]
  have taylor := upper_taylor_of_second_derivative (M := -(q*(q-1))) hd
    (fun t ht ↦ (first t ht).neg.continuousAt.continuousWithinAt)
    (first 0 ⟨le_rfl,hd⟩).neg
    (fun t ht ↦ (first t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ (second t (interior_subset ht)).neg.hasDerivWithinAt)
    (fun t ht ↦ neg_le_neg (bound t (interior_subset ht)))
  simp only [Pi.neg_apply,show F 0=1 by simp [F], show D 0=0 by simp [D],neg_zero,mul_zero,add_zero] at taylor
  have centered : 1+q*(q-1)/2*d^2≤F d := by linarith only [taylor]
  have rise := Real.rpow_le_rpow (positive (t := d) ⟨hd,le_rfl⟩).1.le
    (by linarith only [hd] : 1-d≤1+d) (zero_le_one.trans hqL)
  have weighted := mul_le_mul_of_nonneg_left rise (show 0≤1/2-w by linarith only [hw])
  have shifted : F d≤w*(1-d)^q+(1-w)*(1+d)^q := by
    dsimp only [F]
    linarith only [weighted]
  rw [show 1-d=1/K by dsimp only [d]; ring,show 1+d=2-1/K by dsimp only [d]; ring] at shifted
  exact centered.trans shifted


end HlawkaDualInterpolation

end

section

open Set HlawkaTwoPlusTwo HlawkaDualInterpolation

namespace HlawkaDualTwoLightPower

set_option autoImplicit false

noncomputable def divergence (p b h : ℝ) : ℝ :=
  |b+h|^p-|b|^p-p*signedPower (p-1) b*h

private theorem line_deriv {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ |b+h*x|^p) (p*h*signedPower (p-1) (b+h*t)) t := by
  have hFun : powPerspective p 1 0 b h = (fun x : ℝ ↦ |b+h*x|^p) := by
    funext x
    simp [powPerspective]
  have d := powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa [powPerspectiveDeriv] using d

private theorem line_deriv2 {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) (p*(p-1)*h^2*|b+h*t|^(p-2)) t := by
  have hFun : powPerspectiveDeriv p 1 0 b h = (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) := by
    funext x
    simp [powPerspectiveDeriv]
  have d := powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa using d

theorem divergence_nonneg {p b h : ℝ} (hp : 2<p) : 0≤divergence p b h := by
  have hT := powPerspective_tangent (p := p) (a := 1) (b := 0) (x := b) (v := h) (s := 1)
    hp zero_le_one (by intro t _; norm_num)
  simp [powPerspective,powPerspectiveDeriv] at hT
  unfold divergence
  nlinarith only [hT]

theorem divergence_upper_of_endpoints {p b h R : ℝ} (hp : 2<p)
    (hStart : |b|≤R) (hEnd : |b+h|≤R) :
    divergence p b h≤(p*(p-1)/2)*h^2*R^(p-2) := by
  let M := p*(p-1)*h^2*R^(p-2)
  have continuous : ContinuousOn (fun x : ℝ ↦ |b+h*x|^p) (Icc 0 1) :=
    fun _ _ ↦ (line_deriv hp).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      p*(p-1)*h^2*|b+h*x|^(p-2)≤M := by
    have ht := interior_subset hx
    have ab : |b+h*x|≤R := calc
      _ = |(1-x)*b+x*(b+h)| := by congr 1; ring
      _ ≤ |(1-x)*b|+|x*(b+h)| := abs_add_le ..
      _ = (1-x)*|b|+x*|b+h| := by
        rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
      _ ≤ (1-x)*R+x*R := add_le_add (mul_le_mul_of_nonneg_left hStart (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hEnd ht.1)
      _ = R := by ring
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ab (by linarith))
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _))
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := M) zero_le_one
    continuous (line_deriv (b := b) (h := h) (t := 0) hp)
    (fun t _ ↦ (line_deriv (t := t) hp).hasDerivWithinAt)
    (fun t _ ↦ (line_deriv2 (t := t) hp).hasDerivWithinAt) bound
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at hT
  unfold divergence
  dsimp [M] at hT
  linarith only [hT,show p*h*signedPower (p-1) b=p*signedPower (p-1) b*h by ring,
    show p*(p-1)*h^2*R^(p-2)/2=(p*(p-1)/2)*h^2*R^(p-2) by ring]

theorem divergence_upper {p b h : ℝ} (hp : 2<p) :
    divergence p b h≤(p*(p-1)/2)*h^2*(|b|+|h|)^(p-2) :=
  divergence_upper_of_endpoints hp (le_add_of_nonneg_right (abs_nonneg h)) (abs_add_le ..)

private theorem nonnegative_align {p b h : ℝ} (hp : 2<p) (hb : 0≤b) (hh : 0≤h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  let C := h^2*(b+h)^(p-2)
  let F (x : ℝ) := |b+h*x|^p-C*x^p
  let D (x : ℝ) := p*h*signedPower (p-1) (b+h*x)-C*(p*x^(p-1))
  let DD (x : ℝ) := p*(p-1)*h^2*|b+h*x|^(p-2)-C*(p*(p-1)*x^(p-2))
  have d (t : ℝ) : HasDerivAt F (D t) t :=
    (line_deriv hp).sub ((Real.hasDerivAt_rpow_const (Or.inr (by linarith))).const_mul C)
  have dd (t : ℝ) : HasDerivAt D (DD t) t := by
    have hpower := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have raw := (line_deriv2 (p := p) (b := b) (h := h) (t := t) hp).sub ((hpower.const_mul p).const_mul C)
    rw [show p-1-1=p-2 by ring] at raw
    convert raw using 1 <;> first | rfl | (dsimp only [DD]; ring)
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) : -DD x≤0 := by
    obtain ⟨hx0,hx1⟩ := interior_subset hx
    have hrel : x*(b+h)≤ |b+h*x| := by
      rw [abs_of_nonneg (add_nonneg hb (mul_nonneg hh hx0))]
      nlinarith only [mul_nonneg hb (sub_nonneg.mpr hx1)]
    have gap := Real.rpow_le_rpow (mul_nonneg hx0 (add_nonneg hb hh)) hrel (by linarith : 0≤p-2)
    rw [Real.mul_rpow hx0 (add_nonneg hb hh)] at gap
    have scaled := mul_le_mul_of_nonneg_left gap
      (mul_nonneg (mul_nonneg (by linarith : 0≤p) (by linarith : 0≤p-1)) (sq_nonneg h))
    dsimp [DD,C]
    nlinarith only [scaled]
  have hT := upper_taylor_of_second_derivative (s := (1:ℝ)) (M := 0) zero_le_one
    (fun t _ ↦ (d t).neg.continuousAt.continuousWithinAt) (d 0).neg
    (fun t _ ↦ (d t).neg.hasDerivWithinAt) (fun t _ ↦ (dd t).neg.hasDerivWithinAt) bound
  simp [F,D,Real.zero_rpow (by linarith : p≠0),Real.zero_rpow (by linarith : p-1≠0)] at hT
  rw [abs_of_nonneg hb,abs_of_nonneg hh]
  change C≤divergence p b h
  unfold divergence
  nlinarith only [hT]

theorem divergence_aligned_lower {p b h : ℝ} (hp : 2<p) (hAlign : 0≤b*h) :
    h^2*(|b|+|h|)^(p-2)≤divergence p b h := by
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have hh : h≤0 := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_neg_of_pos hb hbad)
    have hT := nonnegative_align hp (neg_nonneg.mpr hb.le) (neg_nonneg.mpr hh)
    have hSigned : signedPower (p-1) (-b)=-signedPower (p-1) b := by
      rw [signedPower_of_nonpos (by linarith : 0<p-1) hb.le]
      simp [signedPower,neg_nonneg.mpr hb.le]
    have hNeg : divergence p (-b) (-h)=divergence p b h := by
      unfold divergence
      rw [← neg_add,abs_neg,abs_neg,hSigned]
      ring
    rw [hNeg,abs_neg,abs_neg,neg_sq] at hT
    exact hT
  · subst b
    rw [divergence,abs_zero,zero_add,zero_add,Real.zero_rpow (by linarith : p≠0)]
    have hSigned : signedPower (p-1) (0:ℝ)=0 := by
      simp [signedPower,Real.zero_rpow (by linarith : p-1≠0)]
    rw [hSigned,mul_zero,zero_mul,sub_zero,sub_zero,← sq_abs,← Real.rpow_two]
    rcases eq_or_lt_of_le (abs_nonneg h) with h0 | h0
    · rw [← h0,Real.zero_rpow (by norm_num : (2:ℝ)≠0),zero_mul,
        Real.zero_rpow (by linarith : p≠0)]
    · rw [← Real.rpow_add h0,show (2:ℝ)+(p-2)=p by ring]
  · have hh : 0≤h := by
      by_contra! hbad
      exact (not_lt_of_ge hAlign) (mul_neg_of_pos_of_neg hb hbad)
    exact nonnegative_align hp hb.le hh

private theorem power_quadratic_envelope {p z : ℝ} (hp : 2<p) (hz : 0≤z) :
    z^2≤1-2/p+(2/p)*z^p := by
  have ppos : 0<p := by linarith
  have weight : 0≤1-2/p := sub_nonneg.mpr ((div_le_iff₀ ppos).2 (by linarith))
  have amgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1-2/p) (w₂ := 2/p) (p₁ := 1) (p₂ := z^p) weight (by positivity)
    zero_le_one (Real.rpow_nonneg hz p) (by ring)
  rw [Real.one_rpow,one_mul,← Real.rpow_mul hz,
    show p*(2/p)=2 by field_simp [ppos.ne'],Real.rpow_two,mul_one] at amgm
  exact amgm

theorem maximum_quadratic_minus_power {p A B t : ℝ} (hp : 2<p)
    (hA : 0<A) (hB : 0<B) (ht : 0≤t) :
    A*t^2-B*t^p≤(1-2/p)*A*(2*A/(p*B))^(2/(p-2)) := by
  have ppos : 0<p := by linarith
  have rpos : 0<p-2 := by linarith
  let base := 2*A/(p*B)
  let T := base^(1/(p-2))
  have hbase : 0<base := by dsimp [base]; positivity
  have hT : 0<T := Real.rpow_pos_of_pos hbase _
  have hCritical : T^(p-2)=base := by
    dsimp [T]
    rw [← Real.rpow_mul hbase.le,show (1/(p-2))*(p-2)=1 by field_simp [rpos.ne'],Real.rpow_one]
  have hpSplit : T^p=T^2*T^(p-2) := by
    rw [← Real.rpow_two,← Real.rpow_add hT,show (2:ℝ)+(p-2)=p by ring]
  have coeff : B*T^p=(2/p)*A*T^2 := by
    rw [hpSplit,hCritical]
    dsimp [base]
    field_simp [ppos.ne',hB.ne']
  have hT2 : T^2=base^(2/(p-2)) := by
    rw [← Real.rpow_two,show T=base^(1/(p-2)) from rfl,← Real.rpow_mul hbase.le]
    congr 1
    ring
  let z := t/T
  have hz : 0≤z := div_nonneg ht hT.le
  have htEq : t=T*z := by dsimp [z]; field_simp [hT.ne']
  have htSq : t^2=T^2*z^2 := by rw [htEq,mul_pow]
  have htPow : t^p=T^p*z^p := by rw [htEq,Real.mul_rpow hT.le hz]
  have sub := power_quadratic_envelope hp hz
  calc
    _ = (A*T^2)*(z^2-(2/p)*z^p) := by
      rw [htSq,htPow,show B*(T^p*z^p)=(B*T^p)*z^p by ring,coeff]
      ring
    _ ≤ (A*T^2)*(1-2/p) :=
      mul_le_mul_of_nonneg_left (by linarith only [sub]) (mul_nonneg hA.le (sq_nonneg T))
    _ = _ := by rw [hT2]; ring


end HlawkaDualTwoLightPower

end

section

open Set MeasureTheory HlawkaTwoPlusTwo HlawkaDualTwoLightPower

namespace HlawkaDualTwoLightIntegral

set_option autoImplicit false

noncomputable def remainderIntegrand (p b h t : ℝ) : ℝ :=
  (1-t)*(p*(p-1)*h^2*|b+h*t|^(p-2))

theorem divergence_integral {p b h : ℝ} (hp : 2<p) :
    divergence p b h=∫ t in (0:ℝ)..1,remainderIntegrand p b h t := by
  let F := powPerspective p 1 0 b h
  let D := powPerspectiveDeriv p 1 0 b h
  let DD (t : ℝ) := p*(p-1)*h^2*|b+h*t|^(p-2)
  have d (t : ℝ) : HasDerivAt F (D t) t :=
    powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  have dd (t : ℝ) : HasDerivAt D (DD t) t := by
    simpa [DD] using powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  have hD : Continuous D := continuous_iff_continuousAt.2 fun t ↦ (dd t).continuousAt
  have hDD : Continuous DD := by
    dsimp [DD]
    have base : Continuous (fun t : ℝ ↦ |b+h*t|) := by fun_prop
    exact (base.rpow_const (fun _ ↦ Or.inr (by linarith))).const_mul _
  have hLinear : Continuous (fun t : ℝ ↦ 1-t) := by fun_prop
  have dLinear (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1-x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  have byParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (u := fun t : ℝ ↦ 1-t) (u' := fun _ : ℝ ↦ -1) (v := D) (v' := DD)
    hLinear.continuousOn hD.continuousOn (fun t _ ↦ dLinear t) (fun t _ ↦ dd t)
    (continuous_const.intervalIntegrable 0 1) (hDD.intervalIntegrable 0 1)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ ↦ d t) (hD.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1,remainderIntegrand p b h t) = (1-1)*D 1-(1-0)*D 0-
    ∫ t in (0:ℝ)..1,(-1:ℝ)*D t at byParts
  rw [intervalIntegral.integral_const_mul,ftc] at byParts
  unfold divergence
  simp [F,D,powPerspective,powPerspectiveDeriv] at byParts
  nlinarith only [byParts]

private theorem continuous_remainder {p : ℝ} (hp : 2<p) (b h : ℝ) :
    Continuous (remainderIntegrand p b h) := by
  unfold remainderIntegrand
  have base : Continuous (fun t : ℝ ↦ |b+h*t|^ (p-2)) := by
    apply Continuous.rpow_const (by fun_prop)
    intro t
    exact Or.inr (by linarith)
  fun_prop

private theorem quarter_integral : (∫ t in (0:ℝ)..(1/4:ℝ),1-t)=7/32 := by
  let F (t : ℝ) := t-t^2/2
  have d (t : ℝ) : HasDerivAt F (1-t) t := by
    have dt := (hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)
    convert dt using 1 <;> first | rfl | (simp [F] <;> ring)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := fun t : ℝ ↦ 1-t)
    (a := (0:ℝ)) (b := 1/4) (fun t _ ↦ d t)
    ((show Continuous (fun t : ℝ ↦ 1-t) by fun_prop).intervalIntegrable 0 _)
  norm_num [F] at h
  exact h

theorem divergence_base_quadratic {p b h : ℝ} (hp : 2<p)
    (hs : (1/2:ℝ)≤p*(p-1)*(7/32)*(1/2:ℝ)^(p-2)) :
    (1/2)*h^2*|b|^(p-2)≤divergence p b h := by
  let q := p-2
  have hq : 0<q := by dsimp [q]; linarith
  have absb := abs_nonneg b
  have absh := abs_nonneg h
  have hW : 0≤p*(p-1)*h^2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg h)
  by_cases hSmall : |h|≤2*|b|
  · let K := p*(p-1)*h^2*(|b|/2)^q
    let g := remainderIntegrand p b h
    have cg : Continuous g := continuous_remainder hp b h
    have c1 := cg.intervalIntegrable (μ := volume) 0 (1/4)
    have c2 := cg.intervalIntegrable (μ := volume) (1/4) 1
    have hg0 (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤g t :=
      mul_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg hW (Real.rpow_nonneg (abs_nonneg _) _))
    have upper : 0≤∫ t in (1/4:ℝ)..1,g t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ hg0 t ⟨by linarith [ht.1],ht.2⟩
    have lower := intervalIntegral.integral_mono_on (a := (0:ℝ)) (b := 1/4) (by norm_num)
      ((show Continuous (fun t : ℝ ↦ K*(1-t)) by fun_prop).intervalIntegrable 0 (1/4)) c1
      (fun t ht ↦ by
        have hb₀ : |b|/2≤ |b+h*t| := by
          have triangle := abs_add_le (b+h*t) (-(h*t))
          rw [show b+h*t+ -(h*t)=b by ring,abs_neg,abs_mul,abs_of_nonneg ht.1] at triangle
          have hControl : |h| * t≤ |b|/2 := calc
            _ ≤ |h| * (1/4) := mul_le_mul_of_nonneg_left ht.2 absh
            _ ≤ _ := by linarith only [hSmall]
          linarith only [triangle,hControl]
        have hb₁ := Real.rpow_le_rpow (by positivity : 0≤ |b|/2) hb₀ hq.le
        have hb₂ := mul_le_mul_of_nonneg_left hb₁ hW
        have hb₃ := mul_le_mul_of_nonneg_left hb₂ (show 0≤1-t by linarith [ht.2])
        dsimp [K,g,remainderIntegrand,q] at *
        nlinarith only [hb₃])
    rw [intervalIntegral.integral_const_mul,quarter_integral] at lower
    rw [divergence_integral hp,← intervalIntegral.integral_add_adjacent_intervals c1 c2]
    change _≤(∫ t in (0:ℝ)..(1/4:ℝ),g t)+(∫ t in (1/4:ℝ)..1,g t)
    have hScale : (1/2)*h^2*|b|^q≤K*(7/32) := by
      have div := Real.div_rpow absb (by norm_num : (0:ℝ)≤2) (z := q)
      have inv : (1/2:ℝ)^q=1/(2:ℝ)^q := by rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow]
      rw [inv] at hs
      have hNonneg := mul_nonneg (sq_nonneg h) (Real.rpow_nonneg absb q)
      have hCarry := mul_le_mul_of_nonneg_right hs hNonneg
      dsimp [K]
      rw [div]
      dsimp [q] at hCarry ⊢
      simp only [div_eq_mul_inv,one_mul] at hCarry ⊢
      nlinarith only [hCarry]
    nlinarith only [lower,upper,hScale]
  · have hLarge : 2*|b|≤ |h| := (lt_of_not_ge hSmall).le
    have hb₀ : |b|≤ |h|/2 := by linarith
    have hb₁ := Real.rpow_le_rpow absb hb₀ hq.le
    have hB := power_bregman (a := b) (b := b+h) hp
    rw [show b+h-b=h by ring] at hB
    have hb : (2:ℝ)^(2-p)*|h|^p≤divergence p b h := by unfold divergence; linarith only [hB]
    have hm : |h|≠0 := by intro h0; linarith only [h0,lt_of_not_ge hSmall,absb]
    have pos : 0 < |h| := lt_of_le_of_ne absh hm.symm
    have factor : (|h|/2)^q*h^2=(2:ℝ)^(2-p)*|h|^p := by
      rw [Real.div_rpow absh (by norm_num : (0:ℝ)≤2),← sq_abs,← Real.rpow_two,
        div_mul_eq_mul_div,← Real.rpow_add pos,show q+2=p by dsimp [q]; ring,
        show 2-p=-q by dsimp [q]; ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      ring
    have goal := mul_le_mul_of_nonneg_right hb₁ (sq_nonneg h)
    rw [factor] at goal
    change (1/2)*h^2*|b|^q≤_
    have nonneg := mul_nonneg (sq_nonneg h) (Real.rpow_nonneg absb q)
    nlinarith only [goal,hb,nonneg]


end HlawkaDualTwoLightIntegral

end

section

open Set

namespace HlawkaDualTwoLight

set_option autoImplicit false

noncomputable def perspective (F : ℝ → ℝ) (m y : ℝ) : ℝ := m*F (y/m)

theorem perspective_mix {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    {a b m n x y : ℝ} (ha : 0≤a) (hb : 0≤b) (hm : 0<m) (hn : 0<n)
    (hab : a+b=1) :
    perspective F (a*m+b*n) (a*x+b*y)≤a*perspective F m x+b*perspective F n y := by
  let M := a*m+b*n
  have hM : 0<M := by
    rcases ha.eq_or_lt with h | h
    · have hb' : b=1 := by linarith
      simpa [M,← h,hb'] using hn
    · exact add_pos_of_pos_of_nonneg (mul_pos h hm) (mul_nonneg hb hn.le)
  have hmass : a*m/M+b*n/M=1 := by rw [← add_div]; exact div_self hM.ne'
  have hpoint : (a*m/M)*(x/m)+(b*n/M)*(y/n)=(a*x+b*y)/M := by
    field_simp [hM.ne',hm.ne',hn.ne'] <;> ring
  have hj := hF.2 (mem_univ (x/m)) (mem_univ (y/n))
    (div_nonneg (mul_nonneg ha hm.le) hM.le)
    (div_nonneg (mul_nonneg hb hn.le) hM.le) hmass
  simp only [smul_eq_mul,hpoint] at hj
  unfold perspective
  change M*F ((a*x+b*y)/M)≤a*(m*F (x/m))+b*(n*F (y/n))
  calc
    _ ≤ M*((a*m/M)*F (x/m)+(b*n/M)*F (y/n)) := mul_le_mul_of_nonneg_left hj hM.le
    _ = (M*(a*m/M))*F (x/m)+(M*(b*n/M))*F (y/n) := by ring
    _ = _ := by
      rw [show M*(a*m/M)=a*m by field_simp [hM.ne'],show M*(b*n/M)=b*n by field_simp [hM.ne']]
      ring

noncomputable def heavy (F : ℝ → ℝ) (δ u : ℝ) : ℝ :=
  (perspective F (1+δ) u+perspective F (1-δ) (-u))/2

noncomputable def paired (F : ℝ → ℝ) (δ ζ h : ℝ) : ℝ := heavy F (-ζ*δ) h

private theorem mass_pos {δ ζ : ℝ} (hδ : |δ|<1) (hζ : |ζ|≤1) :
    0<1 + -ζ*δ ∧ 0<1- -ζ*δ := by
  have h : |-ζ*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |ζ| * |δ| ≤ 1 * |δ| := mul_le_mul_of_nonneg_right hζ (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  exact ⟨by linarith only [(abs_lt.mp h).1],by linarith only [(abs_lt.mp h).2]⟩

theorem paired_mix {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) {δ s t u v a b : ℝ}
    (hδ : |δ|<1) (hs : |s|≤1) (ht : |t|≤1) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    paired F δ (a*s+b*t) (a*u+b*v)≤a*paired F δ s u+b*paired F δ t v := by
  obtain ⟨hs₀,hs₁⟩ := mass_pos hδ hs
  obtain ⟨ht₀,ht₁⟩ := mass_pos hδ ht
  have h0 := perspective_mix hF ha hb hs₀ ht₀ hab (x := u) (y := v)
  have h1 := perspective_mix hF ha hb hs₁ ht₁ hab (x := -u) (y := -v)
  have l0 : a*(1 + -s*δ)+b*(1 + -t*δ)=1 + -(a*s+b*t)*δ := by
    linear_combination hab
  have l1 : a*(1- -s*δ)+b*(1- -t*δ)=1- -(a*s+b*t)*δ := by
    linear_combination hab
  rw [l0] at h0
  rw [l1,show a*(-u)+b*(-v)=-(a*u+b*v) by ring] at h1
  unfold paired heavy
  nlinarith only [h0,h1]

private theorem paired_zero {F : ℝ → ℝ} (h0 : F 0=0) (δ : ℝ) : paired F δ 0 0=0 := by
  simp [paired,heavy,perspective,h0]

private theorem paired_one (F : ℝ → ℝ) (δ u : ℝ) : paired F δ 1 (-u)=heavy F δ u := by
  simp only [paired,heavy,neg_mul,one_mul,sub_neg_eq_add,neg_neg]
  rw [show 1 + -δ=1-δ by ring,add_comm]

private theorem paired_neg_one (F : ℝ → ℝ) (δ u : ℝ) : paired F δ (-1) u=heavy F δ u := by
  simp [paired]

theorem paired_contract {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F) (h0 : F 0=0)
    {δ ζ u : ℝ} (hδ : |δ|<1) (hζ : |ζ|≤1) :
    paired F δ ζ (-ζ*u)≤ |ζ| * heavy F δ u := by
  have hAbs : 0≤|ζ| := abs_nonneg _
  have hComp := sub_nonneg.mpr hζ
  have hmass : |ζ|+(1-|ζ|)=1 := by ring
  rcases le_or_gt 0 ζ with h | h
  · have claim := paired_mix hF hδ (s := 1) (t := 0) (u := -u) (v := 0)
        (by norm_num) (by norm_num) hAbs hComp hmass
    simpa only [mul_one,mul_zero,add_zero,abs_of_nonneg h,mul_neg,← neg_mul,
      paired_zero h0,paired_one] using claim
  · have claim := paired_mix hF hδ (s := -1) (t := 0) (u := u) (v := 0)
        (by norm_num) (by norm_num) hAbs hComp hmass
    simpa only [abs_of_neg h,mul_neg,mul_one,neg_neg,mul_zero,add_zero,
      paired_zero h0,paired_neg_one] using claim

theorem paired_perturb {F : ℝ → ℝ} (hF : ConvexOn ℝ univ F)
    {δ η u v : ℝ} (hδ : |δ|<1) (hη : |η|<1) :
    paired F δ η (v-η*u)≤ |η| * heavy F δ u+(1-|η|)*paired F δ 0 (v/(1-|η|)) := by
  have eps : 0<1-|η| := sub_pos.mpr hη
  have hsum : |η|+(1-|η|)=1 := by ring
  have scaled : (1-|η|)*(v/(1-|η|))=v := by field_simp [eps.ne']
  rcases le_or_gt 0 η with h | h
  · have mix := paired_mix hF hδ (s := 1) (t := 0) (u := -u) (v := v/(1-|η|))
      (by norm_num) (by norm_num) (abs_nonneg η) eps.le hsum
    have e0 : |η| * 1 + (1-|η|)*0 = η := by simp [abs_of_nonneg h]
    have e1 : |η| * -u + (1-|η|)*(v/(1-|η|)) = v-η*u := by
      rw [scaled,abs_of_nonneg h]
      ring
    simpa only [e0,e1,paired_one] using mix
  · have mix := paired_mix hF hδ (s := -1) (t := 0) (u := u) (v := v/(1-|η|))
      (by norm_num) (by norm_num) (abs_nonneg η) eps.le hsum
    have e0 : |η| * (-1) + (1-|η|)*0 = η := by simp [abs_of_neg h]
    have e1 : |η| * u + (1-|η|)*(v/(1-|η|)) = v-η*u := by
      rw [scaled,abs_of_neg h]
      ring
    simpa only [e0,e1,paired_neg_one] using mix


end HlawkaDualTwoLight

end

section

open Set HlawkaTwoPlusTwo HlawkaDualTwoLight HlawkaDualTwoLightPower

namespace HlawkaDualTwoLightMoment

set_option autoImplicit false

theorem divergence_convex {p g : ℝ} (hp : 2<p) : ConvexOn ℝ univ (divergence p g) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hMass
  simp only [smul_eq_mul]
  have hArg : g+(a*x+c*y)=a*(g+x)+c*(g+y) := by linear_combination -g*hMass
  have triangle : |a*(g+x)+c*(g+y)|≤a*|g+x|+c*|g+y| := by
    simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hc] using abs_add_le (a*(g+x)) (c*(g+y))
  have h1 := Real.rpow_le_rpow (abs_nonneg _) triangle (by linarith : 0≤p)
  have h2 := (convexOn_rpow (by linarith : 1≤p)).2 (abs_nonneg (g+x)) (abs_nonneg (g+y)) ha hc hMass
  simp only [smul_eq_mul] at h2
  have h := h1.trans h2
  rw [← hArg] at h
  have mass : (a+c)*|g|^p=|g|^p := by rw [hMass,one_mul]
  unfold divergence
  nlinarith only [h,mass]

theorem power_subadd {e c a b : ℝ} (he : 0≤e) (hc : 1≤c)
    (hpow : (2:ℝ)^(e-1)≤c) (ha : 0≤a) (hb : 0≤b) :
    (a+b)^e≤c*(a^e+b^e) := by
  by_cases h : e≤1
  · have ha' := Real.rpow_add_le_add_rpow ha hb he h
    have hsum := add_nonneg (Real.rpow_nonneg ha e) (Real.rpow_nonneg hb e)
    exact ha'.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc hsum)
  · have h0 := NNReal.rpow_add_le_mul_rpow_add_rpow (⟨a,ha⟩ : NNReal) ⟨b,hb⟩ (le_of_not_ge h)
    have h1 : (a+b)^e≤(2:ℝ)^(e-1)*(a^e+b^e) := by exact_mod_cast h0
    exact h1.trans (mul_le_mul_of_nonneg_right hpow
      (add_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)))

private theorem perspective_power (p m x : ℝ) (hm : 0<m) :
    m*|x/m|^p=m^(1-p)*|x|^p := by
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,
    Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem perspective_divergence_nonneg {p g m u : ℝ} (hp : 2<p) (hm : 0<m) :
    0≤perspective (divergence p g) m u :=
  mul_nonneg hm.le (divergence_nonneg hp)

theorem heavy_nonneg {p g η v : ℝ} (hp : 2<p) (hη : |η|<1) :
    0≤heavy (divergence p g) η v := by
  have h₁ : 0<1+η := by linarith only [(abs_lt.mp hη).1]
  have h₂ : 0<1-η := by linarith only [(abs_lt.mp hη).2]
  unfold heavy
  exact div_nonneg (add_nonneg (perspective_divergence_nonneg hp h₁)
    (perspective_divergence_nonneg hp h₂)) (by norm_num)

theorem light_power_lower {p g η v l : ℝ} (hp : 2<p) (hη : |η|<1)
    (hl : l≤(2:ℝ)^(2-p)/2) :
    l*(1-|η|)^(1-p)*|v|^p≤heavy (divergence p g) η v := by
  let eps := 1-|η|
  have hε : 0<eps := sub_pos.mpr hη
  have single (x : ℝ) : (2:ℝ)^(2-p)*|x|^p≤divergence p g x := by
    have h := power_bregman (a := g) (b := g+x) hp
    rw [show g+x-g=x by ring] at h
    unfold divergence
    linarith only [h]
  have piece (x : ℝ) : (2:ℝ)^(2-p)*(eps^(1-p)*|x|^p)≤perspective (divergence p g) eps x := by
    have h := mul_le_mul_of_nonneg_left (single (x/eps)) hε.le
    unfold perspective
    have eqn := perspective_power p eps x hε
    nlinarith only [h,congrArg (fun z : ℝ ↦ (2:ℝ)^(2-p)*z) eqn]
  have scale : l*(1-|η|)^(1-p)*|v|^p≤((2:ℝ)^(2-p)*(eps^(1-p)*|v|^p))/2 := by
    change l*eps^(1-p)*|v|^p≤_
    nlinarith only [mul_le_mul_of_nonneg_right hl
      (mul_nonneg (Real.rpow_nonneg hε.le (1-p)) (Real.rpow_nonneg (abs_nonneg v) p))]
  refine scale.trans ?_
  unfold heavy
  rcases le_or_gt 0 η with h | h
  · have hEq : 1-η=eps := by simp [eps,abs_of_nonneg h]
    have alive : 0≤perspective (divergence p g) (1+η) v :=
      perspective_divergence_nonneg hp (by linarith)
    have bound := piece (-v)
    rw [abs_neg] at bound
    rw [hEq]
    linarith only [alive,bound]
  · have hEq : 1+η=eps := by simp [eps,abs_of_neg h]
    have alive : 0≤perspective (divergence p g) (1-η) (-v) :=
      perspective_divergence_nonneg hp (by linarith)
    have bound := piece v
    rw [hEq]
    linarith only [alive,bound]

theorem paired_zero_upper {p g v δ c A : ℝ} (hp : 2<p)
    (hc : 1≤c) (hpow : (2:ℝ)^(p-3)≤c) (hA : (p*(p-1)/2)*c≤A) :
    paired (divergence p g) δ 0 v≤A*(|g|^(p-2)*v^2+|v|^p) := by
  have e : p-2-1=p-3 := by ring
  have h := power_subadd (e := p-2) (a := |g|) (b := |v|) (by linarith) hc
    (by rwa [e]) (abs_nonneg _) (abs_nonneg _)
  have hpos : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hpos (sq_nonneg v))
  have vPower : v^2*|v|^(p-2)=|v|^p := by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith),
      show (2:ℝ)+(p-2)=p by ring]
  have scalar : (p*(p-1)/2)*v^2*(|g|+|v|)^(p-2)≤A*(|g|^(p-2)*v^2+|v|^p) := by
    have hNonneg := add_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg g) (p-2)) (sq_nonneg v))
      (Real.rpow_nonneg (abs_nonneg v) p)
    have hScale := mul_le_mul_of_nonneg_right hA hNonneg
    nlinarith only [hmul,hScale,congrArg (fun z : ℝ ↦ (p*(p-1)/2)*c*z) vPower]
  have upper := (divergence_upper (b := g) (h := v) hp).trans scalar
  have lower := divergence_upper (b := g) (h := -v) hp
  rw [neg_sq,abs_neg] at lower
  have other := lower.trans scalar
  simp [paired,heavy,perspective]
  linarith only [upper,other]

theorem power_pair_identity {p a d g t : ℝ} (ha : 0<a) (ht : |t|<1) :
    (a*((1+t)/2))^(1-p)*|(g+d)/2|^p+(a*((1-t)/2))^(1-p)*|(g-d)/2|^p=
      a^(1-p)*(|g|^p+heavy (divergence p g) t (d-t*g)) := by
  have hPlus : 0<1+t := by linarith only [(abs_lt.mp ht).1]
  have hMinus : 0<1-t := by linarith only [(abs_lt.mp ht).2]
  have hf (m x : ℝ) (hm : 0<m) :
      (a*(m/2))^(1-p)*|x/2|^p=a^(1-p)*((m/2)*|x/m|^p) := by
    have m2 : 0<m/2 := by positivity
    rw [Real.mul_rpow ha.le m2.le,mul_assoc,← perspective_power p (m/2) (x/2) m2]
    rw [show (x/2)/(m/2)=x/m by field_simp [hm.ne']]
  rw [hf _ _ hPlus,hf _ _ hMinus]
  have e₁ : (g+d)/(1+t)=g+(d-t*g)/(1+t) := by field_simp [hPlus.ne'] <;> ring
  have e₂ : (g-d)/(1-t)=g+(-(d-t*g))/(1-t) := by field_simp [hMinus.ne'] <;> ring
  rw [e₁,e₂]
  unfold heavy perspective divergence
  field_simp [hPlus.ne',hMinus.ne']
  ring


end HlawkaDualTwoLightMoment

end

section

open MeasureTheory Set
open scoped Interval

namespace HlawkaDualHalfHinge

set_option autoImplicit false

noncomputable def hinge (x : ℝ) : ℝ := max 0 x

theorem hinge_hlawka (x y z : ℝ) :
    hinge (x+y)+hinge (x+z)+hinge (y+z)≤hinge x+hinge y+hinge z+hinge (x+y+z) := by
  simp only [hinge,max_def]
  split_ifs <;> linarith

noncomputable def kernel (p m x t : ℝ) : ℝ :=
  (hinge (x-m*t)+hinge (-x-m*t))*(p*(p-1)*t^(p-2))

theorem kernel_hlawka {p m n k x y z t : ℝ} (hp : 2<p) (ht : 0≤t) :
    kernel p (m+n) (x+y) t+kernel p (m+k) (x+z) t+kernel p (n+k) (y+z) t≤
      kernel p m x t+kernel p n y t+kernel p k z t+kernel p (m+n+k) (x+y+z) t := by
  have pos := hinge_hlawka (x-m*t) (y-n*t) (z-k*t)
  have neg := hinge_hlawka (-x-m*t) (-y-n*t) (-z-k*t)
  have weight : 0≤p*(p-1)*t^(p-2) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg ht _)
  have h := mul_le_mul_of_nonneg_right (add_le_add pos neg) weight
  rw [show x-m*t+(y-n*t)+(z-k*t)=x+y+z-(m+n+k)*t by ring,
    show -x-m*t+(-y-n*t)+(-z-k*t)=-(x+y+z)-(m+n+k)*t by ring,
    show x-m*t+(y-n*t)=x+y-(m+n)*t by ring,
    show x-m*t+(z-k*t)=x+z-(m+k)*t by ring,
    show y-n*t+(z-k*t)=y+z-(n+k)*t by ring,
    show -x-m*t+(-y-n*t)=-(x+y)-(m+n)*t by ring,
    show -x-m*t+(-z-k*t)=-(x+z)-(m+k)*t by ring,
    show -y-n*t+(-z-k*t)=-(y+z)-(n+k)*t by ring] at h
  unfold kernel
  ring_nf at h ⊢
  linarith only [h]

private theorem continuous_kernel {p : ℝ} (hp : 2<p) (m x : ℝ) : Continuous (kernel p m x) := by
  unfold kernel hinge
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  fun_prop

theorem integral_hinge {p v M : ℝ} (hp : 2≤p) (hv : 0≤v) (hM : v≤M) :
    (∫ t in (0:ℝ)..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=v^p := by
  let F (t : ℝ) := p*v*t^(p-1)-(p-1)*t^p
  let D (t : ℝ) := (v-t)*(p*(p-1)*t^(p-2))
  have hDeriv (t : ℝ) (ht : 0≤t) : HasDerivAt F (D t) t := by
    have d1 := Real.hasDerivAt_rpow_const (x := t) (p := p-1) (Or.inr (by linarith))
    have d2 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inr (by linarith))
    have d := (d1.const_mul (p*v)).sub (d2.const_mul (p-1))
    rw [show p-1-1=p-2 by ring] at d
    have factor : t^(p-1)=t*t^(p-2) := calc
      _ = t^((1:ℝ)+(p-2)) := by congr 1; ring
      _ = t^(1:ℝ)*t^(p-2) := Real.rpow_add_of_nonneg ht zero_le_one (by linarith)
      _ = _ := by rw [Real.rpow_one]
    rw [factor] at d
    convert d using 1 <;> first | rfl | (dsimp only [D]; ring)
  have hCont : Continuous (fun t : ℝ ↦ hinge (v-t)*(p*(p-1)*t^(p-2))) := by
    unfold hinge
    have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
      continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
    fun_prop
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := D) (a := (0:ℝ)) (b := v)
    (fun t ht ↦ hDeriv t (by rw [uIcc_of_le hv] at ht; exact ht.1)) (by
      unfold D
      have pow : Continuous (fun t : ℝ ↦ t^(p-2)) :=
        continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
      exact (show Continuous (fun t : ℝ ↦ (v-t)*(p*(p-1)*t^(p-2))) by fun_prop).intervalIntegrable ..)
  have low : (∫ t in (0:ℝ)..v, hinge (v-t)*(p*(p-1)*t^(p-2)))=∫ t in (0:ℝ)..v,D t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hv] at ht
    simp [D,hinge,max_eq_right (sub_nonneg.mpr ht.2)]
  have high : (∫ t in v..M, hinge (v-t)*(p*(p-1)*t^(p-2)))=0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hM] at ht
    simp [hinge,max_eq_left (sub_nonpos.mpr ht.1)]
  have F0 : F 0=0 := by
    simp [F,Real.zero_rpow (by linarith : p-1≠0),Real.zero_rpow (by linarith : p≠0)]
  have Fv : F v=v^p := by
    rcases hv.eq_or_lt with h | h
    · simpa only [← h,Real.zero_rpow (by linarith : p≠0)] using F0
    · have factor : v*v^(p-1)=v^p := calc
        _ = v^(1:ℝ)*v^(p-1) := by rw [Real.rpow_one]
        _ = v^((1:ℝ)+(p-1)) := (Real.rpow_add h _ _).symm
        _ = _ := by congr 1; ring
      unfold F
      rw [mul_assoc,factor]
      ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable 0 v)
    (hCont.intervalIntegrable v M),low,high,hInt,F0,Fv]
  ring

end HlawkaDualHalfHinge

end

section

open Set MeasureTheory HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualTwoLightIntegral
open scoped Interval

namespace HlawkaDualPairQuadraticScaled

set_option autoImplicit false

private noncomputable def weight (p s : ℝ) : ℝ := (1-s)*(p*(p-1)*s^(p-2))

private theorem weight_continuous {p : ℝ} (hp : 2≤p) : Continuous (weight p) := by
  unfold weight
  have h : Continuous (fun s : ℝ ↦ s^(p-2)) :=
    continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith only [hp]))
  fun_prop

private theorem weight_integral {p : ℝ} (hp : 2≤p) : (∫ s in (0:ℝ)..1,weight p s)=1 := by
  have h := HlawkaDualHalfHinge.integral_hinge hp (v:=1) (M:=1) (by norm_num) le_rfl
  rw [Real.one_rpow] at h
  calc
    _ = ∫ s in (0:ℝ)..1,HlawkaDualHalfHinge.hinge (1-s)*(p*(p-1)*s^(p-2)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (by norm_num : (0:ℝ)≤1)] at hs
      simp only [weight,HlawkaDualHalfHinge.hinge,max_eq_right (sub_nonneg.mpr hs.2)]
    _ = 1 := h

private theorem basic_integral : (∫ s in (0:ℝ)..1,1-s)=1/2 := by
  have h := weight_integral (p:=2) (by norm_num)
  unfold weight at h
  rw [sub_self,show (2:ℝ)*(2-1)=2 by norm_num] at h
  simp only [Real.rpow_zero,mul_one] at h
  rw [intervalIntegral.integral_mul_const] at h
  linarith only [h]

theorem remainder_upper_scaled {p b h c : ℝ} (hp : 2<p) (hc : 1≤c)
    (hcPow : (2:ℝ)^(p-3)≤c) :
    divergence p b h≤(p*(p-1)/2)*c*|b|^(p-2)*h^2+c*|h|^p := by
  let C := c*(p*(p-1)*h^2*|b|^(p-2))
  let U := c*|h|^p
  have e₀ : 0≤p-2 := by linarith only [hp]
  have hC : 0≤p*(p-1)*h^2 := mul_nonneg
    (mul_nonneg (by linarith only [hp]) (by linarith only [hp])) (sq_nonneg h)
  have low : Continuous (remainderIntegrand p b h) := by
    unfold remainderIntegrand
    have pow : Continuous (fun t : ℝ ↦ |b+h*t|^(p-2)) :=
      (show Continuous (fun t : ℝ ↦ |b+h*t|) by fun_prop).rpow_const (fun _ ↦ Or.inr e₀)
    fun_prop
  have lower := low.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have c₁ := ((show Continuous (fun s : ℝ ↦ 1-s) by fun_prop).const_mul C).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have c₂ := ((weight_continuous hp.le).const_mul U).intervalIntegrable (μ:=volume) (0:ℝ) 1
  have factor : h^2*|h|^(p-2)=|h|^p := by
    rw [← sq_abs,← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg h) (by norm_num) e₀,
      show (2:ℝ)+(p-2)=p by ring]
  have bound := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) lower (c₁.add c₂) (fun s hs ↦ by
    have a := abs_add_le b (h*s)
    rw [abs_mul,abs_of_nonneg hs.1] at a
    have bnd := Real.rpow_le_rpow (abs_nonneg _) a e₀
    have split := HlawkaDualTwoLightMoment.power_subadd (e:=p-2) e₀ hc
      (by rwa [show p-2-1=p-3 by ring]) (abs_nonneg b) (mul_nonneg (abs_nonneg h) hs.1)
    rw [Real.mul_rpow (abs_nonneg h) hs.1] at split
    have scaled := mul_le_mul_of_nonneg_left (bnd.trans split) (mul_nonneg (sub_nonneg.mpr hs.2) hC)
    change remainderIntegrand p b h s≤C*(1-s)+U*weight p s
    unfold remainderIntegrand weight
    dsimp only [C,U]
    nlinarith only [scaled,congrArg (fun q : ℝ ↦ (1-s)*c*p*(p-1)*s^(p-2)*q) factor])
  rw [← divergence_integral hp, intervalIntegral.integral_add c₁ c₂,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,basic_integral,
    weight_integral hp.le] at bound
  dsimp only [C,U] at bound
  nlinarith only [bound]

theorem paired_upper_scaled {p b δ v c : ℝ} (hp : 2<p) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) :
    HlawkaDualTwoLight.paired (divergence p b) δ 0 v≤(p*(p-1)/2)*c*|b|^(p-2)*v^2+c*|v|^p := by
  have upper := remainder_upper_scaled (b:=b) (h:=v) hp hc hcPow
  have lower := remainder_upper_scaled (b:=b) (h:=-v) hp hc hcPow
  rw [abs_neg,neg_sq] at lower
  simp [HlawkaDualTwoLight.paired,HlawkaDualTwoLight.heavy,HlawkaDualTwoLight.perspective]
  linarith only [upper,lower]


end HlawkaDualPairQuadraticScaled

end

section
namespace HlawkaDualRayFeatures
theorem positive_power_tangent {p a c : ℝ} (hp : 1<p) (ha : 0≤a) (hc : 0≤c) :
    c^p + (p*c^(p-1))*(a-c) ≤ a^p := by
  by_cases hzero : c=0
  · have hp₀ : 0<p := zero_lt_one.trans hp
    have hp₁ : 0<p-1 := sub_pos.mpr hp
    rw [hzero,Real.zero_rpow hp₀.ne',Real.zero_rpow hp₁.ne']
    simpa only [mul_zero,zero_mul,add_zero] using Real.rpow_nonneg ha p
  have hc' : 0<c := lt_of_le_of_ne hc (Ne.symm hzero)
  have conv := convexOn_rpow hp.le
  have deriv : HasDerivAt (fun t : ℝ ↦ t^p) (p*c^(p-1)) c :=
    Real.hasDerivAt_rpow_const (Or.inl hc'.ne')
  rcases lt_trichotomy c a with h | h | h
  · have secant := conv.le_slope_of_hasDerivAt hc ha h deriv
    rw [slope_def_field] at secant
    have line := (le_div_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [line]
  · subst a
    simp
  · have secant := conv.slope_le_of_hasDerivAt ha hc h deriv
    rw [slope_def_field] at secant
    have line := (div_le_iff₀ (sub_pos.mpr h)).mp secant
    linarith only [line]


end HlawkaDualRayFeatures

end

section
open HlawkaDualTwoLightPower HlawkaTwoPlusTwo
namespace HlawkaDualTwoLightActivation055
private theorem square_power (x t : ℝ) : (x^2)^t = |x|^(2*t) := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x)]

theorem signedPower_factor {r x : ℝ} (hr : 1 < r) :
    signedPower r x = x * |x|^(r-1) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · rw [signedPower_of_nonpos (by linarith) hx.le, abs_of_neg hx,
      show (-x)^r = (-x)^(1:ℝ)*(-x)^(r-1) by
        rw [← Real.rpow_add (neg_pos.mpr hx), show 1+(r-1)=r by ring], Real.rpow_one]
    ring
  · simp [hx, signedPower, Real.zero_rpow (by linarith : r ≠ 0)]
  · rw [signedPower, if_pos hx.le, abs_of_pos hx,
      show x^r=x^(1:ℝ)*x^(r-1) by rw [← Real.rpow_add hx, show 1+(r-1)=r by ring],
      Real.rpow_one]

/-- The tangent to the square-power function gives the sharp quadratic term. -/
theorem divergence_sharp_quadratic {p b h : ℝ} (hp : 2 < p) :
    (p/2)*|b|^(p-2)*h^2 ≤ divergence p b h := by
  have tangent := HlawkaDualRayFeatures.positive_power_tangent
    (p := p/2) (a := (b+h)^2) (c := b^2) (by linarith) (sq_nonneg _) (sq_nonneg _)
  simp only [square_power] at tangent
  rw [show 2*(p/2)=p by ring, show 2*(p/2-1)=p-2 by ring] at tangent
  rw [divergence, signedPower_factor (show 1<p-1 by linarith), show p-1-1=p-2 by ring]
  ring_nf at tangent ⊢
  linarith only [tangent]


end HlawkaDualTwoLightActivation055

end

section

open Set HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualInterpolation HlawkaTwoPlusTwo

namespace HlawkaDualTwoLightJointPower

set_option autoImplicit false

noncomputable def joint (p r b : ℝ) : ℝ :=
  (|b+1|^p+|b-r|^p/r-(1+1/r)*|b|^p)/2

theorem joint_divergence {p r b : ℝ} (hr : 0<r) :
    joint p r b=(divergence p b 1+divergence p b (-r)/r)/2 := by
  unfold joint divergence
  rw [show b + -r=b-r by ring]
  field_simp [hr.ne'] <;> ring

theorem joint_mono {p r s b : ℝ} (hp : 2<p) (hr : 0<r) (hrs : r≤s) :
    joint p r b≤joint p s b := by
  have hs : 0<s := hr.trans_le hrs
  let t := r/s
  have ht : 0≤t := div_nonneg hr.le hs.le
  have ht₁ : t≤1 := (div_le_one hs).2 hrs
  have cv := (divergence_convex (g:=b) hp).2 (mem_univ (0:ℝ)) (mem_univ (-s))
    (sub_nonneg.mpr ht₁) ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul,mul_zero,zero_add,show divergence p b 0=0 by simp [divergence]] at cv
  have hArg : t*(-s)=-r := by dsimp [t]; field_simp [hs.ne']
  rw [hArg] at cv
  have secant : divergence p b (-r)/r≤divergence p b (-s)/s := by
    apply (div_le_div_iff₀ hr hs).2
    have z := mul_le_mul_of_nonneg_right cv hs.le
    have eq : t*divergence p b (-s)*s=divergence p b (-s)*r := by
      dsimp [t]
      field_simp [hs.ne'] <;> ring
    rwa [eq] at z
  rw [joint_divergence hr,joint_divergence hs]
  linarith only [secant]

private theorem line_deriv {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ |b+h*x|^p) (p*h*signedPower (p-1) (b+h*t)) t := by
  have hFun : powPerspective p 1 0 b h = (fun x : ℝ ↦ |b+h*x|^p) := by
    funext x
    simp [powPerspective]
  have d := powPerspective_hasDerivAt p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa [powPerspectiveDeriv] using d

private theorem line_deriv2 {p b h t : ℝ} (hp : 2<p) :
    HasDerivAt (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) (p*(p-1)*h^2*|b+h*t|^(p-2)) t := by
  have hFun : powPerspectiveDeriv p 1 0 b h = (fun x : ℝ ↦ p*h*signedPower (p-1) (b+h*x)) := by
    funext x
    simp [powPerspectiveDeriv]
  have d := powPerspective_hasDerivAt2 p 1 0 b h t hp (by norm_num)
  rw [hFun] at d
  simpa using d

theorem aligned_quadratic {p b h : ℝ} (hp : 2<p) (same : 0≤b*h) :
    (p*(p-1)/2)*|b|^(p-2)*h^2≤divergence p b h := by
  let C := p*(p-1)*h^2*|b|^(p-2)
  have bound (x : ℝ) (hx : x∈interior (Icc (0:ℝ) 1)) :
      -(p*(p-1)*h^2*|b+h*x|^(p-2))≤-C := by
    have x₀ := (interior_subset hx).1
    have grow : |b|≤|b+h*x| := by
      apply sq_le_sq.mp
      nlinarith only [mul_nonneg same x₀,sq_nonneg (h*x)]
    have monotone := Real.rpow_le_rpow (abs_nonneg _) grow (show 0≤p-2 by linarith only [hp])
    have c : 0≤p*(p-1)*h^2 := mul_nonneg (mul_nonneg (by linarith only [hp])
      (by linarith only [hp])) (sq_nonneg h)
    exact neg_le_neg (mul_le_mul_of_nonneg_left monotone c)
  have taylor := upper_taylor_of_second_derivative (s:=1) (M:=-C) zero_le_one
    (fun _ _ ↦ ((line_deriv (p:=p) (b:=b) (h:=h) hp).neg).continuousAt.continuousWithinAt)
    (line_deriv (p:=p) (b:=b) (h:=h) hp).neg
    (fun x _ ↦ (line_deriv (t:=x) hp).neg.hasDerivWithinAt)
    (fun x _ ↦ (line_deriv2 (t:=x) hp).neg.hasDerivWithinAt) bound
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at taylor
  unfold divergence
  dsimp [C] at taylor
  simp only [mul_one,mul_zero,add_zero,one_pow,one_mul] at taylor
  linarith only [taylor,show p*h*signedPower (p-1) b=p*signedPower (p-1) b*h by ring,
    show p*(p-1)*h^2*|b|^(p-2)/2=(p*(p-1)/2)*|b|^(p-2)*h^2 by ring]

theorem of_compact {p r L : ℝ} (hp : 2<p) (hr : 0<r)
    (hneg : L≤p/4) (hpos : L≤(p*(p-1)/4)*r^(p-2))
    (hCore : ∀ b∈Icc (-1:ℝ) r, L≤joint p r b) (b : ℝ) : L≤joint p r b := by
  by_cases lower : -1≤b
  · by_cases upper : b≤r
    · exact hCore b ⟨lower,upper⟩
    · have b₀ : 0≤b := hr.le.trans (le_of_not_ge upper)
      have power := Real.rpow_le_rpow hr.le (show r≤|b| by rw [abs_of_nonneg b₀]; exact le_of_not_ge upper)
        (show 0≤p-2 by linarith only [hp])
      have lower := aligned_quadratic (p:=p) (b:=b) (h:=1) hp (by simpa using b₀)
      have second := div_nonneg (divergence_nonneg (p:=p) (b:=b) (h:=-r) hp) hr.le
      have c : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg (by linarith only [hp])
        (by linarith only [hp])) (by norm_num)
      have raised := mul_le_mul_of_nonneg_left power c
      rw [joint_divergence hr]
      norm_num at lower
      linarith only [lower,second,raised,hpos]
  · have abs_b : 1≤|b| := by rw [abs_of_nonpos (by linarith only [lt_of_not_ge lower])]; linarith only [lt_of_not_ge lower]
    have power := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) abs_b (show 0≤p-2 by linarith only [hp])
    rw [Real.one_rpow] at power
    have lower := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=1) hp
    have second := div_nonneg (divergence_nonneg (p:=p) (b:=b) (h:=-r) hp) hr.le
    have raised := mul_le_mul_of_nonneg_left power (show 0≤p/2 by linarith only [hp])
    rw [joint_divergence hr]
    norm_num at lower raised
    linarith only [lower,second,raised,hneg]

private theorem scale {p r b v : ℝ} (hr : 0<r) (hv : v≠0) :
    (divergence p b v+divergence p b (-(r*v))/r)/2=|v|^p*joint p r (b/v) := by
  have bind₀ : b=v*(b/v) := by field_simp [hv]
  have bind₁ : b+v=v*(b/v+1) := by rw [mul_add,mul_one,←bind₀]
  have bind₂ : b+ -(r*v)=v*(b/v-r) := by rw [mul_sub,←bind₀]; ring
  have ap (x : ℝ) : |v*x|^p=|v|^p*|x|^p := by
    rw [abs_mul,Real.mul_rpow (abs_nonneg v) (abs_nonneg x)]
  unfold joint divergence
  rw [bind₁,bind₂,ap,ap,show |b|^p=|v|^p*|b/v|^p by rw [←ap,←bind₀]]
  field_simp [hr.ne'] <;> ring

private theorem heavy_pair {η V : ℝ} (F : ℝ→ℝ) (hη : |η|<1) :
    let ε := 1-|η|
    let r := ε/(1+|η|)
    ∃ v : ℝ, |v|=|V|/ε ∧ heavy F η V=ε*((F v+F (-(r*v))/r)/2) := by
  let ε := 1-|η|
  let M := 1+|η|
  let r := ε/M
  have e₀ : 0<ε := sub_pos.mpr hη
  have m₀ : 0<M := by dsimp [M]; positivity
  have r₀ : 0<r := div_pos e₀ m₀
  have ratio : ε/r=M := by dsimp [r]; field_simp [e₀.ne',m₀.ne']
  rcases le_or_gt 0 η with nonneg|neg
  · have part : ε=1-η := by simp [ε,abs_of_nonneg nonneg]
    have large : M=1+η := by simp [M,abs_of_nonneg nonneg]
    refine ⟨-V/ε,by rw [abs_div,abs_neg,abs_of_pos e₀],?_⟩
    have value : -(r*(-V/ε))=V/M := by dsimp [r]; field_simp [e₀.ne',m₀.ne'] <;> ring
    rw [value]
    calc
      _ = (M*F (V/M)+ε*F (-V/ε))/2 := by rw [heavy,perspective,perspective,part,large]
      _ = _ := by rw [←ratio]; ring
  · have part : ε=1+η := by rw [show ε=1-|η| from rfl,abs_of_neg neg]; ring
    have large : M=1-η := by rw [show M=1+|η| from rfl,abs_of_neg neg]; ring
    refine ⟨V/ε,by rw [abs_div,abs_of_pos e₀],?_⟩
    have value : -(r*(V/ε))= -V/M := by dsimp [r]; field_simp [e₀.ne',m₀.ne'] <;> ring
    rw [value]
    calc
      _ = (ε*F (V/ε)+M*F (-V/M))/2 := by rw [heavy,perspective,perspective,part,large]
      _ = _ := by rw [←ratio]; ring

theorem heavy_power {p r L b η V : ℝ} (hp : 2<p) (hr : 0<r) (hη : |η|<1)
    (hRatio : r≤(1-|η|)/(1+|η|)) (bound : ∀ x : ℝ, L≤joint p r x) :
    L*(1-|η|)^(1-p)*|V|^p≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let rr := ε/(1+|η|)
  have e₀ : 0<ε := sub_pos.mpr hη
  have rr₀ : 0<rr := hr.trans_le hRatio
  obtain ⟨v,vAbs,hHeavy⟩ := heavy_pair (V:=V) (divergence p b) hη
  change |v|=|V|/ε at vAbs
  change _=ε*((divergence p b v+divergence p b (-(rr*v))/rr)/2) at hHeavy
  change L*ε^(1-p)*|V|^p≤_
  by_cases v₀ : v=0
  · have V₀ : V=0 := by
      rw [v₀,abs_zero] at vAbs
      rcases (div_eq_zero_iff.mp vAbs.symm) with z | z
      · exact abs_eq_zero.mp z
      · exact (e₀.ne' z).elim
    rw [hHeavy,v₀,V₀]
    simp [divergence,Real.zero_rpow (show p≠0 by linarith only [hp])]
  have exactPower : ε*|v|^p=ε^(1-p)*|V|^p := by
    rw [vAbs,Real.div_rpow (abs_nonneg _) e₀.le,Real.rpow_sub e₀,Real.rpow_one]
    ring
  rw [hHeavy,scale rr₀ v₀,mul_assoc L,←exactPower]
  have core := (bound (b/v)).trans (joint_mono (b:=b/v) hp hr hRatio)
  have z := mul_le_mul_of_nonneg_left core (mul_nonneg e₀.le (Real.rpow_nonneg (abs_nonneg v) p))
  linarith only [z,show L*(ε*|v|^p)=(ε*|v|^p)*L by ring,
    show ε*(|v|^p*joint p rr (b/v))=(ε*|v|^p)*joint p rr (b/v) by ring]

private theorem pair_quadratic {p r b v : ℝ} (hp : 2<p) (hr : 0<r) (hr₁ : r≤1) :
    (p/4)*(1+(p-1)*r)*|b|^(p-2)*v^2≤(divergence p b v+divergence p b (-(r*v))/r)/2 := by
  let D := (p/2)*|b|^(p-2)*v^2
  have D₀ : 0≤D := mul_nonneg (mul_nonneg (by linarith only [hp])
    (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have first := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=v) hp
  have second := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=b) (h:=-(r*v)) hp
  change D≤_ at first
  have s : r*D≤divergence p b (-(r*v))/r := by
    apply (le_div_iff₀ hr).2
    dsimp [D]
    nlinarith only [second]
  have repr : (p/4)*(1+(p-1)*r)*|b|^(p-2)*v^2=(1+(p-1)*r)*D/2 := by dsimp [D]; ring
  rw [repr]
  by_cases sign : 0≤b*v
  · have align := aligned_quadratic (p:=p) (b:=b) (h:=v) hp sign
    have big : (p-1)*D≤divergence p b v := by dsimp [D]; nlinarith only [align]
    have order : 1+(p-1)*r≤p-1+r := by nlinarith only [mul_nonneg (show 0≤p-2 by linarith only [hp]) (sub_nonneg.mpr hr₁)]
    have paid := mul_le_mul_of_nonneg_right order D₀
    nlinarith only [paid,big,s]
  · have sign' : 0≤b * -(r*v) := by nlinarith only [mul_nonpos_of_nonneg_of_nonpos hr.le (le_of_not_ge sign)]
    have aligned := aligned_quadratic hp sign'
    have big : (p-1)*r*D≤divergence p b (-(r*v))/r := by
      apply (le_div_iff₀ hr).2
      dsimp [D]
      nlinarith only [aligned]
    nlinarith only [big,first]

theorem heavy_quadratic {p r J b η V : ℝ} (hp : 2<p) (hη : |η|<1)
    (hRatio : r≤(1-|η|)/(1+|η|)) (hJ : J≤1+(p-1)*r) :
    let ε := 1-|η|
    (p/4)*J*ε*|b|^(p-2)*(V/ε)^2≤heavy (divergence p b) η V := by
  let ε := 1-|η|
  let rr := ε/(1+|η|)
  have e₀ : 0<ε := sub_pos.mpr hη
  have m₀ : 0<1+|η| := by positivity
  have r₀ : 0<rr := div_pos e₀ m₀
  have r₁ : rr≤1 := (div_le_one m₀).2 (by dsimp [ε]; linarith only [abs_nonneg η])
  obtain ⟨v,vAbs,hHeavy⟩ := heavy_pair (V:=V) (divergence p b) hη
  change _=ε*((divergence p b v+divergence p b (-(rr*v))/rr)/2) at hHeavy
  have paired := pair_quadratic (p:=p) (r:=rr) (b:=b) (v:=v) hp r₀ r₁
  have cubic : J≤1+(p-1)*rr := hJ.trans (by
    have c := mul_le_mul_of_nonneg_left hRatio (show 0≤p-1 by linarith only [hp])
    linarith only [c])
  have factor : 0≤(p/4)*|b|^(p-2)*v^2 := mul_nonneg (mul_nonneg
    (by linarith only [hp]) (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cubic factor) e₀.le
  have w := mul_le_mul_of_nonneg_left paired e₀.le
  have v2 : v^2=(V/ε)^2 := by
    change |v|=|V|/ε at vAbs
    have absV : |V/ε|=|V|/ε := by rw [abs_div,abs_of_pos e₀]
    rw [←sq_abs v,vAbs,←absV,sq_abs]
  change (p/4)*J*ε*|b|^(p-2)*(V/ε)^2≤_
  rw [v2] at d w
  calc
    _ = ε*(J*((p/4)*|b|^(p-2)*(V/ε)^2)) := by ring
    _ ≤ ε*((1+(p-1)*rr)*((p/4)*|b|^(p-2)*(V/ε)^2)) := d
    _ = ε*((p/4)*(1+(p-1)*rr)*|b|^(p-2)*(V/ε)^2) := by ring
    _ ≤ _ := w
    _ = _ := hHeavy.symm


end HlawkaDualTwoLightJointPower

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment

namespace HlawkaDualTwoLightPositiveCap

set_option autoImplicit false

private theorem scale_maximum {p A B X v : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    A*(|X|^(p-2)*v^2)-B*|v|^p≤((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))*|X|^p := by
  by_cases hX0 : X=0
  · subst X
    simp only [abs_zero,Real.zero_rpow (by linarith : p-2≠0),Real.zero_rpow (by linarith : p≠0),
      zero_mul,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg hB.le (Real.rpow_nonneg (abs_nonneg _) _)
  let t := |v|/|X|
  have hX := abs_pos.mpr hX0
  have ht : 0≤t := div_nonneg (abs_nonneg _) hX.le
  have ht' : |v|= |X| * t := by dsimp [t]; field_simp [hX.ne']
  have tv : v^2= |X|^2*t^2 := by rw [← sq_abs,ht',mul_pow]
  have tp : |v|^p= |X|^p*t^p := by rw [ht',Real.mul_rpow hX.le ht]
  have Xp : |X|^(p-2)*|X|^2= |X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add hX,show p-2+(2:ℝ)=p by ring]
  have max := maximum_quadratic_minus_power hp hA hB ht
  calc
    _ = |X|^p*(A*t^2-B*t^p) := by
      rw [tv,tp,show |X|^(p-2)*(|X|^2*t^2)=|X|^p*t^2 by rw [← mul_assoc,Xp]]
      ring
    _ ≤ |X|^p*((1-2/p)*A*(2*A/(p*B))^(2/(p-2))) :=
      mul_le_mul_of_nonneg_left max (Real.rpow_nonneg hX.le _)
    _ = _ := by ring

theorem scaled_quadratic_minus_power {p A B X v : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    A*(|X|^(p-2)*v^2)-B*|v|^p≤((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))*|X|^p :=
  scale_maximum hp hA hB


end HlawkaDualTwoLightPositiveCap

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment HlawkaDualTwoLightJointPower

namespace HlawkaDualTwoLightJointPositive

set_option autoImplicit false

theorem positive_cap_comparison_light_mass {p W s δ η γ A B l c r X G Y : ℝ}
    (hp : 2<p) (hW : 0<W) (hs : 0<s) (hδ : |δ|<1) (hη : |η|<1)
    (hγ : 0≤γ) (hA : 0<A) (hB : 0<B) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c)
    (hCurv : (p*(p-1)/2)*c≤A) (hr : 0<r) (hRatio : r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*(s/W)^(1-p))
    (hReserve : (1-|η|)*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((W+γ)/W)^(1-p)) :
    (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*heavy (divergence p (-G)) η (Y+η*G) := by
  let ρ := s/W
  let L := (W+γ)/W
  let ε := 1-|η|
  let V := Y+η*G
  let v := V/ε
  let H := heavy (divergence p X) δ (G-δ*X)
  let R := heavy (divergence p (-G)) η V
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let P := paired (divergence p X) δ 0 v
  have hρ : 0<ρ := div_pos hs hW
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith)
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have hE : 0<ε := sub_pos.mpr hη
  have hH : 0≤H := heavy_nonneg hp hδ
  have hδ' : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  have hT : 0≤T := heavy_nonneg hp hδ'
  have hC : L^(1-p)≤1 := by
    have h := Real.rpow_le_rpow_of_nonpos zero_lt_one hL₁ (by linarith : 1-p≤0)
    simpa only [Real.one_rpow] using h
  have hPR : T≤ |η| * H+ε*P := by
    have h := paired_perturb (F := divergence p X) (divergence_convex hp) hδ hη
      (u := G-δ*X) (v := V)
    rw [show V-η*(G-δ*X)=Y+η*δ*X by dsimp only [V]; ring] at h
    exact h
  have hV : V=ε*v := by dsimp [v]; field_simp [hE.ne']
  have ePow : ε^(1-p)*|V|^p=ε*|v|^p := by
    rw [hV,abs_mul,abs_of_pos hE,Real.mul_rpow hE.le (abs_nonneg _),
      ← mul_assoc,← Real.rpow_add hE,show 1-p+p=1 by ring,Real.rpow_one]
  have light : l*(ε*|v|^p)≤R := by
    have h := heavy_power (b := -G) (V := V) hp hr hη hRatio hBound
    change l*ε^(1-p)*|V|^p≤R at h
    rw [mul_assoc,ePow] at h
    exact h
  have lightScaled := mul_le_mul_of_nonneg_left light (Real.rpow_nonneg hρ.le (1-p))
  have hN := mul_nonneg hE.le (Real.rpow_nonneg (abs_nonneg v) p)
  have rawPair := HlawkaDualPairQuadraticScaled.paired_upper_scaled (δ:=δ) (b:=X) (v:=v) hp hc hcPow
  have quadratic := mul_le_mul_of_nonneg_right hCurv
    (mul_nonneg (Real.rpow_nonneg (abs_nonneg X) (p-2)) (sq_nonneg v))
  have pair : P≤A*(|X|^(p-2)*v^2)+c*|v|^p := by
    dsimp only [P]
    nlinarith only [rawPair,quadratic]
  have pairScaled := mul_le_mul_of_nonneg_left pair hE.le
  have loss := mul_le_mul_of_nonneg_left
    (HlawkaDualTwoLightPositiveCap.scaled_quadratic_minus_power (X:=X) (v:=v) hp hA hB) hE.le
  have reserve := mul_le_mul_of_nonneg_right hReserve (Real.rpow_nonneg (abs_nonneg X) p)
  have hloss : ε*P≤ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    have h := mul_le_mul_of_nonneg_right hLight hN
    change ε*P≤_
    change ε*P≤ε*(A*(|X|^(p-2)*v^2)+c*|v|^p) at pairScaled
    nlinarith only [h,lightScaled,pairScaled,loss,reserve]
  have hScaledEta := mul_le_of_le_one_left hH hη.le
  have hScaledPair := mul_le_of_le_one_left hT hC
  have normalized : L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hloss,hPR,hScaledEta,hScaledPair]
  have hMain := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  have eq₁ : W^(1-p)*L^(1-p)=(W+γ)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=W+γ by dsimp [L]; field_simp [hW.ne']]
  have eq₂ : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  calc
    _ = W^(1-p)*(L^(1-p)*(|X|^p+T)) := by rw [← mul_assoc,eq₁]
    _ ≤ W^(1-p)*(|X|^p+H+ρ^(1-p)*R) := hMain
    _ = _ := by rw [mul_add,← mul_assoc,eq₂]

theorem positive_cap_budget_light_mass {p w₀ w₁ w₂ w₃ γ A B l c r : ℝ}
    (hp : 2<p) (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hγ : 0≤γ) (hA : 0<A) (hB : 0<B)
    (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) (hCurv : (p*(p-1)/2)*c≤A)
    (hr : 0<r) (hRatio : let η := (w₂-w₃)/(w₂+w₃); r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*((w₂+w₃)/(w₀+w₁))^(1-p))
    (hReserve : let η := (w₂-w₃)/(w₂+w₃);
      (1-|η|)*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((w₀+w₁+γ)/(w₀+w₁))^(1-p)) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+γ ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₂ := (W+γ)*((1-η*δ)/2)
  let a₃ := (W+γ)*((1+η*δ)/2)
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hj (x y : ℝ) (hx : 0<x) (hy : 0<y) : |(x-y)/(x+y)|<1 := by
    have hxy := add_pos hx hy
    rw [abs_div,abs_of_pos hxy,div_lt_iff₀ hxy,one_mul,abs_lt]
    exact ⟨by linarith only [hx],by linarith only [hy]⟩
  have hδ : |δ|<1 := hj w₀ w₁ hw₀ hw₁
  have hη : |η|<1 := hj w₂ w₃ hw₂ hw₃
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ
  have hWγ : 0<W+γ := add_pos_of_pos_of_nonneg hW hγ
  have hA₂ : 0<a₂ := mul_pos hWγ (by
    have h := (abs_lt.mp hPair).1
    have p : 0<1-η*δ := by nlinarith only [h]
    exact div_pos p (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hWγ (by
    have h := (abs_lt.mp hPair).2
    have p : 0<1+η*δ := by nlinarith only [h]
    exact div_pos p (by norm_num))
  have hSumA : s+a₂+a₃=1+γ := by
    dsimp only [a₂,a₃,W,s]
    nlinarith only [hMass]
  refine ⟨s,a₂,a₃,hs,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ
  rw [show W*((1+δ)/2)=w₀ by dsimp [δ]; field_simp [hW.ne']; dsimp [W]; ring,
    show W*((1-δ)/2)=w₁ by dsimp [δ]; field_simp [hW.ne']; dsimp [W]; ring,
    show (X+G)/2=f₀ by dsimp [X,G]; ring,
    show (X-G)/2=-f₁ by dsimp [X,G]; ring,abs_neg] at rows₀
  have rows₁ := power_pair_identity (g := -G) (d := Y) (p := p) hs hη
  rw [show s*((1+η)/2)=w₂ by dsimp [η]; field_simp [hs.ne']; dsimp [s]; ring,
    show s*((1-η)/2)=w₃ by dsimp [η]; field_simp [hs.ne']; dsimp [s]; ring,
    show (-G+Y)/2=f₂ by dsimp [G,Y]; linarith only [hSum],
    show (-G-Y)/2=f₃ by dsimp [G,Y]; linarith only [hSum],abs_neg,
    show Y-η*(-G)=Y+η*G by ring] at rows₁
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hWγ hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := positive_cap_comparison_light_mass (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp hW hs hδ hη hγ hA hB hc hcPow hCurv hr hRatio hBound hLight hReserve
  change s^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]

private theorem loss_nonneg {p A B : ℝ} (hp : 2<p) (hA : 0<A) (hB : 0<B) :
    0≤(1-2/p)*A*(2*A/(p*B))^(2/(p-2)) := by
  have pp : 0<p := by linarith only [hp]
  have factor : 0≤1-2/p := sub_nonneg.mpr ((div_le_one pp).2 hp.le)
  exact mul_nonneg (mul_nonneg factor hA.le) (Real.rpow_nonneg (by positivity) _)

theorem positive_cap_comparison {p W s δ η γ A B l c r X G Y : ℝ}
    (hp : 2<p) (hW : 0<W) (hs : 0<s) (hδ : |δ|<1) (hη : |η|<1)
    (hγ : 0≤γ) (hA : 0<A) (hB : 0<B) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c)
    (hCurv : (p*(p-1)/2)*c≤A) (hr : 0<r) (hRatio : r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*(s/W)^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p)) :
    (W+γ)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*heavy (divergence p (-G)) η (Y+η*G) := by
  exact positive_cap_comparison_light_mass hp hW hs hδ hη hγ hA hB hc hcPow hCurv hr hRatio hBound hLight
    ((mul_le_of_le_one_left (loss_nonneg hp hA hB) (by linarith only [abs_nonneg η])).trans hReserve)

theorem positive_cap_budget {p w₀ w₁ w₂ w₃ γ A B l c r : ℝ}
    (hp : 2<p) (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hγ : 0≤γ) (hA : 0<A) (hB : 0<B)
    (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) (hCurv : (p*(p-1)/2)*c≤A)
    (hr : 0<r) (hRatio : let η := (w₂-w₃)/(w₂+w₃); r≤(1-|η|)/(1+|η|))
    (hBound : ∀ b : ℝ, l≤joint p r b) (hLight : c+B≤l*((w₂+w₃)/(w₀+w₁))^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((w₀+w₁+γ)/(w₀+w₁))^(1-p)) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+γ ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  apply positive_cap_budget_light_mass hp hw₀ hw₁ hw₂ hw₃ hMass hγ hA hB hc hcPow hCurv hr hRatio hBound hLight
  dsimp only
  exact (mul_le_of_le_one_left (loss_nonneg hp hA hB) (by linarith only [abs_nonneg ((w₂-w₃)/(w₂+w₃))])).trans hReserve


end HlawkaDualTwoLightJointPositive

end

section

open HlawkaDualInterpolation

namespace HlawkaDualTwoLightReserve

set_option autoImplicit false

theorem one_sub_negative_power_bracket {a x : ℝ} (ha : 0≤a) (hx : 0≤x) :
    a*x*(1-(a+1)*x)≤1-(1+x)^(-a) ∧ 1-(1+x)^(-a)≤a*x := by
  have top : 0<1+x := by linarith
  have h0 := negative_power_tangent (r := -a) (x := 1+x) (c := 1)
    (neg_nonpos.mpr ha) top zero_lt_one
  have h1 := negative_power_tangent (r := -a) (x := 1) (c := 1+x)
    (neg_nonpos.mpr ha) zero_lt_one top
  have h2 := negative_power_tangent (r := -a-1) (x := 1+x) (c := 1)
    (by linarith) top zero_lt_one
  simp only [Real.one_rpow,mul_one,add_sub_cancel_left] at h0 h1 h2
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg ha hx)
  exact ⟨by nlinarith only [h1,h3], by linarith only [h0]⟩


end HlawkaDualTwoLightReserve

end

section

/- Cyclic ratio bounds retain the Apache-2.0 attribution to Ezzeri Esa. -/
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

end

section

namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)

end HlawkaSchatten.Threshold

end

section

open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable def dualGradient (q x : ℝ) : ℝ :=
  (max x 0)^(q-1)-(max (-x) 0)^(q-1)

private theorem dualGradient_of_nonneg {q x : ℝ} (hq : 1 < q) (hx : 0 ≤ x) :
    dualGradient q x = x^(q-1) := by
  simp [dualGradient,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem dualGradient_of_nonpos {q x : ℝ} (hq : 1 < q) (hx : x ≤ 0) :
    dualGradient q x = -(-x)^(q-1) := by
  simp [dualGradient,max_eq_right hx,max_eq_left (neg_nonneg.mpr hx),
    Real.zero_rpow (sub_pos.mpr hq).ne']

private theorem continuous_dualGradient {q : ℝ} (hq : 1 < q) :
    Continuous (dualGradient q) := by
  unfold dualGradient
  exact ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hq).le)).sub
    ((continuous_id.neg.max continuous_const).rpow_const
      (fun _ => Or.inr (sub_pos.mpr hq).le))

private theorem dualGradient_mul {q x : ℝ} (hq : 1 < q) :
    dualGradient q x*x = moment q x := by
  have he : q-1+1 ≠ 0 := by linarith only [hq]
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx, moment,abs_of_nonneg hx,
      ← Real.rpow_add_one' hx he,sub_add_cancel]
  · rw [dualGradient_of_nonpos hq hx.le, moment,abs_of_neg hx]
    calc
      _ = (-x)^(q-1)*(-x) := by ring
      _ = _ := by rw [← Real.rpow_add_one' (neg_nonneg.mpr hx.le) he,sub_add_cancel]

private theorem abs_dualGradient {q x : ℝ} (hq : 1 < q) :
    |dualGradient q x| = |x|^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [dualGradient_of_nonneg hq hx,abs_of_nonneg hx,
      abs_of_nonneg (Real.rpow_nonneg hx _)]
  · rw [dualGradient_of_nonpos hq hx.le,abs_neg,abs_of_neg hx,
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _)]

private theorem balancing_center {q : ℝ} (hq : 1 < q) (w c : Fin 4 → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    ∃ h : ℝ, ∑ i, w i*dualGradient q ((c i-h)/2) = 0 := by
  let l := min (min (c 0) (c 1)) (min (c 2) (c 3))
  let u := max (max (c 0) (c 1)) (max (c 2) (c 3))
  have hl (i : Fin 4) : l ≤ c i := by fin_cases i <;> simp [l]
  have hu (i : Fin 4) : c i ≤ u := by fin_cases i <;> simp [u]
  let g (h : ℝ) := ∑ i, w i*dualGradient q ((c i-h)/2)
  have hc : Continuous g := by
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul ((continuous_dualGradient hq).comp
      ((continuous_const.sub continuous_id).div_const 2))
  have hgL : 0 ≤ g l := Finset.sum_nonneg fun i _ => by
    have hi : 0 ≤ (c i-l)/2 := by linarith only [hl i]
    rw [dualGradient_of_nonneg hq hi]
    exact mul_nonneg (hw i) (Real.rpow_nonneg hi _)
  have hgU : g u ≤ 0 := Finset.sum_nonpos fun i _ => by
    have hi : (c i-u)/2 ≤ 0 := by linarith only [hu i]
    rw [dualGradient_of_nonpos hq hi]
    exact mul_nonpos_of_nonneg_of_nonpos (hw i) (neg_nonpos.mpr
      (Real.rpow_nonneg (neg_nonneg.mpr hi) _))
  have hz := intermediate_value_Icc' ((hl 0).trans (hu 0)) hc.continuousOn
    (show (0:ℝ) ∈ Icc (g u) (g l) from ⟨hgU,hgL⟩)
  obtain ⟨h,_,hh⟩ := hz
  exact ⟨h,hh⟩

/-- The scalar moment inequality on the zero-sum subspace gives a translation budget. -/
theorem scalar_budget_of_primal_moment {p q k : ℝ} (hpq : p.HolderConjugate q)
    (w : Fin 4 → ℝ) (α : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (hα : ∀ j, 0 < α j) (hs : ∑ j, α j ≤ k)
    (hprimal : ∀ f : Fin 4 → ℝ, f 0+f 1+f 2+f 3=0 →
      (∑ j, (α j)^(1-p)*moment p (![f 0+f 1,f 0+f 2,f 0+f 3] j)) ≤
        ∑ i, (w i)^(1-p)*moment p (f i)) :
    ScalarBudget q w k := by
  refine ⟨α,fun j => (hα j).le,hs,?_⟩
  intro x
  let c := signCenters (x 0) (x 1) (x 2)
  have hq := hpq.symm.lt
  obtain ⟨h,hzero⟩ := balancing_center hq w c (fun i => (hw i).le)
  refine ⟨h,?_⟩
  let d (i : Fin 4) := (c i-h)/2
  let f (i : Fin 4) := w i*dualGradient q (d i)
  let y : Fin 3 → ℝ := ![f 0+f 1,f 0+f 2,f 0+f 3]
  let U := ∑ i, w i*moment q (d i)
  let W := ∑ j, α j*moment q (x j)
  have hU : 0 ≤ U := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hw i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hα i).le (Real.rpow_nonneg (abs_nonneg _) _)
  have hf : f 0+f 1+f 2+f 3=0 := by simpa only [Fin.sum_univ_four] using hzero
  have hf_power (i : Fin 4) : (w i)^(1-p)*moment p (f i) = w i*moment q (d i) := by
    unfold f moment
    rw [abs_mul,abs_of_pos (hw i),abs_dualGradient hq,Real.mul_rpow (hw i).le
      (Real.rpow_nonneg (abs_nonneg _) _),← Real.rpow_mul (abs_nonneg _),
      hpq.symm.sub_one_mul_conj,← mul_assoc,← Real.rpow_add (hw i)]
    ring_nf
    rw [Real.rpow_one,mul_comm]
  have hUY : (∑ j, (α j)^(1-p)*moment p (y j)) ≤ U := by
    have hp := hprimal f hf
    simpa only [y,U,hf_power] using hp
  have hPair : U = ∑ j, x j*y j := by
    have hterm (i : Fin 4) : w i*moment q (d i) = d i*f i := by
      rw [← dualGradient_mul hq]
      dsimp only [f]
      ring
    simp_rw [U,hterm]
    rw [Fin.sum_univ_four,Fin.sum_univ_three]
    change
      ((x 0+x 1+x 2-h)/2)*f 0+((x 0-x 1-x 2-h)/2)*f 1+
        ((-x 0+x 1-x 2-h)/2)*f 2+((-x 0-x 1+x 2-h)/2)*f 3 =
        x 0*(f 0+f 1)+x 1*(f 0+f 2)+x 2*(f 0+f 3)
    linear_combination (-(x 0+x 1+x 2+h)/2)*hf
  let a (j : Fin 3) := (α j)^(1/q)*x j
  let b (j : Fin 3) := (α j)^(-(1/q))*y j
  have hpq' : (-(1/q))*p = 1-p := by
    rw [neg_mul, one_div,inv_mul_eq_div,hpq.div_conj_eq_sub_one]
    ring
  have hprod (j : Fin 3) : a j*b j=x j*y j := by
    dsimp only [a,b]
    calc
      _ = ((α j)^(1/q)*(α j)^(-(1/q)))*(x j*y j) := by ring
      _ = _ := by rw [← Real.rpow_add (hα j),add_neg_cancel,Real.rpow_zero,one_mul]
  have ha (j : Fin 3) : |a j|^q=α j*moment q (x j) := by
    dsimp only [a,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,one_div_mul_cancel (ne_of_gt (zero_lt_one.trans hq)),
      Real.rpow_one]
  have hb (j : Fin 3) : |b j|^p=(α j)^(1-p)*moment p (y j) := by
    dsimp only [b,moment]
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (hα j).le _),
      Real.mul_rpow (Real.rpow_nonneg (hα j).le _) (abs_nonneg _),
      ← Real.rpow_mul (hα j).le,hpq']
  have hUV : U ≤ W^(1/q)*U^(1/p) := by
    have hh := Real.inner_le_Lp_mul_Lq Finset.univ a b hpq.symm
    simp_rw [hprod,ha,hb,← hPair] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun i _ =>
        mul_nonneg (Real.rpow_nonneg (hα i).le _) (Real.rpow_nonneg (abs_nonneg _) _))
        hUY (one_div_nonneg.mpr (zero_lt_one.trans hpq.lt).le)) (Real.rpow_nonneg hW _))
  change U ≤ W
  rcases hU.eq_or_lt with h | h
  · rwa [← h]
  · have hpow : U^(1/q)*U^(1/p) = U := by
      rw [← Real.rpow_add h,one_div,one_div,add_comm,
        hpq.inv_add_inv_eq_one,Real.rpow_one]
    have hcomp := hpow.le.trans hUV
    have hl := le_of_mul_le_mul_right hcomp (Real.rpow_pos_of_pos h (1/p))
    exact (Real.rpow_le_rpow_iff hU hW (by positivity : 0 < 1/q)).mp hl


end HlawkaSchatten.Threshold

end

section
namespace HlawkaDualTwoLightBands
def FourMomentBudget (p C w₀ w₁ w₂ w₃ : ℝ) : Prop :=
  ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃≤C ∧
    ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
      a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
        w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p


end HlawkaDualTwoLightBands

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaDualTwoLightBands

namespace HlawkaDualTwoLightScalar

set_option autoImplicit false

theorem scalar_budget_of_four {p C : ℝ} (hp : 1<p) (w : Fin 4 → ℝ) (hw : ∀ i,0<w i)
    (h : FourMomentBudget p C (w 0) (w 1) (w 2) (w 3)) : ScalarBudget (p/(p-1)) w C := by
  obtain ⟨a,b,c,ha,hb,hc,hMass,hMoment⟩ := h
  let α : Fin 3 → ℝ := ![a,b,c]
  have hα (j : Fin 3) : 0<α j := by
    fin_cases j
    · exact ha
    · exact hb
    · exact hc
  have hpq : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  refine scalar_budget_of_primal_moment hpq w α hw hα ?_ ?_
  · rw [Fin.sum_univ_three]
    exact hMass
  · intro f hf
    rw [Fin.sum_univ_three,Fin.sum_univ_four]
    exact hMoment (f 0) (f 1) (f 2) (f 3) hf


end HlawkaDualTwoLightScalar

end

section
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaDualActivationMinorCap
theorem cyclic_trial_at_one {p : ℝ} (hp : 1<p) :
    (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤cyclicConstant p := by
  have hp₀ : 0<p := zero_lt_one.trans hp
  have hC : 1<(3:ℝ)^(1/p) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1)
      (by norm_num : (1:ℝ)<3) (one_div_pos.mpr hp₀)
  have hB : cyclicB p 1=2 := by
    unfold cyclicB
    simp only [sub_self,abs_zero,Real.zero_rpow hp₀.ne',mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_one_div_cancel hp₀.ne',Real.rpow_one]
  have hA : cyclicA p 1=(3:ℝ)^(1/p) := by norm_num [cyclicA,Real.one_rpow]
  have base : cyclicRatio p 1=(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
    unfold cyclicRatio
    rw [hA,hB]
    norm_num only [sub_self,abs_zero,show 2-(1:ℝ)=1 by norm_num,mul_one,abs_one]
    field_simp [show (3:ℝ)^(1/p)-1≠0 by linarith only [hC]] <;> ring
  rw [← base]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaDualActivationMinorCap

end

section

open HlawkaDualTwoLightReserve HlawkaDualActivationMinorCap
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaDualTwoLightJointPositiveBounds

set_option autoImplicit false

private theorem exponent_between {x p a b T : ℝ} (hp₀ : a≤p) (hp₁ : p≤b) (ha : 2<a)
    (hx : 0<x) (h₀ : x^(2/(a-2))≤T) (h₁ : x^(2/(b-2))≤T) : x^(2/(p-2))≤T := by
  have hP : 2<p := ha.trans_le hp₀
  have hB : 2<b := hP.trans_le hp₁
  have ah : 0<a-2 := by linarith only [ha]
  have ph : 0<p-2 := by linarith only [hP]
  have bh : 0<b-2 := by linarith only [hB]
  by_cases h : x≤1
  · have order : 2/(b-2)≤2/(p-2) := (div_le_div_iff₀ bh ph).2 (by linarith only [hp₁])
    exact (Real.rpow_le_rpow_of_exponent_ge hx h order).trans h₁
  · have order : 2/(p-2)≤2/(a-2) := (div_le_div_iff₀ ph ah).2 (by linarith only [hp₀])
    exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) order).trans h₀

theorem rpow_cap {p lo hi w head k t γ : ℝ}
    (hlo : lo≤p) (hhi : p≤hi) (hl : 2<lo) (hw : 0≤w) (hHead : w≤head) (hH : head≤1/2)
    (hK : 1≤k) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤k)
    (hT : 2≤t) (hT₁ : t≤(3:ℝ)^(1-1/lo))
    (hG : γ≤(hi/(hi-1))*(1-2*head)*(t-2)) :
    1+γ≤w*(1/k)^(p/(p-1))+(1-w)*(2-1/k)^(p/(p-1)) := by
  have hp : 1<p := by linarith only [hlo,hl]
  have hu : 1<hi := hp.trans_le hhi
  have q : 1≤p/(p-1) := (le_div_iff₀ (sub_pos.mpr hp)).2 (by linarith only)
  have qLo : hi/(hi-1)≤p/(p-1) := (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)).2
    (by nlinarith only [hhi])
  have loPos : 0<lo := by linarith only [hl]
  have pPos : 0<p := by linarith only [hp]
  have exp : 1-(1:ℝ)/lo≤1-1/p := by
    have z := one_div_le_one_div_of_le loPos hlo
    linarith only [z]
  have tP := hT₁.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) exp)
  let a := (3:ℝ)^(1/p)
  have a1 : 1<a := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr pPos)
  have a0 : 0<a := zero_lt_one.trans a1
  have d0 : 0<3*(a-1) := by linarith only [a1]
  have kPos : 0<k := zero_lt_one.trans_le hK
  have inverse : 1/k≤3*(a-1)/a := by
    apply (div_le_div_iff₀ kPos a0).2
    have z := (div_le_iff₀ d0).1 trial
    nlinarith only [z]
  have repr : (3:ℝ)^(1-1/p)=3/a := by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [repr] at tP
  have gap : t-2≤1-1/k := by
    have identity : 3*(a-1)/a=3-3/a := by field_simp [a0.ne'] <;> ring
    rw [identity] at inverse
    linarith only [tP,inverse]
  have increased := mul_le_mul qLo (show 1-2*head≤1-2*w by linarith only [hHead])
    (show 0≤1-2*head by linarith only [hH]) (zero_le_one.trans q)
  have all := mul_le_mul increased gap (sub_nonneg.mpr hT)
    (mul_nonneg (zero_le_one.trans q) (by linarith only [hHead,hH]))
  have known := HlawkaDualInterpolation.light_cap_lower q hK hw (hHead.trans hH)
  exact (by linarith only [hG,all] : 1+γ≤1+(p/(p-1))*((1-2*w)*(1-1/k))).trans known

theorem interval_loss {p a b ρ R c u L M t : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hc : 1≤c) (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤((b-1)*(b-2)/2)*c*ρ^2*t := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  change c+B≤L*ρ^(1-p) ∧ _
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have p0 : 0<p := by linarith only [hp]
  have r0 : 0<R := hρ.trans_le hR
  have c0 : 0<c := zero_lt_one.trans_le hc
  have ρPos : 0<ρ^(1-p) := Real.rpow_pos_of_pos hρ _
  have rPower : ρ^(p-1)≤u :=
    (Real.rpow_le_rpow hρ.le hR (show 0≤p-1 by linarith only [hp])).trans
      ((Real.rpow_le_rpow_of_exponent_ge r0 hR₁ (show a-1≤p-1 by linarith only [hpa])).trans hu)
  have cover : c*ρ^(p-1)+M≤L := (add_le_add (mul_le_mul_of_nonneg_left rPower c0.le) (le_refl M)).trans hML
  have inv : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [←Real.rpow_add hρ,show p-1+(1-p)=0 by ring,Real.rpow_zero]
  have light := mul_le_mul_of_nonneg_right cover ρPos.le
  rw [add_mul,mul_assoc c,inv,mul_one] at light
  refine ⟨light,?_⟩
  let x := (p-1)*c*ρ/M
  let xMax := (b-1)*c*R/M
  let e := 2/(p-2)
  have xmax : x≤xMax := by
    dsimp [x,xMax]
    exact div_le_div_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hpb 1) c0.le) hR hρ.le
      (mul_nonneg (by linarith only [hB]) c0.le)) hM.le
  have x0 : 0<x := by dsimp [x]; exact div_pos (mul_pos (mul_pos (by linarith only [hp]) c0) hρ) hM
  have e0 : 0<e := div_pos (by norm_num) (by linarith only [hp])
  have eFit : x^e≤t := (Real.rpow_le_rpow x0.le xmax e0.le).trans
    (exponent_between hpa hpb ha (x0.trans_le xmax) he₀ he₁)
  have q : 2*A/(p*B)=((p-1)*c/M)*ρ^(p-1) := by
    dsimp [A,B]
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
    field_simp [p0.ne',hM.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne'] <;> ring
  have exp : (p-1)*e=2+e := by dsimp [e]; field_simp [show p-2≠0 by linarith only [hp]]; ring
  have rewritePow : (2*A/(p*B))^e=ρ^2*x^e := by
    have coeff : 0≤(p-1)*c/M := div_nonneg (mul_nonneg (by linarith only [hp]) c0.le) hM.le
    have xEq : x=((p-1)*c/M)*ρ := by dsimp [x]; ring
    rw [q,xEq,Real.mul_rpow coeff (Real.rpow_nonneg hρ.le _),←Real.rpow_mul hρ.le,exp,
      Real.rpow_add hρ,Real.rpow_two,Real.mul_rpow coeff hρ.le]
    ring
  have coat : (1-2/p)*A=(p-1)*(p-2)/2*c := by dsimp [A]; field_simp [p0.ne'] <;> ring
  have pcoef : (p-1)*(p-2)/2*c≤(b-1)*(b-2)/2*c := by
    have z := mul_le_mul (sub_le_sub_right hpb 1) (sub_le_sub_right hpb 2)
      (show 0≤p-2 by linarith only [hp]) (show 0≤b-1 by linarith only [hB])
    nlinarith only [mul_le_mul_of_nonneg_right z c0.le]
  have bNonneg : 0≤((b-1)*(b-2)/2)*c := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  change (1-2/p)*A*(2*A/(p*B))^e≤_
  rw [coat,rewritePow,←mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right pcoef (sq_nonneg ρ)) eFit
    (Real.rpow_nonneg x0.le _) (mul_nonneg bNonneg (sq_nonneg _))

theorem interval_analytic {p a b ρ R W γ c u L M t : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hW : 0<W) (hW₁ : W≤1) (hγ : 0≤γ) (hγ₁ : b*γ≤1) (hc : 1≤c)
    (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t)
    (fit : ((b-1)*(b-2)/2)*c*R^2*t≤(a-1)*γ*(1-b*γ)) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p) := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  let e := 2/(p-2)
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have c0 : 0<c := zero_lt_one.trans_le hc
  obtain ⟨light,raw⟩ := interval_loss ha hpa hpb hρ hR hR₁ hc hu hM hML he₀ he₁
  refine ⟨light,?_⟩
  have r2 : ρ^2≤R^2 := (sq_le_sq₀ hρ.le (hρ.trans_le hR).le).2 hR
  have x0 : 0≤(b-1)*c*R/M := div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB]) c0.le)
    (hρ.trans_le hR).le) hM.le
  have t0 : 0≤t := (Real.rpow_nonneg x0 _).trans he₀
  have bNonneg : 0≤((b-1)*(b-2)/2)*c := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  have fit' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r2 bNonneg) t0
  have maxLoss : (1-2/p)*A*(2*A/(p*B))^e≤(a-1)*γ*(1-b*γ) := raw.trans (fit'.trans fit)
  have reserve : (a-1)*γ*(1-b*γ)≤(p-1)*γ*(1-p*γ) := by
    have pAbove : (a-1)*γ≤(p-1)*γ := mul_le_mul_of_nonneg_right (sub_le_sub_right hpa 1) hγ
    have pos : 0≤1-b*γ := sub_nonneg.mpr hγ₁
    have order : 1-b*γ≤1-p*γ := sub_le_sub_left (mul_le_mul_of_nonneg_right hpb hγ) _
    exact mul_le_mul pAbove order pos (mul_nonneg (by linarith only [hp]) hγ)
  have round := (one_sub_negative_power_bracket (show 0≤p-1 by linarith only [hp]) hγ).1
  rw [show -(p-1)=1-p by ring,show p-1+1=p by ring] at round
  have ratio : 1+γ≤(W+γ)/W := (le_div_iff₀ hW).2 (by nlinarith only [mul_le_of_le_one_right hγ hW₁])
  have power := Real.rpow_le_rpow_of_nonpos (show 0<1+γ by linarith only [hγ]) ratio
    (show 1-p≤0 by linarith only [hp])
  exact maxLoss.trans (reserve.trans (round.trans (sub_le_sub_left power _)))

theorem interval_light_mass {p a b ρ R W W₀ γ c u L M t ε E : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b) (hρ : 0<ρ) (hR : ρ≤R) (hR₁ : R≤1)
    (hW₀ : 0<W₀) (hW : W₀≤W) (wScale : W*ρ^2≤W₀*R^2)
    (hε : 0≤ε) (hE : ε≤E) (hγ : 0≤γ) (hγ₁ : b*γ≤W₀) (hc : 1≤c)
    (hu : R^(a-1)≤u) (hM : 0<M) (hML : c*u+M≤L)
    (he₀ : ((b-1)*c*R/M)^(2/(a-2))≤t) (he₁ : ((b-1)*c*R/M)^(2/(b-2))≤t)
    (fit : W₀*E*((b-1)*(b-2)/2)*c*R^2*t≤(a-1)*γ*(1-b*γ/W₀)) :
    let A := (p*(p-1)/2)*c
    let B := M*ρ^(1-p)
    c+B≤L*ρ^(1-p) ∧
      ε*((1-2/p)*A*(2*A/(p*B))^(2/(p-2)))≤1-((W+γ)/W)^(1-p) := by
  let A := (p*(p-1)/2)*c
  let B := M*ρ^(1-p)
  let d := (1-2/p)*A*(2*A/(p*B))^(2/(p-2))
  let C := ((b-1)*(b-2)/2)*c
  have hp : 2<p := ha.trans_le hpa
  have hB : 2<b := hp.trans_le hpb
  have c0 : 0<c := zero_lt_one.trans_le hc
  have w0 : 0<W := hW₀.trans_le hW
  obtain ⟨light,raw⟩ := interval_loss ha hpa hpb hρ hR hR₁ hc hu hM hML he₀ he₁
  change d≤C*ρ^2*t at raw
  change c+B≤L*ρ^(1-p) ∧ ε*d≤_
  refine ⟨light,?_⟩
  have x0 : 0≤(b-1)*c*R/M := div_nonneg (mul_nonneg (mul_nonneg (by linarith only [hB]) c0.le)
    (hρ.trans_le hR).le) hM.le
  have t0 : 0≤t := (Real.rpow_nonneg x0 _).trans he₀
  have bNonneg : 0≤C := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hB]) (by linarith only [hB])) (by norm_num)) c0.le
  have route := mul_le_mul_of_nonneg_left raw (mul_nonneg w0.le hε)
  have geometric := mul_le_mul hE wScale (mul_nonneg w0.le (sq_nonneg ρ)) (hε.trans hE)
  have fit' := mul_le_mul_of_nonneg_right geometric (mul_nonneg bNonneg t0)
  have paid : W*(ε*d)≤(a-1)*γ*(1-b*γ/W₀) := by
    dsimp only [C] at route fit'
    nlinarith only [route,fit',fit]
  have g := div_le_div_of_nonneg_left hγ hW₀ hW
  have pγ := mul_le_mul hpb g (div_nonneg hγ w0.le) (by linarith only [hB])
  have order : 1-b*γ/W₀≤1-p*(γ/W) := by
    rw [show b*(γ/W₀)=b*γ/W₀ by ring] at pγ
    linarith only [pγ]
  have sign : 0≤1-b*γ/W₀ := sub_nonneg.mpr ((div_le_one hW₀).2 hγ₁)
  have pa := mul_le_mul_of_nonneg_right (sub_le_sub_right hpa 1) hγ
  have reserve : (a-1)*γ*(1-b*γ/W₀)≤(p-1)*γ*(1-p*(γ/W)) := by
    exact mul_le_mul pa order sign (mul_nonneg (by linarith only [hp]) hγ)
  have bracket := (one_sub_negative_power_bracket (show 0≤p-1 by linarith only [hp])
    (div_nonneg hγ w0.le)).1
  rw [show -(p-1)=1-p by ring,show p-1+1=p by ring,
    show 1+γ/W=(W+γ)/W by rw [add_div,div_self w0.ne']] at bracket
  have exactScale : W*((p-1)*(γ/W)*(1-p*(γ/W)))=(p-1)*γ*(1-p*(γ/W)) := by
    field_simp [w0.ne'] <;> ring
  have received := mul_le_mul_of_nonneg_left bracket w0.le
  rw [exactScale] at received
  have outcome := paid.trans (reserve.trans received)
  by_contra! error
  exact (not_lt_of_ge outcome) (mul_lt_mul_of_pos_left error w0)


end HlawkaDualTwoLightJointPositiveBounds

end

section
namespace HlawkaDualHalfCapContinuation
theorem light_cap_centered_tilt {q K w : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    (hK : 1 ≤ K) (hw : w ≤ 1/2) :
    1+q*(q-1)/2*(1-1/K)^2 + (1/2-w)*(q+1)*(1-1/K) ≤
      w*(1/K)^q+(1-w)*(2-1/K)^q := by
  open HlawkaDualInterpolation in
  have center := light_cap_centered_quadratic hq₁ hq₂ hK (w := 1/2) le_rfl
  have hK₀ := zero_lt_one.trans_le hK
  have hInv : 1/K ≤ 1 := (div_le_iff₀ hK₀).2 (by simpa only [one_mul] using hK)
  have small : (1/K)^q ≤ 1/K := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (one_div_pos.mpr hK₀) hInv hq₁
  have large : 1+q*(1-1/K) ≤ (2-1/K)^q := by
    simpa using HlawkaDualInterpolation.light_cap_lower hq₁ hK (w := 0) le_rfl (by norm_num)
  have changeSide : (q+1)*(1-1/K) ≤ (2-1/K)^q-(1/K)^q := by
    linarith only [small,large,show (q+1)*(1-1/K)=q*(1-1/K)+1-1/K by ring]
  have side := mul_le_mul_of_nonneg_left changeSide (sub_nonneg.mpr hw)
  calc
    _ ≤ 1/2*(1/K)^q+(1-1/2)*(2-1/K)^q + (1/2-w)*((2-1/K)^q-(1/K)^q) := by
      nlinarith only [center,side]
    _ = _ := by ring


end HlawkaDualHalfCapContinuation

end

section

open HlawkaDualTwoLightJointPositiveBounds

namespace HlawkaDualTwoLightJointPositiveCentered

set_option autoImplicit false

private theorem trial_gap {p lo K t : ℝ} (hlo : lo≤p) (hl : 2<lo)
    (hK : 1≤K) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (ht : t≤(3:ℝ)^(1-1/lo)) : t-2≤1-1/K := by
  have lp : 0<lo := by linarith only [hl]
  have pp : 0<p := lp.trans_le hlo
  have exp : 1-(1:ℝ)/lo≤1-1/p := by linarith only [one_div_le_one_div_of_le lp hlo]
  have swing := ht.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) exp)
  let a := (3:ℝ)^(1/p)
  have a1 : 1<a := Real.one_lt_rpow (by norm_num) (one_div_pos.mpr pp)
  have a0 : 0<a := zero_lt_one.trans a1
  have d0 : 0<3*(a-1) := by linarith only [a1]
  have kPos : 0<K := zero_lt_one.trans_le hK
  have inverse : 1/K≤3*(a-1)/a := by
    apply (div_le_div_iff₀ kPos a0).2
    nlinarith only [(div_le_iff₀ d0).1 trial]
  have repr : (3:ℝ)^(1-1/p)=3/a := by rw [Real.rpow_sub (by norm_num),Real.rpow_one]
  rw [repr] at swing
  have identity : 3*(a-1)/a=3-3/a := by field_simp [a0.ne'] <;> ring
  rw [identity] at inverse
  linarith only [swing,inverse]

theorem rpow_cap_centered {p lo hi w head k t γ : ℝ}
    (hlo : lo≤p) (hhi : p≤hi) (hl : 2<lo) (hw : 0≤w) (hHead : w≤head) (hH : head≤1/2)
    (hK : 1≤k) (trial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤k)
    (hT : 2≤t) (hT₁ : t≤(3:ℝ)^(1-1/lo))
    (hG : let r := hi/(hi-1); let d := t-2;
      γ≤max (r*(1-2*head)*d) (r*(r-1)/2*d^2+(1/2-head)*(r+1)*d)) :
    1+γ≤w*(1/k)^(p/(p-1))+(1-w)*(2-1/k)^(p/(p-1)) := by
  let r := hi/(hi-1)
  let d := t-2
  let q := p/(p-1)
  let e := 1-1/k
  change γ≤max (r*(1-2*head)*d) (r*(r-1)/2*d^2+(1/2-head)*(r+1)*d) at hG
  by_cases h : r*(r-1)/2*d^2+(1/2-head)*(r+1)*d≤r*(1-2*head)*d
  · exact rpow_cap hlo hhi hl hw hHead hH hK trial hT hT₁
      (by simpa only [max_eq_left h] using hG)
  have hp : 1<p := by linarith only [hl,hlo]
  have hu : 1<hi := hp.trans_le hhi
  have hr : 1≤r := (le_div_iff₀ (sub_pos.mpr hu)).2 (by linarith)
  have hq : r≤q := (div_le_div_iff₀ (sub_pos.mpr hu) (sub_pos.mpr hp)).2 (by nlinarith only [hhi])
  have hq2 : q≤2 := (div_le_iff₀ (sub_pos.mpr hp)).2 (by linarith only [hl,hlo])
  have d0 : 0≤d := sub_nonneg.mpr hT
  have de : d≤e := trial_gap hlo hl hK trial hT₁
  have d2 := (sq_le_sq₀ d0 (d0.trans de)).2 de
  have qord : r*(r-1)≤q*(q-1) := mul_le_mul hq (sub_le_sub_right hq 1)
    (sub_nonneg.mpr hr) (zero_le_one.trans (hr.trans hq))
  have qdiv : r*(r-1)/2≤q*(q-1)/2 := by linarith only [qord]
  have qnon : 0≤q*(q-1)/2 := div_nonneg (mul_nonneg (zero_le_one.trans (hr.trans hq))
    (sub_nonneg.mpr (hr.trans hq))) (by norm_num)
  have quad := mul_le_mul qdiv d2 (sq_nonneg _) qnon
  have qt : r+1≤q+1 := add_le_add hq (le_refl (1:ℝ))
  have mass : 1/2-head≤1/2-w := sub_le_sub_left hHead _
  have w0 : 0≤1/2-w := sub_nonneg.mpr (hHead.trans hH)
  have tm := mul_le_mul mass qt (by linarith only [hr]) w0
  have tilt := mul_le_mul tm de d0 (mul_nonneg w0 (by linarith only [hr,hq]))
  have selected : γ≤r*(r-1)/2*d^2+(1/2-head)*(r+1)*d := by
    simpa only [max_eq_right (le_of_not_ge h)] using hG
  have cap := HlawkaDualHalfCapContinuation.light_cap_centered_tilt (hr.trans hq) hq2 hK (hHead.trans hH)
  exact (by linarith only [selected,quad,tilt] :
    1+γ≤1+q*(q-1)/2*e^2+(1/2-w)*(q+1)*e).trans cap


end HlawkaDualTwoLightJointPositiveCentered

end

section

open Set HlawkaDualTwoLightJointPower HlawkaDualTwoLightJointPositiveBounds
open HlawkaDualTwoLightJointPositiveCentered HlawkaDualTwoLightScalar
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualTwoLightJointPositiveRatio

set_option autoImplicit false

noncomputable def lightRatio (u v : ℝ) : ℝ :=
  let η := (u-v)/(u+v)
  (1-|η|)/(1+|η|)

theorem lightRatio_mem {u v : ℝ} (hu : 0<u) (hv : 0<v) : lightRatio u v∈Ioc (0:ℝ) 1 := by
  let η := (u-v)/(u+v)
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos (add_pos hu hv),div_lt_iff₀ (add_pos hu hv),one_mul,abs_lt]
    exact ⟨by linarith only [hu],by linarith only [hv]⟩
  have hM : 0<1+|η| := by positivity
  exact ⟨div_pos (sub_pos.mpr hη) hM,(div_le_one hM).2 (by linarith only [abs_nonneg η])⟩

structure Window where
  lo : ℝ
  hi : ℝ
  width : ℝ
  head : ℝ
  ratioLo : ℝ
  ratioHi : ℝ
  c : ℝ
  level : ℝ
  u : ℝ
  m : ℝ
  t : ℝ
  gamma : ℝ
  trial : ℝ

noncomputable def Window.rho (D : Window) : ℝ := D.width/(1-D.width)
noncomputable def Window.arg (D : Window) : ℝ := (D.hi-1)*D.c*D.rho/D.m
noncomputable def Window.epsilon (D : Window) : ℝ := 2*D.ratioHi/(1+D.ratioHi)

structure Window.Valid (D : Window) : Prop where
  pFloor : 2<D.lo
  widthCeil : D.width<1
  headCeil : D.head≤1/2
  curvaturePos : 1≤D.c
  curvature : (2:ℝ)^(D.hi-3)≤D.c
  rhoCeil : D.rho≤1
  rhoPower : D.rho^(D.lo-1)≤D.u
  lightPos : 0<D.m
  lightRoom : D.c*D.u+D.m≤D.level
  exponentLo : D.arg^(2/(D.lo-2))≤D.t
  exponentHi : D.arg^(2/(D.hi-2))≤D.t
  gammaPos : 0≤D.gamma
  gammaCeil : D.hi*D.gamma≤1-D.width
  trialPos : 2≤D.trial
  trialPower : D.trial≤(3:ℝ)^(1-1/D.lo)
  gammaFit : let r := D.hi/(D.hi-1); let d := D.trial-2;
    D.gamma≤max (r*(1-2*D.head)*d) (r*(r-1)/2*d^2+(1/2-D.head)*(r+1)*d)
  reserveFit : (1-D.width)*D.epsilon*((D.hi-1)*(D.hi-2)/2)*D.c*D.rho^2*D.t≤
    (D.lo-1)*D.gamma*(1-D.hi*D.gamma/(1-D.width))
  angles : ∀ p∈Icc D.lo D.hi, ∀ r : ℝ, 0<r → D.ratioLo≤r → ∀ x : ℝ, D.level≤joint p r x

def Window.pair (D : Window) (u v : ℝ) : Prop :=
  u+v≤D.width ∧ lightRatio u v∈Icc D.ratioLo D.ratioHi

private theorem rho_weight {s W S : ℝ} (hs : 0≤s) (hS : s≤S) (h₁ : S<1)
    (hm : W+s=1) : W*(s/W)^2≤(1-S)*(S/(1-S))^2 := by
  have W₀ : 0<1-S := sub_pos.mpr h₁
  have scale : 1-S≤W := by linarith only [hS,hm]
  have w₀ : 0<W := W₀.trans_le scale
  have rs : s^2≤S^2 := (sq_le_sq₀ hs (hs.trans hS)).2 hS
  rw [show W*(s/W)^2=s^2/W by field_simp [w₀.ne'] <;> ring,
    show (1-S)*(S/(1-S))^2=S^2/(1-S) by field_simp [W₀.ne'] <;> ring]
  exact (div_le_div_of_nonneg_right rs w₀.le).trans (div_le_div_of_nonneg_left (sq_nonneg S) W₀ scale)

private theorem light_mass_bound {u v R : ℝ} (hu : 0<u) (hv : 0<v) (hR : lightRatio u v≤R) :
    let η := (u-v)/(u+v)
    1-|η|≤2*R/(1+R) := by
  let η := (u-v)/(u+v)
  let ε := 1-|η|
  let M := 1+|η|
  let r := lightRatio u v
  have r₀ : 0<r := (lightRatio_mem hu hv).1
  have R₀ : 0<R := r₀.trans_le hR
  have M₀ : 0<M := by dsimp [M]; positivity
  have ep : (2*r)/(1+r)=ε := by
    have total : M+ε=2 := by dsimp [M,ε]; ring
    change (2*(ε/M))/(1+ε/M)=ε
    rw [show 1+ε/M=(M+ε)/M by rw [add_div,div_self M₀.ne'],total]
    field_simp [M₀.ne']
  change ε≤2*R/(1+R)
  rw [←ep]
  exact (div_le_div_iff₀ (by linarith only [r₀]) (by linarith only [R₀])).2 (by nlinarith only [hR])

private theorem moment {D : Window} (h : D.Valid) {p : ℝ} (hp : p∈Icc D.lo D.hi)
    {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hPair : D.pair w₂ w₃) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+D.gamma ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let ρ := s/W
  let η := (w₂-w₃)/s
  let r := lightRatio w₂ w₃
  let ε := 1-|η|
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hρ : 0<ρ := div_pos hs hW
  have pp : 2<p := h.pFloor.trans_le hp.1
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hMass]
  have width : s≤D.width := hPair.1
  have W₀ : 0<1-D.width := sub_pos.mpr h.widthCeil
  have scale : 1-D.width≤W := by linarith only [width,hsum]
  have rho : ρ≤D.rho := by
    apply (div_le_div_iff₀ hW W₀).2
    rw [show W=1-s by linarith only [hsum]]
    nlinarith only [width]
  have r0 : 0<r := (lightRatio_mem hw₂ hw₃).1
  have hη : |η|<1 := by
    dsimp [η,s]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  have eps0 : 0≤ε := by
    exact sub_nonneg.mpr hη.le
  have eps : ε≤D.epsilon := light_mass_bound hw₂ hw₃ hPair.2.2
  have curv := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
    (show p-3≤D.hi-3 by linarith only [hp.2])).trans h.curvature
  let A := (p*(p-1)/2)*D.c
  let B := D.m*ρ^(1-p)
  have hA : 0<A := mul_pos (div_pos (mul_pos (by linarith only [pp]) (by linarith only [pp])) (by norm_num))
    (zero_lt_one.trans_le h.curvaturePos)
  have hB : 0<B := mul_pos h.lightPos (Real.rpow_pos_of_pos hρ _)
  obtain ⟨light,reserve⟩ := interval_light_mass h.pFloor hp.1 hp.2 hρ rho h.rhoCeil W₀ scale
    (rho_weight hs.le width h.widthCeil hsum) eps0 eps h.gammaPos h.gammaCeil h.curvaturePos h.rhoPower
    h.lightPos h.lightRoom h.exponentLo h.exponentHi h.reserveFit
  exact HlawkaDualTwoLightJointPositive.positive_cap_budget_light_mass pp hw₀ hw₁ hw₂ hw₃ hMass
    h.gammaPos hA hB h.curvaturePos curv le_rfl r0 le_rfl (h.angles p hp r r0 hPair.2.1) light reserve

theorem scalar_of_window {D : Window} (h : D.Valid) {p : ℝ} (hp : p∈Icc D.lo D.hi)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (head : w 0≤D.head)
    (hPair : D.pair (w 2) (w 3) ∨ D.pair (w 1) (w 3) ∨ D.pair (w 2) (w 1)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp' : 1<p := by linarith only [h.pFloor,hp.1]
  have hCap := rpow_cap_centered hp.1 hp.2 h.pFloor (hw 0).le head h.headCeil (one_le_cyclicConstant hp')
    (HlawkaDualActivationMinorCap.cyclic_trial_at_one hp') h.trialPos h.trialPower h.gammaFit
  have total : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp' w hw
  rcases hPair with h1|h1|h1
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 1) (hw 2) (hw 3) total h1
    exact ⟨a,b,c,ha,hb,hc,hABC.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 2) (hw 1) (hw 3)
      (by linarith only [total]) h1
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hABC,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have z := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [z]
  · obtain ⟨a,b,c,ha,hb,hc,hABC,hF⟩ := moment h hp (hw 0) (hw 3) (hw 2) (hw 1)
      (by linarith only [total]) h1
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hABC,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have z := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [z]


end HlawkaDualTwoLightJointPositiveRatio

end

section
namespace HlawkaDualHalfFar
theorem power_enclosure {x lower upper : ℝ} {n d : ℕ}
    (hx : 0 ≤ x) (hl : 0 ≤ lower) (hu : 0 ≤ upper) (hd : 0 < d)
    (hL : lower^d ≤ x^n) (hU : x^n ≤ upper^d) :
    lower ≤ x^((n:ℝ)/d) ∧ x^((n:ℝ)/d) ≤ upper := by
  have hd' : (0:ℝ)<d := by exact_mod_cast hd
  have exponent : ((n:ℝ)/d)*(d:ℝ)=(n:ℝ) := div_mul_cancel₀ _ hd'.ne'
  have value : (x^((n:ℝ)/d))^(d:ℝ)=x^n := by
    rw [← Real.rpow_mul hx, exponent, Real.rpow_natCast]
  have nonnegative := Real.rpow_nonneg hx ((n:ℝ)/d)
  refine ⟨(Real.rpow_le_rpow_iff hl nonnegative hd').1 ?_,
    (Real.rpow_le_rpow_iff nonnegative hu hd').1 ?_⟩
  · rwa [value, Real.rpow_natCast]
  · rwa [value, Real.rpow_natCast]


end HlawkaDualHalfFar

end

section
open HlawkaDualHalfFar
namespace HlawkaDualHalfFarRational
structure PowerBounds where
  lower : ℚ
  upper : ℚ

def PowerBounds.valid (b : PowerBounds) (x : ℚ) (n d : ℕ) : Prop :=
  0≤x ∧ 0≤b.lower ∧ 0≤b.upper ∧ b.lower^d≤x^n ∧ x^n≤b.upper^d

theorem PowerBounds.sound {b : PowerBounds} {x : ℚ} {n d : ℕ} (hd : 0<d)
    (h : b.valid x n d) : (b.lower:ℝ)≤(x:ℝ)^((n:ℝ)/d) ∧ (x:ℝ)^((n:ℝ)/d)≤(b.upper:ℝ) := by
  exact power_enclosure (by exact_mod_cast h.1) (by exact_mod_cast h.2.1) (by exact_mod_cast h.2.2.1)
    hd (by exact_mod_cast h.2.2.2.1) (by exact_mod_cast h.2.2.2.2)


end HlawkaDualHalfFarRational

end

section

open Set HlawkaDualTwoLightJointPower HlawkaDualTwoLightPower HlawkaDualHalfFarRational

namespace HlawkaDualTwoLightJointInterval

set_option autoImplicit false

private theorem lower_power {x a : ℚ} {n d : ℕ} (hd : 0<d)
    (hx : 0≤x) (ha : 0≤a) (hpow : a^d≤x^n) :
    (a:ℝ)≤(x:ℝ)^((n:ℝ)/d) :=
  (PowerBounds.sound (b:=⟨a,(max 1 x)^n⟩) hd
    ⟨hx,ha,pow_nonneg (zero_le_one.trans (le_max_left (1:ℚ) x)) n,hpow,by
      have base := pow_le_pow_left₀ hx (le_max_right 1 x) n
      have hi : (1:ℚ)≤(max 1 x)^n := one_le_pow₀ (le_max_left 1 x)
      exact base.trans (le_self_pow₀ hi hd.ne')⟩).1

private theorem lower_between {x y z p a b : ℝ} (ha : 0≤a) (hp₀ : a≤p) (hp₁ : p≤b)
    (hx : 0≤x) (hxy : x≤y) (lo : z≤x^a) (hi : z≤x^b) : z≤y^p := by
  refine le_trans ?_ (Real.rpow_le_rpow hx hxy (ha.trans hp₀))
  by_cases hx₁ : x≤1
  · exact hi.trans (Real.rpow_le_rpow_of_exponent_ge' hx hx₁ (ha.trans hp₀) hp₁)
  · exact lo.trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx₁) hp₀)

structure Params where
  pLowNum : ℕ
  pLowDen : ℕ
  pHighNum : ℕ
  pHighDen : ℕ
  ratio : ℚ
  level : ℚ

noncomputable def Params.pLo (z : Params) : ℝ := z.pLowNum/z.pLowDen
noncomputable def Params.pHi (z : Params) : ℝ := z.pHighNum/z.pHighDen

def Cell.Valid (Z : Params) (l u a b c : ℚ) : Prop :=
  let x := l+1
  let y := max (l-Z.ratio) (max (Z.ratio-u) 0)
  let z := max |l| |u|
  0≤x ∧ z≤1 ∧ 0≤a ∧ 0≤b ∧ 0≤c ∧
    a^Z.pLowDen≤x^Z.pLowNum ∧ a^Z.pHighDen≤x^Z.pHighNum ∧
    b^Z.pLowDen≤y^Z.pLowNum ∧ b^Z.pHighDen≤y^Z.pHighNum ∧ z^Z.pLowNum≤c^Z.pLowDen ∧
    Z.level≤(a+b/Z.ratio-(1+1/Z.ratio)*c)/2

instance (Z : Params) (l u a b c : ℚ) : Decidable (Cell.Valid Z l u a b c) := by
  unfold Cell.Valid
  infer_instance

theorem Cell.sound {Z : Params} {l u a b c : ℚ} {x p : ℝ} (h : Cell.Valid Z l u a b c)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio)
    (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (l:ℝ) (u:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  obtain ⟨nonnegL,normU,a0,b0,c0,a10,a4,b10,b4,c10,endGap⟩ := h
  let y := max (l-Z.ratio) (max (Z.ratio-u) 0)
  let r : ℝ := Z.ratio
  have r0 : 0<r := by dsimp [r]; exact_mod_cast hr
  have h0 : 0≤Z.pLo := by unfold Params.pLo; positivity
  have l1 : (0:ℝ)≤(l:ℝ)+1 := by exact_mod_cast nonnegL
  have y0 : 0≤y := le_trans (le_max_right (Z.ratio-u) 0) (le_max_right _ _)
  have yCast : (y:ℝ)=max ((l:ℝ)-r) (max (r-(u:ℝ)) 0) := by dsimp [y,r]; push_cast; rfl
  have rlower : (y:ℝ)≤|x-r| := by
    rw [yCast,max_le_iff,max_le_iff]
    exact ⟨(sub_le_sub_right hx.1 r).trans (le_abs_self _),
      (sub_le_sub_left hx.2 r).trans (by simpa only [neg_sub] using neg_le_abs (x-r)),abs_nonneg _⟩
  have y0' : (0:ℝ)≤y := by exact_mod_cast y0
  have left := lower_between h0 hp₀ hp₁ l1 (add_le_add hx.1 (le_refl (1:ℝ)))
    (by have z := lower_power hD₀ nonnegL a0 a10; push_cast at z; exact z)
    (by have z := lower_power hD₁ nonnegL a0 a4; push_cast at z; exact z)
  have right := lower_between h0 hp₀ hp₁ y0' rlower
    (lower_power hD₀ y0 b0 b10) (lower_power hD₁ y0 b0 b4)
  have z0 : 0≤max |l| |u| := le_trans (abs_nonneg l) (le_max_left _ _)
  have al : |(l:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_left |l| |u|)
  have au : |(u:ℝ)|≤((max |l| |u|:ℚ):ℝ) := by exact_mod_cast (le_max_right |l| |u|)
  have X := abs_le.mpr ⟨(abs_le.mp al).1.trans hx.1,hx.2.trans (abs_le.mp au).2⟩
  have X1 : |x|≤1 := X.trans (by exact_mod_cast normU)
  have C := (PowerBounds.sound (b:=⟨0,c⟩) hD₀ ⟨z0,le_rfl,c0,
    by simp [zero_pow hD₀.ne',pow_nonneg z0],c10⟩).2
  have rz : |x|^p≤(c:ℝ) := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) X1 h0 hp₀).trans
    ((Real.rpow_le_rpow (abs_nonneg _) X h0).trans C)
  have core : (Z.level:ℝ)≤(a+b/r-(1+1/r)*c)/2 := by
    have z : ((Z.level:ℚ):ℝ)≤(((a+b/Z.ratio-(1+1/Z.ratio)*c)/2:ℚ):ℝ) := Rat.cast_le.2 endGap
    simpa only [r,Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] using z
  change (Z.level:ℝ)≤(|x+1|^p+|x-r|^p/r-(1+1/r)*|x|^p)/2
  rw [abs_of_nonneg (l1.trans (add_le_add hx.1 (le_refl (1:ℝ))))]
  have plus := div_le_div_of_nonneg_right right r0.le
  have minus := mul_le_mul_of_nonneg_left rz (by positivity : 0≤1+1/r)
  linarith only [left,plus,minus,core]

inductive Cover where
  | cell (a b c : ℚ)
  | split (mid : ℚ) (lower upper : Cover)

def Cover.check (Z : Params) (lo hi : ℚ) : Cover→Bool
  | .cell a b c => decide (Cell.Valid Z lo hi a b c)
  | .split mid L R => L.check Z lo mid && R.check Z mid hi

theorem Cover.sound {Z : Params} {lo hi : ℚ} {tree : Cover} (h : tree.check Z lo hi=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio)
    {x p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  induction tree generalizing lo hi with
  | cell a b c => exact Cell.sound (of_decide_eq_true h) hD₀ hD₁ hr hp₀ hp₁ hx
  | split mid L R ihL ihR =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    by_cases lower : x≤(mid:ℝ)
    · exact ihL l ⟨hx.1,lower⟩
    · exact ihR r ⟨le_of_not_ge lower,hx.2⟩

theorem whole_of_compact {Z : Params} (hr : 0<Z.ratio) (ha : 2<Z.pLo)
    (hL₀ : (Z.level:ℝ)≤Z.pLo/4)
    {T : ℝ} (hT0 : 0≤T) (hT : T≤(1/2:ℝ)^(Z.pHi-2))
    (fit : (Z.level:ℝ)≤(Z.pLo*(Z.pLo-1)/4)*T)
    {p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi)
    (compact : ∀ x∈Icc (-1:ℝ) (1/2), (Z.level:ℝ)≤joint p Z.ratio x)
    (x : ℝ) : (Z.level:ℝ)≤joint p Z.ratio x := by
  have hp : 2<p := ha.trans_le hp₀
  have r0 : (0:ℝ)<Z.ratio := by exact_mod_cast hr
  have p0 : 0<p := by linarith only [hp]
  have p10 : 0<p-1 := by linarith only [hp]
  have C0 : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg p0.le p10.le) (by norm_num)
  rw [joint_divergence r0]
  have second := div_nonneg (divergence_nonneg (p:=p) (b:=x) (h:=-(Z.ratio:ℝ)) hp) r0.le
  by_cases lower : -1≤x
  · by_cases upper : x≤1/2
    · rw [←joint_divergence r0]
      exact compact x ⟨lower,upper⟩
    · have x0 : 0≤x := by linarith only [lt_of_not_ge upper]
      have xhalf : (1/2:ℝ)≤|x| := by rw [abs_of_nonneg x0]; exact le_of_not_ge upper
      have S := hT.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
        (by norm_num) (show p-2≤Z.pHi-2 by linarith only [hp₁]))
      have pow := S.trans (Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1/2) xhalf
        (show 0≤p-2 by linarith only [hp]))
      have coeff : Z.pLo*(Z.pLo-1)/4≤p*(p-1)/4 := by
        have z := mul_le_mul hp₀ (sub_le_sub_right hp₀ 1) (show 0≤Z.pLo-1 by linarith only [ha]) p0.le
        linarith only [z]
      have z := fit.trans (mul_le_mul coeff pow hT0 (by linarith only [C0]))
      have h := aligned_quadratic (p:=p) (b:=x) (h:=1) hp (by simpa using x0)
      norm_num at h
      linarith only [h,second,z]
  · have x1 : 1≤|x| := by
      rw [abs_of_nonpos (by linarith only [lt_of_not_ge lower])]
      linarith only [lt_of_not_ge lower]
    have px := Real.rpow_le_rpow (by norm_num : (0:ℝ)≤1) x1 (show 0≤p-2 by linarith only [hp])
    rw [Real.one_rpow] at px
    have h := HlawkaDualTwoLightActivation055.divergence_sharp_quadratic (p:=p) (b:=x) (h:=1) hp
    have z := mul_le_mul_of_nonneg_left px (by linarith only [p0] : 0≤p/2)
    norm_num at h z
    linarith only [h,z,second,hL₀,hp₀]

theorem whole {Z : Params} {tree : Cover} (h : tree.check Z (-1) (1/2)=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (ha : 2<Z.pLo)
    (hL₀ : (Z.level:ℝ)≤Z.pLo/4)
    {T : ℝ} (hT0 : 0≤T) (hT : T≤(1/2:ℝ)^(Z.pHi-2))
    (fit : (Z.level:ℝ)≤(Z.pLo*(Z.pLo-1)/4)*T)
    {p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (x : ℝ) : (Z.level:ℝ)≤joint p Z.ratio x :=
  whole_of_compact hr ha hL₀ hT0 hT fit hp₀ hp₁
    (fun _ hx ↦ Cover.sound h hD₀ hD₁ hr hp₀ hp₁ (by norm_num; exact hx)) x

theorem universal_of_exponent {p pHi L r x : ℝ} (hp : 2<p) (hpHi : p≤pHi) (hr : 0<r)
    (hL : L≤(1/2:ℝ)^(pHi-1)) : L≤joint p r x := by
  have base := hL.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
    (by norm_num) (show p-1≤pHi-1 by linarith only [hpHi]))
  have upper : (1/2:ℝ)^(p-1)=(2:ℝ)^(1-p) := by
    rw [Real.div_rpow (by norm_num) (by norm_num),Real.one_rpow,
      show 1-p=-(p-1) by ring,Real.rpow_neg (by norm_num),one_div]
  rw [upper] at base
  have B := HlawkaTwoPlusTwo.power_bregman (p:=p) (a:=x) (b:=x+1) hp
  rw [show x+1-x=1 by ring,abs_one,Real.one_rpow,mul_one] at B
  have first : (2:ℝ)^(2-p)≤divergence p x 1 := by unfold divergence; linarith only [B]
  have second := div_nonneg (divergence_nonneg (p:=p) (b:=x) (h:=-r) hp) hr.le
  have shift : (2:ℝ)^(2-p)=2*(2:ℝ)^(1-p) := by
    rw [show (2:ℝ)-p=1+(1-p) by ring,Real.rpow_add (by norm_num),Real.rpow_one]
  rw [joint_divergence hr]
  linarith only [base,first,second,shift]


end HlawkaDualTwoLightJointInterval

end

section

open Set HlawkaTwoPlusTwo HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightJointPower HlawkaDualTwoLightJointInterval HlawkaDualHalfFarRational

namespace HlawkaDualTwoLightJointTangent

set_option autoImplicit false

private theorem convex_abs {p : ℝ} (hp : 2<p) : ConvexOn ℝ univ (fun x : ℝ ↦ |x|^p) := by
  have eq : divergence p 0=(fun x : ℝ ↦ |x|^p) := by
    funext x
    simp [divergence,signedPower,Real.zero_rpow (show p≠0 by linarith only [hp]),
      Real.zero_rpow (show p-1≠0 by linarith only [hp])]
  rw [←eq]
  exact divergence_convex hp

private theorem bound {p r l u a b dl du el eu c d L x : ℝ}
    (hp : 2<p) (hr : 0<r) (hl : l<u)
    (hx : x∈Icc l u)
    (ha : a≤|(l+u)/2+1|^p) (hb : b≤|(l+u)/2-r|^p)
    (hDl : dl≤p*signedPower (p-1) ((l+u)/2+1)) (hDu : p*signedPower (p-1) ((l+u)/2+1)≤du)
    (hEl : el≤p*signedPower (p-1) ((l+u)/2-r)) (hEu : p*signedPower (p-1) ((l+u)/2-r)≤eu)
    (hc : |l|^p≤c) (hd : |u|^p≤d)
    (hL₀ : 2*L≤a+(l-(l+u)/2)*du+(b+(l-(l+u)/2)*eu)/r-(1+1/r)*c)
    (hL₁ : 2*L≤a+(u-(l+u)/2)*dl+(b+(u-(l+u)/2)*el)/r-(1+1/r)*d) :
    L≤joint p r x := by
  let m := (l+u)/2
  let D := p*signedPower (p-1) (m+1)
  let E := p*signedPower (p-1) (m-r)
  let F (z : ℝ) := |m+1|^p+(z-m)*D+(|m-r|^p+(z-m)*E)/r
  have hR : 0≤1+1/r := by positivity
  have left : 2*L≤F l-(1+1/r)*c := by
    have neg : l-m≤0 := by dsimp [m]; linarith only [hl]
    have a0 := add_le_add ha (mul_le_mul_of_nonpos_left hDu neg)
    have b0 := add_le_add hb (mul_le_mul_of_nonpos_left hEu neg)
    have rise := add_le_add a0 (div_le_div_of_nonneg_right b0 hr.le)
    exact hL₀.trans (sub_le_sub_right rise _)
  have right : 2*L≤F u-(1+1/r)*d := by
    have pos : 0≤u-m := by dsimp [m]; linarith only [hl]
    have a0 := add_le_add ha (mul_le_mul_of_nonneg_left hDl pos)
    have b0 := add_le_add hb (mul_le_mul_of_nonneg_left hEl pos)
    have rise := add_le_add a0 (div_le_div_of_nonneg_right b0 hr.le)
    exact hL₁.trans (sub_le_sub_right rise _)
  let t := (x-l)/(u-l)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hl.le)
  have hU : t≤1 := (div_le_one (sub_pos.mpr hl)).2 (sub_le_sub_right hx.2 l)
  have repr : (1-t)*l+t*u=x := by
    dsimp [t]
    field_simp [show u-l≠0 by linarith only [hl]] <;> ring
  have hN : |x|^p≤(1-t)*c+t*d := by
    have H := (convex_abs hp).2 (mem_univ l) (mem_univ u) (sub_nonneg.mpr hU) ht (by ring : 1-t+t=1)
    simp only [smul_eq_mul,repr] at H
    exact H.trans (add_le_add (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hU)) (mul_le_mul_of_nonneg_left hd ht))
  have fline : F x=(1-t)*F l+t*F u := by
    rw [←repr]
    dsimp [F]
    ring
  have from_left := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hU)
  have from_right := mul_le_mul_of_nonneg_left right ht
  have join : 2*L≤F x-(1+1/r)*|x|^p := by
    rw [fline]
    nlinarith only [from_left,from_right,mul_le_mul_of_nonneg_left hN hR]
  have A := divergence_nonneg (p:=p) (b:=m+1) (h:=x-m) hp
  have B := divergence_nonneg (p:=p) (b:=m-r) (h:=x-m) hp
  unfold divergence at A B
  rw [show m+1+(x-m)=x+1 by ring] at A
  rw [show m-r+(x-m)=x-r by ring] at B
  have linA : |m+1|^p+(x-m)*D≤|x+1|^p := by dsimp [D]; nlinarith only [A]
  have linB : |m-r|^p+(x-m)*E≤|x-r|^p := by dsimp [E]; nlinarith only [B]
  have root := add_le_add linA (div_le_div_of_nonneg_right linB hr.le)
  change F x≤_ at root
  unfold joint
  linarith only [join,root]

private def qLo (Z : Params) : ℚ := Z.pLowNum/Z.pLowDen
private def qHi (Z : Params) : ℚ := Z.pHighNum/Z.pHighDen

private def lowSlope (Z : Params) (x : ℚ) (d : PowerBounds) : ℚ :=
  if 0≤x then qLo Z*d.lower else -qHi Z*d.upper

private def highSlope (Z : Params) (x : ℚ) (d : PowerBounds) : ℚ :=
  if 0≤x then qHi Z*d.upper else -qLo Z*d.lower

structure CellData where
  first : PowerBounds
  second : PowerBounds
  slopeFirst : PowerBounds
  slopeSecond : PowerBounds
  leftAbsolute : PowerBounds
  rightAbsolute : PowerBounds

def CellData.Valid (Z : Params) (lo hi : ℚ) (X : CellData) : Prop :=
  let m := (lo+hi)/2
  let x := m+1
  let y := m-Z.ratio
  let r := Z.ratio
  lo<hi ∧ |lo|≤1 ∧ |hi|≤1 ∧
  X.first.valid |x| Z.pLowNum Z.pLowDen ∧ X.first.valid |x| Z.pHighNum Z.pHighDen ∧
  X.second.valid |y| Z.pLowNum Z.pLowDen ∧ X.second.valid |y| Z.pHighNum Z.pHighDen ∧
  X.slopeFirst.valid |x| (Z.pLowNum-Z.pLowDen) Z.pLowDen ∧ X.slopeFirst.valid |x| (Z.pHighNum-Z.pHighDen) Z.pHighDen ∧
  X.slopeSecond.valid |y| (Z.pLowNum-Z.pLowDen) Z.pLowDen ∧ X.slopeSecond.valid |y| (Z.pHighNum-Z.pHighDen) Z.pHighDen ∧
  X.leftAbsolute.valid |lo| Z.pLowNum Z.pLowDen ∧ X.rightAbsolute.valid |hi| Z.pLowNum Z.pLowDen ∧
  (2*Z.level≤X.first.lower+(lo-m)*highSlope Z x X.slopeFirst+
    (X.second.lower+(lo-m)*highSlope Z y X.slopeSecond)/r-(1+1/r)*X.leftAbsolute.upper) ∧
  (2*Z.level≤X.first.lower+(hi-m)*lowSlope Z x X.slopeFirst+
    (X.second.lower+(hi-m)*lowSlope Z y X.slopeSecond)/r-(1+1/r)*X.rightAbsolute.upper)

instance (Z : Params) (lo hi : ℚ) (X : CellData) : Decidable (CellData.Valid Z lo hi X) := by
  unfold CellData.Valid PowerBounds.valid
  infer_instance

private theorem power_between {a b p x lo hi : ℝ} (ha : 0≤a) (hp₀ : a≤p) (hp₁ : p≤b)
    (hx : 0≤x) (L : lo≤x^a ∧ x^a≤hi) (U : lo≤x^b ∧ x^b≤hi) : lo≤x^p ∧ x^p≤hi := by
  by_cases h : x≤1
  · exact ⟨U.1.trans (Real.rpow_le_rpow_of_exponent_ge' hx h (ha.trans hp₀) hp₁),
      (Real.rpow_le_rpow_of_exponent_ge' hx h ha hp₀).trans L.2⟩
  · exact ⟨L.1.trans (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₀),
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp₁).trans U.2⟩

private theorem pLow_shift {Z : Params} (h : 0<Z.pLowDen) (n : Z.pLowDen≤Z.pLowNum) :
    ((Z.pLowNum-Z.pLowDen:ℕ):ℝ)/Z.pLowDen=Z.pLo-1 := by
  have hd : (Z.pLowDen:ℝ)≠0 := by exact_mod_cast h.ne'
  rw [Nat.cast_sub n,sub_div,div_self hd]
  rfl

private theorem pHigh_shift {Z : Params} (h : 0<Z.pHighDen) (n : Z.pHighDen≤Z.pHighNum) :
    ((Z.pHighNum-Z.pHighDen:ℕ):ℝ)/Z.pHighDen=Z.pHi-1 := by
  have hd : (Z.pHighDen:ℝ)≠0 := by exact_mod_cast h.ne'
  rw [Nat.cast_sub n,sub_div,div_self hd]
  rfl

private theorem slope_sound {Z : Params} {x : ℚ} {d : PowerBounds} {p : ℝ}
    (hp : 2<Z.pLo) (hPL : Z.pLo≤p) (hPU : p≤Z.pHi)
    (H : (d.lower:ℝ)≤|(x:ℝ)|^(p-1) ∧ |(x:ℝ)|^(p-1)≤(d.upper:ℝ)) (hL0 : 0≤d.lower) :
    (lowSlope Z x d:ℝ)≤p*signedPower (p-1) x ∧ p*signedPower (p-1) x≤(highSlope Z x d:ℝ) := by
  have hR : 0<Z.pLo := by linarith only [hp]
  have hL : 0≤(d.lower:ℝ) := by exact_mod_cast hL0
  have low := mul_le_mul hPL H.1 hL (hR.le.trans hPL)
  have up := mul_le_mul hPU H.2 (Real.rpow_nonneg (abs_nonneg _) _) (hR.le.trans (hPL.trans hPU))
  unfold lowSlope highSlope
  by_cases hx : 0≤x
  · have hs : (0:ℝ)≤x := by exact_mod_cast hx
    rw [if_pos hx,if_pos hx,Rat.cast_mul,Rat.cast_mul]
    have identity : signedPower (p-1) x=|(x:ℝ)|^(p-1) := by simp [signedPower,hs,abs_of_nonneg hs]
    rw [identity]
    simpa only [qLo,qHi,Params.pLo,Params.pHi,Rat.cast_div,Rat.cast_natCast] using And.intro low up
  · have hs : (x:ℝ)<0 := by exact_mod_cast lt_of_not_ge hx
    rw [if_neg hx,if_neg hx,Rat.cast_mul,Rat.cast_mul,Rat.cast_neg,Rat.cast_neg]
    have identity : signedPower (p-1) x=-|(x:ℝ)|^(p-1) := by simp [signedPower,hs.not_ge,abs_of_neg hs]
    rw [identity,mul_neg]
    simpa only [qLo,qHi,Params.pLo,Params.pHi,Rat.cast_div,Rat.cast_natCast,neg_mul] using
      And.intro (neg_le_neg up) (neg_le_neg low)

theorem CellData.sound {Z : Params} {lo hi : ℚ} {X : CellData} (h : X.Valid Z lo hi)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (hh : 2<Z.pLo)
    (hn₀ : Z.pLowDen≤Z.pLowNum) (hn₁ : Z.pHighDen≤Z.pHighNum)
    {p x : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  obtain ⟨width,unitL,unitU,a0,a1,b0,b1,n0,n1,m0,m1,c1,d1,endL,endU⟩ := h
  let s := (lo+hi)/2
  let a := s+1
  let b := s-Z.ratio
  have hp : 2<p := hh.trans_le hp₀
  have h0 : 0≤Z.pLo := by linarith only [hh]
  have ht : (0:ℝ)<Z.ratio := by exact_mod_cast hr
  have valA := power_between h0 hp₀ hp₁ (abs_nonneg (a:ℝ))
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ a0))
    (by simpa only [Params.pHi,Rat.cast_abs] using (PowerBounds.sound hD₁ a1))
  have valB := power_between h0 hp₀ hp₁ (abs_nonneg (b:ℝ))
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ b0))
    (by simpa only [Params.pHi,Rat.cast_abs] using (PowerBounds.sound hD₁ b1))
  have h0' : 0≤Z.pLo-1 := by linarith only [hh]
  have slA := power_between h0' (sub_le_sub_right hp₀ 1) (sub_le_sub_right hp₁ 1) (abs_nonneg (a:ℝ))
    (by simpa only [pLow_shift hD₀ hn₀,Rat.cast_abs] using (PowerBounds.sound hD₀ n0))
    (by simpa only [pHigh_shift hD₁ hn₁,Rat.cast_abs] using (PowerBounds.sound hD₁ n1))
  have slB := power_between h0' (sub_le_sub_right hp₀ 1) (sub_le_sub_right hp₁ 1) (abs_nonneg (b:ℝ))
    (by simpa only [pLow_shift hD₀ hn₀,Rat.cast_abs] using (PowerBounds.sound hD₀ m0))
    (by simpa only [pHigh_shift hD₁ hn₁,Rat.cast_abs] using (PowerBounds.sound hD₁ m1))
  have slopeA := slope_sound hh hp₀ hp₁ slA n0.2.1
  have slopeB := slope_sound hh hp₀ hp₁ slB m0.2.1
  have ul : |(lo:ℝ)|≤1 := by exact_mod_cast unitL
  have uu : |(hi:ℝ)|≤1 := by exact_mod_cast unitU
  have cl := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) ul h0 hp₀).trans
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ c1).2)
  have cu := (Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) uu h0 hp₀).trans
    (by simpa only [Params.pLo,Rat.cast_abs] using (PowerBounds.sound hD₀ d1).2)
  have eL : (2:ℝ)*(Z.level:ℝ)≤(X.first.lower:ℝ)+((lo:ℝ)-(s:ℝ))*(highSlope Z a X.slopeFirst:ℝ)+
      ((X.second.lower:ℝ)+((lo:ℝ)-(s:ℝ))*(highSlope Z b X.slopeSecond:ℝ))/(Z.ratio:ℝ)-
      (1+1/(Z.ratio:ℝ))*(X.leftAbsolute.upper:ℝ) := by exact_mod_cast endL
  have eU : (2:ℝ)*(Z.level:ℝ)≤(X.first.lower:ℝ)+((hi:ℝ)-(s:ℝ))*(lowSlope Z a X.slopeFirst:ℝ)+
      ((X.second.lower:ℝ)+((hi:ℝ)-(s:ℝ))*(lowSlope Z b X.slopeSecond:ℝ))/(Z.ratio:ℝ)-
      (1+1/(Z.ratio:ℝ))*(X.rightAbsolute.upper:ℝ) := by exact_mod_cast endU
  dsimp only [a,b,s] at valA valB slopeA slopeB eL eU
  push_cast at valA valB slopeA slopeB eL eU
  exact bound hp ht (by exact_mod_cast width) hx valA.1 valB.1 slopeA.1 slopeA.2 slopeB.1 slopeB.2 cl cu eL eU

inductive Cover where
  | cell (a b c : ℚ)
  | tangent (x : CellData)
  | split (mid : ℚ) (lower upper : Cover)

def Cover.check (Z : Params) (lo hi : ℚ) : Cover→Bool
  | .cell a b c => decide (Cell.Valid Z lo hi a b c)
  | .tangent x => decide (x.Valid Z lo hi)
  | .split mid L R => L.check Z lo mid && R.check Z mid hi

theorem Cover.sound {Z : Params} {lo hi : ℚ} {tree : Cover} (h : tree.check Z lo hi=true)
    (hD₀ : 0<Z.pLowDen) (hD₁ : 0<Z.pHighDen) (hr : 0<Z.ratio) (hh : 2<Z.pLo)
    (hn₀ : Z.pLowDen≤Z.pLowNum) (hn₁ : Z.pHighDen≤Z.pHighNum)
    {x p : ℝ} (hp₀ : Z.pLo≤p) (hp₁ : p≤Z.pHi) (hx : x∈Icc (lo:ℝ) (hi:ℝ)) :
    (Z.level:ℝ)≤joint p Z.ratio x := by
  induction tree generalizing lo hi with
  | cell a b c => exact Cell.sound (of_decide_eq_true h) hD₀ hD₁ hr hp₀ hp₁ hx
  | tangent z => exact CellData.sound (of_decide_eq_true h) hD₀ hD₁ hr hh hn₀ hn₁ hp₀ hp₁ hx
  | split mid L R ihL ihR =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    by_cases lower : x≤(mid:ℝ)
    · exact ihL l ⟨hx.1,lower⟩
    · exact ihR r ⟨le_of_not_ge lower,hx.2⟩


end HlawkaDualTwoLightJointTangent

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(2773923680169/10000000000000:ℝ),(133817885833/5000000000000:ℝ),(2506287908503/10000000000000:ℝ),(1941852904971/2000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(9691376800533/10000000000000:ℚ),(4845688400267/5000000000000:ℚ)⟩) (x:=(1091500000000000/1105272967649823:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4854632262427/5000000000000:ℚ),(1941852904971/2000000000000:ℚ)⟩) (x:=(1091500000000000/1105272967649823:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(2773923680169/10000000000000:ℚ),(277392368017/1000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num <;> exact lb)


end HlawkaDualTwoLightRatio118Head49V2P0R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (1/16:ℚ),(33/100:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5876085983/5000000000000:ℚ),(826798331/625000000000:ℚ)⟩,⟨(9134891412603/10000000000000:ℚ),(914940397401/1000000000000:ℚ)⟩,⟨(125356500973/10000000000000:ℚ),(70553457577/5000000000000:ℚ)⟩,⟨(9429565329139/10000000000000:ℚ),(9444546037687/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩⟩) (.tangent ⟨⟨(67275002467/2500000000000:ℚ),(286720725659/10000000000000:ℚ)⟩,⟨(77316397913/156250000000:ℚ),(2504852108387/5000000000000:ℚ)⟩,⟨(59800002193/625000000000:ℚ),(1019451469007/10000000000000:ℚ)⟩,⟨(6333759317033/10000000000000:ℚ),(6412421397471/10000000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(213655368943/2500000000000:ℚ),(446153821057/5000000000000:ℚ)⟩,⟨(702685633579/2500000000000:ℚ),(2874027184439/10000000000000:ℚ)⟩,⟨(2025769424053/10000000000000:ℚ),(1057549798061/5000000000000:ℚ)⟩,⟨(1096875135343/2500000000000:ℚ),(897257267337/2000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(1701519930727/10000000000000:ℚ),(212689991341/1250000000000:ℚ)⟩⟩) (.split (-31/64:ℚ) (.tangent ⟨⟨(2072011581/15625000000:ℚ),(686966608569/5000000000000:ℚ)⟩,⟨(1009001338101/5000000000000:ℚ),(415093649319/2000000000000:ℚ)⟩,⟨(1347136418377/5000000000000:ℚ),(2791483361803/10000000000000:ℚ)⟩,⟨(1769207825711/5000000000000:ℚ),(3639177199509/10000000000000:ℚ)⟩,⟨(1701519930727/10000000000000:ℚ),(212689991341/1250000000000:ℚ)⟩,⟨(164217270221/1250000000000:ℚ),(1313738161769/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(107411680771/625000000000:ℚ),(1772513448837/10000000000000:ℚ)⟩,⟨(3086702781/19531250000:ℚ),(5101190641/31250000000:ℚ)⟩,⟨(1594051610283/5000000000000:ℚ),(822035222649/2500000000000:ℚ)⟩,⟨(3019256021727/10000000000000:ℚ),(1559289318323/5000000000000:ℚ)⟩,⟨(164217270221/1250000000000:ℚ),(1313738161769/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩))) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(544899232059/2500000000000:ℚ),(2238636716583/10000000000000:ℚ)⟩,⟨(24191990983/200000000000:ℚ),(251053117501/2000000000000:ℚ)⟩,⟨(3719845424191/10000000000000:ℚ),(3820606662967/10000000000000:ℚ)⟩,⟨(507635220627/2000000000000:ℚ),(1316999960661/5000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(719329874103/10000000000000:ℚ),(89916234263/1250000000000:ℚ)⟩⟩) (.split (-47/128:ℚ) (.tangent ⟨⟨(2573344339983/10000000000000:ℚ),(2635360578767/10000000000000:ℚ)⟩,⟨(243069054391/2500000000000:ℚ),(1012856078707/10000000000000:ℚ)⟩,⟨(129476444779/312500000000:ℚ),(4243096277763/10000000000000:ℚ)⟩,⟨(220267886457/1000000000000:ℚ),(1147306000659/5000000000000:ℚ)⟩,⟨(719329874103/10000000000000:ℚ),(89916234263/1250000000000:ℚ)⟩,⟨(604903485853/10000000000000:ℚ),(302451742927/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2859863730001/10000000000000:ℚ),(292336565873/1000000000000:ℚ)⟩,⟨(832261615769/10000000000000:ℚ),(86936604657/1000000000000:ℚ)⟩,⟨(887424381673/2000000000000:ℚ),(2267823056469/5000000000000:ℚ)⟩,⟨(995602680547/5000000000000:ℚ),(2079978578709/10000000000000:ℚ)⟩,⟨(604903485853/10000000000000:ℚ),(302451742927/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩))) (.split (-19/64:ℚ) (.split (-41/128:ℚ) (.tangent ⟨⟨(3166321526161/10000000000000:ℚ),(3230853056869/10000000000000:ℚ)⟩,⟨(2206388757/31250000000:ℚ),(92456608107/1250000000000:ℚ)⟩,⟨(948044807833/2000000000000:ℚ),(241841632327/500000000000:ℚ)⟩,⟨(894788945413/5000000000000:ℚ),(93738184853/500000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(103168446843/2500000000000:ℚ),(412673787373/10000000000000:ℚ)⟩⟩) (.split (-79/256:ℚ) (.tangent ⟨⟨(3409619319349/10000000000000:ℚ),(3474593760007/10000000000000:ℚ)⟩,⟨(620038906811/10000000000000:ℚ),(651035355853/10000000000000:ℚ)⟩,⟨(2486787879639/5000000000000:ℚ),(5068353290951/10000000000000:ℚ)⟩,⟨(1644870053303/10000000000000:ℚ),(215887371889/1250000000000:ℚ)⟩,⟨(103168446843/2500000000000:ℚ),(412673787373/10000000000000:ℚ)⟩,⟨(371778227677/10000000000000:ℚ),(185889113839/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(223648013229/625000000000:ℚ),(728693859809/2000000000000:ℚ)⟩,⟨(141667163531/2500000000000:ℚ),(595937352961/10000000000000:ℚ)⟩,⟨(5132001468829/10000000000000:ℚ),(1306341933551/2500000000000:ℚ)⟩,⟨(1551520593111/10000000000000:ℚ),(815828675711/5000000000000:ℚ)⟩,⟨(371778227677/10000000000000:ℚ),(185889113839/5000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩⟩))) (.split (-35/128:ℚ) (.split (-73/256:ℚ) (.tangent ⟨⟨(1876223178749/5000000000000:ℚ),(190876588223/500000000000:ℚ)⟩,⟨(258187108589/5000000000000:ℚ),(543931385557/10000000000000:ℚ)⟩,⟨(41349271157/78125000000:ℚ),(5384507612681/10000000000000:ℚ)⟩,⟨(730341434241/5000000000000:ℚ),(769317318799/5000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(298010870089/10000000000000:ℚ),(29801087009/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(245745612139/625000000000:ℚ),(3996850780657/10000000000000:ℚ)⟩,⟨(469071503491/10000000000000:ℚ),(123734456279/2500000000000:ℚ)⟩,⟨(5455685784939/10000000000000:ℚ),(1386441463209/2500000000000:ℚ)⟩,⟨(686184599393/5000000000000:ℚ),(36201166637/250000000000:ℚ)⟩,⟨(298010870089/10000000000000:ℚ),(29801087009/1000000000000:ℚ)⟩,⟨(264973601799/10000000000000:ℚ),(1324868009/50000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(2105727869471/5000000000000:ℚ),(267239817289/625000000000:ℚ)⟩,⟨(201770962857/5000000000000:ℚ),(53365031337/1250000000000:ℚ)⟩,⟨(285220282849/500000000000:ℚ),(5791610008549/10000000000000:ℚ)⟩,⟨(124465943353/1000000000000:ℚ),(658383037217/5000000000000:ℚ)⟩,⟨(264973601799/10000000000000:ℚ),(1324868009/50000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.split (-29/128:ℚ) (.tangent ⟨⟨(4603781901137/10000000000000:ℚ),(145839454303/312500000000:ℚ)⟩,⟨(325847704301/10000000000000:ℚ),(86505184409/2500000000000:ℚ)⟩,⟨(1510984829091/2500000000000:ℚ),(6126752870001/10000000000000:ℚ)⟩,⟨(1083337822093/10000000000000:ℚ),(575203304121/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(156504373763/10000000000000:ℚ),(39126093441/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5019088603813/10000000000000:ℚ),(1016031221577/2000000000000:ℚ)⟩,⟨(4040381917/156250000000:ℚ),(68927334193/2500000000000:ℚ)⟩,⟨(6392471057593/10000000000000:ℚ),(404390535951/625000000000:ℚ)⟩,⟨(932360807439/10000000000000:ℚ),(31065840763/312500000000:ℚ)⟩,⟨(156504373763/10000000000000:ℚ),(39126093441/2500000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(710806027463/1250000000000:ℚ),(2871521859601/5000000000000:ℚ)⟩,⟨(175724539517/10000000000000:ℚ),(94318054083/5000000000000:ℚ)⟩,⟨(1733012790767/2500000000000:ℚ),(350052188599/500000000000:ℚ)⟩,⟨(362786146101/5000000000000:ℚ),(15577691513/200000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(2644942397/400000000000:ℚ),(72209708413/10000000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(384718894111/10000000000000:ℚ),(210064606291/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.cell (4159950300439/5000000000000:ℚ) (0:ℚ) (2960383919/1000000000000:ℚ))) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(38473262917/500000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(33/100:ℝ),(133817885833/5000000000000:ℝ),(1516182114167/5000000000000:ℝ),(6201253654401/10000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(752349224207/1250000000000:ℚ),(6018793793657/10000000000000:ℚ)⟩) (x:=(545750000000000/668636312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1937891767/3125000000:ℚ),(6201253654401/10000000000000:ℚ)⟩) (x:=(545750000000000/668636312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (1/8:ℚ),(89/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5876085983/5000000000000:ℚ),(826798331/625000000000:ℚ)⟩,⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(125356500973/10000000000000:ℚ),(70553457577/5000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩⟩) (.tangent ⟨⟨(67275002467/2500000000000:ℚ),(286720725659/10000000000000:ℚ)⟩,⟨(6161824003177/10000000000000:ℚ),(3107195681903/5000000000000:ℚ)⟩,⟨(59800002193/625000000000:ℚ),(1019451469007/10000000000000:ℚ)⟩,⟨(1825725630571/2500000000000:ℚ),(294608183173/400000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(213655368943/2500000000000:ℚ),(446153821057/5000000000000:ℚ)⟩,⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(2025769424053/10000000000000:ℚ),(1057549798061/5000000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(1701519930727/10000000000000:ℚ),(212689991341/1250000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1514090389381/10000000000000:ℚ),(1565074820841/10000000000000:ℚ)⟩,⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(146820886243/500000000000:ℚ),(3035296622237/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(1701519930727/10000000000000:ℚ),(212689991341/1250000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1514090389381/10000000000000:ℚ),(1565074820841/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(146820886243/500000000000:ℚ),(3035296622237/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3327219529197/10000000000000:ℚ),(848019816569/2500000000000:ℚ)⟩,⟨(498499732391/5000000000000:ℚ),(103815375913/1000000000000:ℚ)⟩,⟨(489521953721/1000000000000:ℚ),(4990645357279/10000000000000:ℚ)⟩,⟨(223887599109/1000000000000:ℚ),(29141158151/125000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4023722206763/10000000000000:ℚ),(817700637993/2000000000000:ℚ)⟩,⟨(45384400779/625000000000:ℚ),(190085323709/2500000000000:ℚ)⟩,⟨(173063320721/312500000000:ℚ),(5627187186189/10000000000000:ℚ)⟩,⟨(455623788213/2500000000000:ℚ),(1908307563509/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5235547161271/10000000000000:ℚ),(529532434013/1000000000000:ℚ)⟩,⟨(417553438251/10000000000000:ℚ),(22073952437/500000000000:ℚ)⟩,⟨(3285049199229/5000000000000:ℚ),(3322556448709/5000000000000:ℚ)⟩,⟨(254508762363/2000000000000:ℚ),(84091247379/625000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(16004686163/1000000000000:ℚ),(172088400583/10000000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(682866609623/10000000000000:ℚ),(183560960621/2500000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.cell (4159950300439/5000000000000:ℚ) (0:ℚ) (2960383919/1000000000000:ℚ))) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(1/8:ℝ),(5/32:ℝ),(1:ℝ),(89/250:ℝ),(133817885833/5000000000000:ℝ),(1646182114167/5000000000000:ℝ),(2554977763407/5000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2449983698721/5000000000000:ℚ),(4899967397443/10000000000000:ℚ)⟩) (x:=(14750000000000/19620711144531:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5109955526813/10000000000000:ℚ),(2554977763407/5000000000000:ℚ)⟩) (x:=(14750000000000/19620711144531:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (5/32:ℚ),(189/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5876085983/5000000000000:ℚ),(826798331/625000000000:ℚ)⟩,⟨(11850073073237/10000000000000:ℚ),(2971511969899/2500000000000:ℚ)⟩,⟨(125356500973/10000000000000:ℚ),(70553457577/5000000000000:ℚ)⟩,⟨(5576504975641/5000000000000:ℚ),(11186868592561/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩⟩) (.tangent ⟨⟨(67275002467/2500000000000:ℚ),(286720725659/10000000000000:ℚ)⟩,⟨(54678039967/80000000000:ℚ),(6880540388119/10000000000000:ℚ)⟩,⟨(59800002193/625000000000:ℚ),(1019451469007/10000000000000:ℚ)⟩,⟨(1562229713343/2000000000000:ℚ),(3931737364639/5000000000000:ℚ)⟩,⟨(223648209879/400000000000:ℚ),(2730080687/4882812500:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(3437377280323/10000000000000:ℚ),(3502382441713/10000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(4999821498653/10000000000000:ℚ),(2547187230337/5000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1790527520567/10000000000000:ℚ),(1845383346439/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(3274107466181/10000000000000:ℚ),(3374415262059/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3327219529197/10000000000000:ℚ),(848019816569/2500000000000:ℚ)⟩,⟨(24191990983/200000000000:ℚ),(251053117501/2000000000000:ℚ)⟩,⟨(489521953721/1000000000000:ℚ),(4990645357279/10000000000000:ℚ)⟩,⟨(507635220627/2000000000000:ℚ),(1316999960661/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4023722206763/10000000000000:ℚ),(817700637993/2000000000000:ℚ)⟩,⟨(900503181563/10000000000000:ℚ),(46967519019/500000000000:ℚ)⟩,⟨(173063320721/312500000000:ℚ),(5627187186189/10000000000000:ℚ)⟩,⟨(83828659811/400000000000:ℚ),(2186124521611/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2404262570741/5000000000000:ℚ),(2435345787979/5000000000000:ℚ)⟩,⟨(323951816057/5000000000000:ℚ),(84971076833/1250000000000:ℚ)⟩,⟨(6217083011209/10000000000000:ℚ),(314872990769/500000000000:ℚ)⟩,⟨(21156036967/125000000000:ℚ),(1775722095449/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(710806027463/1250000000000:ℚ),(2871521859601/5000000000000:ℚ)⟩,⟨(111628912437/2500000000000:ℚ),(471545669283/10000000000000:ℚ)⟩,⟨(1733012790767/2500000000000:ℚ),(350052188599/500000000000:ℚ)⟩,⟨(83072679023/625000000000:ℚ),(1403670829493/10000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(114323761279/5000000000000:ℚ),(122158321589/5000000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(860790673159/10000000000000:ℚ),(57486268983/625000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.cell (4159950300439/5000000000000:ℚ) (12831061/250000000000:ℚ) (2960383919/1000000000000:ℚ))) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(50394956439/10000000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(64505544243/2000000000000:ℚ),(88474080039/2500000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(5/32:ℝ),(3/16:ℝ),(1:ℝ),(189/500:ℝ),(133817885833/5000000000000:ℝ),(1756182114167/5000000000000:ℝ),(2194264996907/5000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(4168348416667/10000000000000:ℚ),(1042087104167/2500000000000:ℚ)⟩) (x:=(545750000000000/774476312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(4388529993813/10000000000000:ℚ),(2194264996907/5000000000000:ℚ)⟩) (x:=(545750000000000/774476312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (3/16:ℚ),(199/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(3901637299471/10000000000000:ℚ),(3966596291909/10000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(2714182469197/5000000000000:ℚ),(1379685666751/2500000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1048894944219/5000000000000:ℚ),(431212057359/2000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(3628609536759/10000000000000:ℚ),(1864700788579/5000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3327219529197/10000000000000:ℚ),(848019816569/2500000000000:ℚ)⟩,⟨(90601350287/625000000000:ℚ),(1499579461391/10000000000000:ℚ)⟩,⟨(489521953721/1000000000000:ℚ),(4990645357279/10000000000000:ℚ)⟩,⟨(178414966719/625000000000:ℚ),(738254504069/2500000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4023722206763/10000000000000:ℚ),(817700637993/2000000000000:ℚ)⟩,⟨(1099967414247/10000000000000:ℚ),(571699380911/5000000000000:ℚ)⟩,⟨(173063320721/312500000000:ℚ),(5627187186189/10000000000000:ℚ)⟩,⟨(596592495863/2500000000000:ℚ),(155037120247/625000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2404262570741/5000000000000:ℚ),(2435345787979/5000000000000:ℚ)⟩,⟨(202571257251/2500000000000:ℚ),(846807156919/10000000000000:ℚ)⟩,⟨(6217083011209/10000000000000:ℚ),(314872990769/500000000000:ℚ)⟩,⟨(195691478703/1000000000000:ℚ),(1022559585713/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(710806027463/1250000000000:ℚ),(2871521859601/5000000000000:ℚ)⟩,⟨(8989809889/156250000000:ℚ),(302451742927/5000000000000:ℚ)⟩,⟨(1733012790767/2500000000000:ℚ),(350052188599/500000000000:ℚ)⟩,⟨(783452368199/5000000000000:ℚ),(164739672743/1000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(39241432233/1250000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(211490666351/2000000000000:ℚ),(140456726199/1250000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.cell (4159950300439/5000000000000:ℚ) (1850239949/5000000000000:ℚ) (2960383919/1000000000000:ℚ))) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(213443790117/10000000000000:ℚ),(118415356759/5000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(3/16:ℝ),(7/32:ℝ),(1:ℝ),(199/500:ℝ),(133817885833/5000000000000:ℝ),(1856182114167/5000000000000:ℝ),(3852373645583/10000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1814706658281/5000000000000:ℚ),(3629413316563/10000000000000:ℚ)⟩) (x:=(545750000000000/818576312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1926186822791/5000000000000:ℚ),(3852373645583/10000000000000:ℚ)⟩) (x:=(545750000000000/818576312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R4

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (7/32:ℚ),(83/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(220239191963/500000000000:ℚ),(178744023177/400000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(5873045119013/10000000000000:ℚ),(59581341059/100000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(3327219529197/10000000000000:ℚ),(848019816569/2500000000000:ℚ)⟩,⟨(107411680771/625000000000:ℚ),(1772513448837/10000000000000:ℚ)⟩,⟨(489521953721/1000000000000:ℚ),(4990645357279/10000000000000:ℚ)⟩,⟨(1594051610283/5000000000000:ℚ),(822035222649/2500000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4023722206763/10000000000000:ℚ),(817700637993/2000000000000:ℚ)⟩,⟨(2072011581/15625000000:ℚ),(686966608569/5000000000000:ℚ)⟩,⟨(173063320721/312500000000:ℚ),(5627187186189/10000000000000:ℚ)⟩,⟨(1347136418377/5000000000000:ℚ),(2791483361803/10000000000000:ℚ)⟩,⟨(166792362361/5000000000000:ℚ),(333584724723/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5235547161271/10000000000000:ℚ),(529532434013/1000000000000:ℚ)⟩,⟨(213655368943/2500000000000:ℚ),(446153821057/5000000000000:ℚ)⟩,⟨(3285049199229/5000000000000:ℚ),(3322556448709/5000000000000:ℚ)⟩,⟨(2025769424053/10000000000000:ℚ),(1057549798061/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(417553438251/10000000000000:ℚ),(22073952437/500000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(254508762363/2000000000000:ℚ),(84091247379/625000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(5876085983/5000000000000:ℚ),(826798331/625000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(125356500973/10000000000000:ℚ),(70553457577/5000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(7/32:ℝ),(1/4:ℝ),(1:ℝ),(83/200:ℝ),(133817885833/5000000000000:ℝ),(1941182114167/5000000000000:ℝ),(43339493719/125000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(405631989399/1250000000000:ℚ),(3245055915193/10000000000000:ℚ)⟩) (x:=(545750000000000/856061312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3467159497519/10000000000000:ℚ),(43339493719/125000000000:ℚ)⟩) (x:=(545750000000000/856061312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (1/4:ℚ),(431/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(11850073073237/10000000000000:ℚ),(2971511969899/2500000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(5576504975641/5000000000000:ℚ),(11186868592561/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(77316397913/156250000000:ℚ),(2504852108387/5000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(6333759317033/10000000000000:ℚ),(6412421397471/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(702685633579/2500000000000:ℚ),(2874027184439/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(1096875135343/2500000000000:ℚ),(897257267337/2000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(1790527520567/10000000000000:ℚ),(1845383346439/10000000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(3274107466181/10000000000000:ℚ),(3374415262059/10000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5235547161271/10000000000000:ℚ),(529532434013/1000000000000:ℚ)⟩,⟨(6547890159/62500000000:ℚ),(1089959765909/10000000000000:ℚ)⟩,⟨(3285049199229/5000000000000:ℚ),(3322556448709/5000000000000:ℚ)⟩,⟨(578020648519/2500000000000:ℚ),(1202714224451/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(541142204821/10000000000000:ℚ),(71194103679/1250000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(1505787004721/10000000000000:ℚ),(158484265581/1000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(32869415741/2500000000000:ℚ),(141858241759/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(300520372491/5000000000000:ℚ),(324247409733/5000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(59207678379/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(1/4:ℝ),(9/32:ℝ),(1:ℝ),(431/1000:ℝ),(133817885833/5000000000000:ℝ),(2021182114167/5000000000000:ℝ),(1576431850253/5000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(733355038073/2500000000000:ℚ),(2933420152293/10000000000000:ℚ)⟩) (x:=(545750000000000/891341312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(630572740101/2000000000000:ℚ),(1576431850253/5000000000000:ℚ)⟩) (x:=(545750000000000/891341312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R6

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (9/32:ℚ),(89/200:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(1606499511739/1250000000000:ℚ),(2581942009967/2000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(11750396428719/10000000000000:ℚ),(2360632694827/2000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(2730080687/4882812500:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(136208192403/200000000000:ℚ),(3440741690447/5000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(3219379487193/10000000000000:ℚ),(205252174007/625000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(479163458559/1000000000000:ℚ),(4887865725189/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(1048894944219/5000000000000:ℚ),(431212057359/2000000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(3628609536759/10000000000000:ℚ),(1864700788579/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5235547161271/10000000000000:ℚ),(529532434013/1000000000000:ℚ)⟩,⟨(1266974580259/10000000000000:ℚ),(1313738161769/10000000000000:ℚ)⟩,⟨(3285049199229/5000000000000:ℚ),(3322556448709/5000000000000:ℚ)⟩,⟨(130784472801/500000000000:ℚ),(2712233624297/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(171575829629/2500000000000:ℚ),(89916234263/1250000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(1756936495401/10000000000000:ℚ),(920742238853/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(38473262917/500000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(12831061/250000000000:ℚ),(610351563/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(1642375811/1000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(9/32:ℝ),(5/16:ℝ),(1:ℝ),(89/200:ℝ),(133817885833/5000000000000:ℝ),(2091182114167/5000000000000:ℝ),(72753460253/250000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1347033052547/5000000000000:ℚ),(538813221019/2000000000000:ℚ)⟩) (x:=(545750000000000/922211312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2910138410119/10000000000000:ℚ),(72753460253/250000000000:ℚ)⟩) (x:=(545750000000000/922211312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R7

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (5/16:ℚ),(47/100:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(2781359064589/2000000000000:ℚ),(13988936184013/10000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(12361595842617/10000000000000:ℚ),(2486921988269/2000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(6161824003177/10000000000000:ℚ),(3107195681903/5000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(1825725630571/2500000000000:ℚ),(294608183173/400000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(5235547161271/10000000000000:ℚ),(529532434013/1000000000000:ℚ)⟩,⟨(1514090389381/10000000000000:ℚ),(1565074820841/10000000000000:ℚ)⟩,⟨(3285049199229/5000000000000:ℚ),(3322556448709/5000000000000:ℚ)⟩,⟨(146820886243/500000000000:ℚ),(3035296622237/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(449273114429/625000000000:ℚ),(451882669899/625000000000:ℚ)⟩,⟨(213655368943/2500000000000:ℚ),(446153821057/5000000000000:ℚ)⟩,⟨(4035576045397/5000000000000:ℚ),(1623606505181/2000000000000:ℚ)⟩,⟨(2025769424053/10000000000000:ℚ),(1057549798061/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(67275002467/2500000000000:ℚ),(286720725659/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(59800002193/625000000000:ℚ),(1019451469007/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(5/16:ℝ),(3/8:ℝ),(1:ℝ),(47/100:ℝ),(133817885833/5000000000000:ℝ),(2216182114167/5000000000000:ℝ),(2538560694569/10000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(9101947121/39062500000:ℚ),(2330098462977/10000000000000:ℚ)⟩) (x:=(545750000000000/977336312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(317320086821/1250000000000:ℚ),(2538560694569/10000000000000:ℚ)⟩) (x:=(545750000000000/977336312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R8

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (3/8:ℚ),(51/100:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(3235967319019/2000000000000:ℚ),(4079865263077/2500000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(3406281388441/2500000000000:ℚ),(13742704044049/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(7553649964709/10000000000000:ℚ),(7590920705453/10000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(1041882753753/1250000000000:ℚ),(4188094182319/5000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1218684278239/5000000000000:ℚ),(312310787579/1250000000000:ℚ)⟩,⟨(1167846896341/2500000000000:ℚ),(4734183603253/10000000000000:ℚ)⟩,⟨(399978429781/1000000000000:ℚ),(4100080083089/10000000000000:ℚ)⟩,⟨(6101404193129/10000000000000:ℚ),(30917117409/50000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(36647363711/100000000000:ℚ),(372984780899/1000000000000:ℚ)⟩,⟨(3219379487193/10000000000000:ℚ),(205252174007/625000000000:ℚ)⟩,⟨(1303017376391/2500000000000:ℚ),(1326168109863/2500000000000:ℚ)⟩,⟨(479163458559/1000000000000:ℚ),(4887865725189/10000000000000:ℚ)⟩,⟨(50289761867/1000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(2404262570741/5000000000000:ℚ),(2435345787979/5000000000000:ℚ)⟩,⟨(117468157697/500000000000:ℚ),(481965676897/2000000000000:ℚ)⟩,⟨(6217083011209/10000000000000:ℚ),(314872990769/500000000000:ℚ)⟩,⟨(3905434853303/10000000000000:ℚ),(4005948483299/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(710806027463/1250000000000:ℚ),(2871521859601/5000000000000:ℚ)⟩,⟨(74575791551/400000000000:ℚ),(96007567373/500000000000:ℚ)⟩,⟨(1733012790767/2500000000000:ℚ),(350052188599/500000000000:ℚ)⟩,⟨(3361162436101/10000000000000:ℚ),(3461681302463/10000000000000:ℚ)⟩,⟨(115275618033/10000000000000:ℚ),(57637809017/5000000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩⟩)) (.split (-7/64:ℚ) (.tangent ⟨⟨(6662267649839/10000000000000:ℚ),(3354952918643/5000000000000:ℚ)⟩,⟨(90601350287/625000000000:ℚ),(1499579461391/10000000000000:ℚ)⟩,⟨(3841307473781/5000000000000:ℚ),(7737549073627/10000000000000:ℚ)⟩,⟨(178414966719/625000000000:ℚ),(738254504069/2500000000000:ℚ)⟩,⟨(6912037503/1250000000000:ℚ),(2211852001/400000000000:ℚ)⟩,⟨(10184520559/5000000000000:ℚ),(20369041119/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1548143765403/2000000000000:ℚ),(7775574697827/10000000000000:ℚ)⟩,⟨(1099967414247/10000000000000:ℚ),(571699380911/5000000000000:ℚ)⟩,⟨(4234239358367/5000000000000:ℚ),(850661163523/1000000000000:ℚ)⟩,⟨(596592495863/2500000000000:ℚ),(155037120247/625000000000:ℚ)⟩,⟨(10184520559/5000000000000:ℚ),(20369041119/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩))) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(502897618671/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(1386912325173/10000000000000:ℚ),(1462974890679/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(59207678379/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(51/100:ℝ),(133817885833/5000000000000:ℝ),(2416182114167/5000000000000:ℝ),(2071549284331/10000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(375485975061/2000000000000:ℚ),(938714937653/5000000000000:ℚ)⟩) (x:=(545750000000000/1065536312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(207154928433/1000000000000:ℚ),(2071549284331/10000000000000:ℚ)⟩) (x:=(545750000000000/1065536312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R9

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (1/2:ℚ),(141/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3010561835113/10000000000000:ℚ),(307463867651/1000000000000:ℚ)⟩,⟨(6161824003177/10000000000000:ℚ),(3107195681903/5000000000000:ℚ)⟩,⟨(4587522796363/10000000000000:ℚ),(4685163697539/10000000000000:ℚ)⟩,⟨(1825725630571/2500000000000:ℚ),(294608183173/400000000000:ℚ)⟩,⟨(197591635633/2000000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(6161824003177/10000000000000:ℚ),(3107195681903/5000000000000:ℚ)⟩,⟨(3010561835113/10000000000000:ℚ),(307463867651/1000000000000:ℚ)⟩,⟨(1825725630571/2500000000000:ℚ),(294608183173/400000000000:ℚ)⟩,⟨(4587522796363/10000000000000:ℚ),(4685163697539/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5449907067533/5000000000000:ℚ),(2183319462183/2000000000000:ℚ)⟩,⟨(1153938464671/10000000000000:ℚ),(299623308127/2500000000000:ℚ)⟩,⟨(5284758368517/5000000000000:ℚ),(2646447832949/2500000000000:ℚ)⟩,⟨(2461735391299/10000000000000:ℚ),(2556785562683/10000000000000:ℚ)⟩,⟨(1062683793/2500000000000:ℚ),(4250735173/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(1/2:ℝ),(3/4:ℝ),(1:ℝ),(141/250:ℝ),(133817885833/5000000000000:ℝ),(2686182114167/5000000000000:ℝ),(64581235417/400000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1440619386051/10000000000000:ℚ),(360154846513/2500000000000:ℚ)⟩) (x:=(545750000000000/1184606312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(100908180339/625000000000:ℚ),(64581235417/400000000000:ℚ)⟩) (x:=(545750000000000/1184606312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R10

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P0R11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨14,5,57,20,
  (3/4:ℚ),(3/5:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(8473320337/1000000000000:ℚ),(46065264177/5000000000000:ℚ)⟩,⟨(34889606622873/10000000000000:ℚ),(3567689696589/1000000000000:ℚ)⟩,⟨(225955208987/5000000000000:ℚ),(491362817887/10000000000000:ℚ)⟩,⟨(11164674119319/5000000000000:ℚ),(2283321405817/1000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(97010603353/500000000000:ℚ),(499209778461/2500000000000:ℚ)⟩,⟨(3235967319019/2000000000000:ℚ),(4079865263077/2500000000000:ℚ)⟩,⟨(862316474249/2500000000000:ℚ),(3549936202389/10000000000000:ℚ)⟩,⟨(3406281388441/2500000000000:ℚ),(13742704044049/10000000000000:ℚ)⟩,⟨(268203257643/1000000000000:ℚ),(2682032576431/10000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩⟩)) (.split (1/8:ℚ) (.tangent ⟨⟨(4159950300439/5000000000000:ℚ),(8346791669329/10000000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(2730080687/4882812500:ℚ)⟩,⟨(8874560640937/10000000000000:ℚ),(2225811111821/2500000000000:ℚ)⟩,⟨(136208192403/200000000000:ℚ),(3440741690447/5000000000000:ℚ)⟩,⟨(103086555529/5000000000000:ℚ),(206173111059/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(10706513727071/5000000000000:ℚ),(21706161972917/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(493979089083/5000000000000:ℚ)⟩,⟨(4078671896027/2500000000000:ℚ),(8269014084921/5000000000000:ℚ)⟩,⟨(2166752997853/10000000000000:ℚ),(2258190121521/10000000000000:ℚ)⟩,⟨(29603839189/10000000000000:ℚ),(2960383919/1000000000000:ℚ)⟩,⟨(717936471873/5000000000000:ℚ),(1435872943747/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(14/5:ℝ),(57/20:ℝ),(59/500:ℝ),(49/100:ℝ),(3/4:ℝ),(1:ℝ),(1:ℝ),(3/5:ℝ),(133817885833/5000000000000:ℝ),(2866182114167/5000000000000:ℝ),(693007511047/5000000000000:ℝ),(13141365529698026589941273/13690000000000000000000000000:ℝ),(20263796090383/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(53527154333/2000000000000:ℚ),(133817885833/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=9) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(48999136287/400000000000:ℚ),(153122300897/1250000000000:ℚ)⟩) (x:=(545750000000000/1263986312347647:ℚ)) (n:=5) (d:=2) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1386015022093/10000000000000:ℚ),(693007511047/5000000000000:ℚ)⟩) (x:=(545750000000000/1263986312347647:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20263796090383/10000000000000:ℚ),(1266487255649/625000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=9) (d:=14) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5547847360339/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5547847360339/10000000000000:ℚ),(277392368017/500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=17) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P0R11

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(133971682817/500000000000:ℝ),(121013782379/5000000000000:ℝ),(1218703045791/5000000000000:ℝ),(2759660204327/2500000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(11038640817307/10000000000000:ℚ),(2759660204327/2500000000000:ℚ)⟩) (x:=(560500000000000/537448043193831:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2744551665991/2500000000000:ℚ),(2195641332793/2000000000000:ℚ)⟩) (x:=(560500000000000/537448043193831:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(133971682817/500000000000:ℚ),(2679433656341/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num <;> exact lb)


end HlawkaDualTwoLightRatio118Head49V2P1R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨57,20,29,10,
  (1/16:ℚ),(69/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(2610097377/2500000000000:ℚ),(11752171967/10000000000000:ℚ)⟩,⟨(9120401870669/10000000000000:ℚ),(2283722853151/2500000000000:ℚ)⟩,⟨(27841038689/2500000000000:ℚ),(62678250487/5000000000000:ℚ)⟩,⟨(4707304191313/5000000000000:ℚ),(471478266457/500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(5533457816373/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(25256219321/1000000000000:ℚ),(269100009869/10000000000000:ℚ)⟩,⟨(38183973361/78125000000:ℚ),(4948249466433/10000000000000:ℚ)⟩,⟨(448999454597/5000000000000:ℚ),(956800035089/10000000000000:ℚ)⟩,⟨(3128031097733/5000000000000:ℚ),(3166879658517/5000000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(5533457816373/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(818526965791/10000000000000:ℚ),(854621475773/10000000000000:ℚ)⟩,⟨(549770276147/2000000000000:ℚ),(2810742534317/10000000000000:ℚ)⟩,⟨(97010603353/500000000000:ℚ),(1012884712027/5000000000000:ℚ)⟩,⟨(1072722490043/2500000000000:ℚ),(4387500541373/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩,⟨(824274741921/5000000000000:ℚ),(1648549483843/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1464766844811/10000000000000:ℚ),(757045194691/5000000000000:ℚ)⟩,⟨(1737302337803/10000000000000:ℚ),(223815940071/1250000000000:ℚ)⟩,⟨(710189985363/2500000000000:ℚ),(2936417724861/10000000000000:ℚ)⟩,⟨(1588390708849/5000000000000:ℚ),(1637053733091/5000000000000:ℚ)⟩,⟨(824274741921/5000000000000:ℚ),(1648549483843/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(2377745869011/10000000000000:ℚ),(2437368556479/10000000000000:ℚ)⟩,⟨(1007006489607/10000000000000:ℚ),(1047662425441/10000000000000:ℚ)⟩,⟨(390194193889/1000000000000:ℚ),(3999784297811/10000000000000:ℚ)⟩,⟨(1111179574739/5000000000000:ℚ),(2312082594077/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(720152314917/2000000000000:ℚ),(3664736371101/10000000000000:ℚ)⟩,⟨(128537192121/2500000000000:ℚ),(270571102411/5000000000000:ℚ)⟩,⟨(5121083128299/10000000000000:ℚ),(1042413901113/2000000000000:ℚ)⟩,⟨(286134966809/2000000000000:ℚ),(752893502361/5000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(517644478737/1000000000000:ℚ),(654443395159/1250000000000:ℚ)⟩,⟨(8559333313/400000000000:ℚ),(228647522559/10000000000000:ℚ)⟩,⟨(3247965356781/5000000000000:ℚ),(6570098398459/10000000000000:ℚ)⟩,⟨(805584311813/10000000000000:ℚ),(21519766829/250000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(50394956439/10000000000000:ℚ),(1259873911/250000000000:ℚ)⟩⟩) (.cell (1221940261673/2000000000000:ℚ) (24045789323/10000000000000:ℚ) (1259873911/250000000000:ℚ))) (.cell (8293096168059/10000000000000:ℚ) (0:ℚ) (5336094753/2000000000000:ℚ))) (.tangent ⟨⟨(5426540493229/2500000000000:ℚ),(880132374749/400000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(16538028169841/10000000000000:ℚ),(523888318303/312500000000:ℚ)⟩,⟨(717936471873/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩,⟨(346740460021/2500000000000:ℚ),(277392368017/2000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(69/250:ℝ),(121013782379/5000000000000:ℝ),(1258986217621/5000000000000:ℝ),(5112753229599/5000000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(10225506459197/10000000000000:ℚ),(5112753229599/5000000000000:ℚ)⟩) (x:=(560500000000000/555212921970861:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10212845957947/10000000000000:ℚ),(2553211489487/2500000000000:ℚ)⟩) (x:=(560500000000000/555212921970861:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5358867312681/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5358867312681/10000000000000:ℚ),(2679433656341/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=9) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P1R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨57,20,29,10,
  (1/8:ℚ),(44/125:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(2610097377/2500000000000:ℚ),(11752171967/10000000000000:ℚ)⟩,⟨(5458298655457/5000000000000:ℚ),(5466703164473/5000000000000:ℚ)⟩,⟨(27841038689/2500000000000:ℚ),(62678250487/5000000000000:ℚ)⟩,⟨(2117158266359/2000000000000:ℚ),(2650522746411/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(5533457816373/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(25256219321/1000000000000:ℚ),(269100009869/10000000000000:ℚ)⟩,⟨(1221940261673/2000000000000:ℚ),(3080912001589/5000000000000:ℚ)⟩,⟨(448999454597/5000000000000:ℚ),(956800035089/10000000000000:ℚ)⟩,⟨(7241127476581/10000000000000:ℚ),(1460580504457/2000000000000:ℚ)⟩,⟨(1383364454093/2500000000000:ℚ),(5533457816373/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(818526965791/10000000000000:ℚ),(854621475773/10000000000000:ℚ)⟩,⟨(720152314917/2000000000000:ℚ),(3664736371101/10000000000000:ℚ)⟩,⟨(97010603353/500000000000:ℚ),(1012884712027/5000000000000:ℚ)⟩,⟨(5121083128299/10000000000000:ℚ),(1042413901113/2000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩,⟨(824274741921/5000000000000:ℚ),(1648549483843/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1464766844811/10000000000000:ℚ),(757045194691/5000000000000:ℚ)⟩,⟨(2377745869011/10000000000000:ℚ),(2437368556479/10000000000000:ℚ)⟩,⟨(710189985363/2500000000000:ℚ),(2936417724861/10000000000000:ℚ)⟩,⟨(390194193889/1000000000000:ℚ),(3999784297811/10000000000000:ℚ)⟩,⟨(824274741921/5000000000000:ℚ),(1648549483843/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.tangent ⟨⟨(2377745869011/10000000000000:ℚ),(2437368556479/10000000000000:ℚ)⟩,⟨(1464766844811/10000000000000:ℚ),(757045194691/5000000000000:ℚ)⟩,⟨(390194193889/1000000000000:ℚ),(3999784297811/10000000000000:ℚ)⟩,⟨(710189985363/2500000000000:ℚ),(2936417724861/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩⟩) (.split (-19/64:ℚ) (.tangent ⟨⟨(1631799985563/5000000000000:ℚ),(1663609764599/5000000000000:ℚ)⟩,⟨(957476601163/10000000000000:ℚ),(996999464783/10000000000000:ℚ)⟩,⟨(1200404587081/2500000000000:ℚ),(4895219537211/10000000000000:ℚ)⟩,⟨(2150122893841/10000000000000:ℚ),(2238875991091/10000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩,⟨(39241432233/1250000000000:ℚ),(62786291573/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(989991914213/2500000000000:ℚ),(1005930551691/2500000000000:ℚ)⟩,⟨(693497019173/10000000000000:ℚ),(145230082493/2000000000000:ℚ)⟩,⟨(1090055613069/2000000000000:ℚ),(5538026263073/10000000000000:ℚ)⟩,⟨(1740541538317/10000000000000:ℚ),(1822495152853/10000000000000:ℚ)⟩,⟨(39241432233/1250000000000:ℚ),(62786291573/2000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4747152160157/10000000000000:ℚ),(4808525141483/10000000000000:ℚ)⟩,⟨(48240008757/1000000000000:ℚ),(508284950069/10000000000000:ℚ)⟩,⟨(306886604293/500000000000:ℚ),(621708301121/1000000000000:ℚ)⟩,⟨(5360000973/39062500000:ℚ),(722894151209/5000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(1663204511/156250000000:ℚ),(21289017741/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(563041044721/1000000000000:ℚ),(1137289643941/2000000000000:ℚ)⟩,⟨(159275307691/5000000000000:ℚ),(169026858903/5000000000000:ℚ)⟩,⟨(1715934612483/2500000000000:ℚ),(6932051163069/10000000000000:ℚ)⟩,⟨(209099891123/2000000000000:ℚ),(1109509637927/10000000000000:ℚ)⟩,⟨(1663204511/156250000000:ℚ),(21289017741/2000000000000:ℚ)⟩,⟨(50394956439/10000000000000:ℚ),(1259873911/250000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(7146858060083/10000000000000:ℚ),(1437673966173/2000000000000:ℚ)⟩,⟨(29769581019/2000000000000:ℚ),(160046861631/10000000000000:ℚ)⟩,⟨(8024542383251/10000000000000:ℚ),(1614230418159/2000000000000:ℚ)⟩,⟨(9923193673/156250000000:ℚ),(85358326203/1250000000000:ℚ)⟩,⟨(50394956439/10000000000000:ℚ),(1259873911/250000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩⟩)) (.cell (8293096168059/10000000000000:ℚ) (0:ℚ) (5336094753/2000000000000:ℚ))) (.tangent ⟨⟨(5426540493229/2500000000000:ℚ),(880132374749/400000000000:ℚ)⟩,⟨(38964911423/5000000000000:ℚ),(84733203371/10000000000000:ℚ)⟩,⟨(16538028169841/10000000000000:ℚ),(523888318303/312500000000:ℚ)⟩,⟨(415625721849/10000000000000:ℚ),(18076416719/400000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩,⟨(346740460021/2500000000000:ℚ),(277392368017/2000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1:ℝ),(44/125:ℝ),(121013782379/5000000000000:ℝ),(1638986217621/5000000000000:ℝ),(5683051780723/10000000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(5497246828669/10000000000000:ℚ),(549724682867/1000000000000:ℚ)⟩) (x:=(560500000000000/722792921970861:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2841525890361/5000000000000:ℚ),(5683051780723/10000000000000:ℚ)⟩) (x:=(560500000000000/722792921970861:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5358867312681/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5358867312681/10000000000000:ℚ),(2679433656341/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=9) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P1R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨57,20,29,10,
  (1/4:ℚ),(401/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(38964911423/5000000000000:ℚ),(84733203371/10000000000000:ℚ)⟩,⟨(2377209575919/2000000000000:ℚ),(2980532974837/2500000000000:ℚ)⟩,⟨(415625721849/10000000000000:ℚ),(18076416719/400000000000:ℚ)⟩,⟨(139835857407/125000000000:ℚ),(2244166004583/2000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(555520024699/5000000000000:ℚ),(36060577021/312500000000:ℚ)⟩,⟨(38183973361/78125000000:ℚ),(4948249466433/10000000000000:ℚ)⟩,⟨(47404375441/200000000000:ℚ),(24617353913/100000000000:ℚ)⟩,⟨(3128031097733/5000000000000:ℚ),(3166879658517/5000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2377745869011/10000000000000:ℚ),(2437368556479/10000000000000:ℚ)⟩,⟨(549770276147/2000000000000:ℚ),(2810742534317/10000000000000:ℚ)⟩,⟨(390194193889/1000000000000:ℚ),(3999784297811/10000000000000:ℚ)⟩,⟨(1072722490043/2500000000000:ℚ),(4387500541373/10000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(720152314917/2000000000000:ℚ),(3664736371101/10000000000000:ℚ)⟩,⟨(1737302337803/10000000000000:ℚ),(223815940071/1250000000000:ℚ)⟩,⟨(5121083128299/10000000000000:ℚ),(1042413901113/2000000000000:ℚ)⟩,⟨(1588390708849/5000000000000:ℚ),(1637053733091/5000000000000:ℚ)⟩,⟨(238375555889/5000000000000:ℚ),(476751111779/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(1221940261673/2000000000000:ℚ),(3080912001589/5000000000000:ℚ)⟩,⟨(733670039807/10000000000000:ℚ),(767469483503/10000000000000:ℚ)⟩,⟨(7241127476581/10000000000000:ℚ),(1460580504457/2000000000000:ℚ)⟩,⟨(225744627633/1250000000000:ℚ),(1889155651699/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩⟩) (.cell (8293096168059/10000000000000:ℚ) (24045789323/10000000000000:ℚ) (5336094753/2000000000000:ℚ))) (.tangent ⟨⟨(5426540493229/2500000000000:ℚ),(880132374749/400000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3700479899/10000000000000:ℚ)⟩,⟨(16538028169841/10000000000000:ℚ),(523888318303/312500000000:ℚ)⟩,⟨(12885819441/2500000000000:ℚ),(2960383919/500000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩,⟨(346740460021/2500000000000:ℚ),(277392368017/2000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/4:ℝ),(3/8:ℝ),(1:ℝ),(401/1000:ℝ),(121013782379/5000000000000:ℝ),(1883986217621/5000000000000:ℝ),(833991812307/2000000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1980416823199/5000000000000:ℚ),(3960833646399/10000000000000:ℚ)⟩) (x:=(560500000000000/830837921970861:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2084979530767/5000000000000:ℚ),(833991812307/2000000000000:ℚ)⟩) (x:=(560500000000000/830837921970861:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5358867312681/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5358867312681/10000000000000:ℚ),(2679433656341/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=9) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P1R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨57,20,29,10,
  (3/8:ℚ),(109/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(38964911423/5000000000000:ℚ),(84733203371/10000000000000:ℚ)⟩,⟨(16319461052307/10000000000000:ℚ),(64298009389/39062500000:ℚ)⟩,⟨(415625721849/10000000000000:ℚ),(18076416719/400000000000:ℚ)⟩,⟨(858919002753/625000000000:ℚ),(6930648590983/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(555520024699/5000000000000:ℚ),(36060577021/312500000000:ℚ)⟩,⟨(1879140554991/2500000000000:ℚ),(755364996471/1000000000000:ℚ)⟩,⟨(47404375441/200000000000:ℚ),(24617353913/100000000000:ℚ)⟩,⟨(8294137622029/10000000000000:ℚ),(333402481201/400000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2947820383671/10000000000000:ℚ),(1505280917557/5000000000000:ℚ)⟩,⟨(767548421687/2000000000000:ℚ),(243852331217/625000000000:ℚ)⟩,⟨(4491916775119/10000000000000:ℚ),(1146880699091/2500000000000:ℚ)⟩,⟨(2669733640651/5000000000000:ℚ),(1085672987679/2000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(1221940261673/2000000000000:ℚ),(3080912001589/5000000000000:ℚ)⟩,⟨(798614036661/5000000000000:ℚ),(1648549483843/10000000000000:ℚ)⟩,⟨(7241127476581/10000000000000:ℚ),(1460580504457/2000000000000:ℚ)⟩,⟨(3006546961547/10000000000000:ℚ),(620630393917/2000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5458298655457/5000000000000:ℚ),(5466703164473/5000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(476751111779/10000000000000:ℚ)⟩,⟨(2117158266359/2000000000000:ℚ),(2650522746411/2500000000000:ℚ)⟩,⟨(1314804382477/10000000000000:ℚ),(693456162587/5000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩⟩)) (.cell (3497234046003/2500000000000:ℚ) (0:ℚ) (277392368017/2000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(109/250:ℝ),(121013782379/5000000000000:ℝ),(2058986217621/5000000000000:ℝ),(1711504232421/5000000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(3213810067137/10000000000000:ℚ),(1606905033569/5000000000000:ℚ)⟩) (x:=(560500000000000/908012921970861:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(3423008464841/10000000000000:ℚ),(1711504232421/5000000000000:ℚ)⟩) (x:=(560500000000000/908012921970861:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5358867312681/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5358867312681/10000000000000:ℚ),(2679433656341/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=9) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P1R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P1R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨57,20,29,10,
  (1/2:ℚ),(519/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(38964911423/5000000000000:ℚ),(84733203371/10000000000000:ℚ)⟩,⟨(5426540493229/2500000000000:ℚ),(880132374749/400000000000:ℚ)⟩,⟨(415625721849/10000000000000:ℚ),(18076416719/400000000000:ℚ)⟩,⟨(16538028169841/10000000000000:ℚ),(523888318303/312500000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(555520024699/5000000000000:ℚ),(36060577021/312500000000:ℚ)⟩,⟨(5458298655457/5000000000000:ℚ),(5466703164473/5000000000000:ℚ)⟩,⟨(47404375441/200000000000:ℚ),(24617353913/100000000000:ℚ)⟩,⟨(2117158266359/2000000000000:ℚ),(2650522746411/2500000000000:ℚ)⟩,⟨(2619739144487/10000000000000:ℚ),(327467393061/1250000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2947820383671/10000000000000:ℚ),(1505280917557/5000000000000:ℚ)⟩,⟨(1221940261673/2000000000000:ℚ),(3080912001589/5000000000000:ℚ)⟩,⟨(4491916775119/10000000000000:ℚ),(1146880699091/2500000000000:ℚ)⟩,⟨(7241127476581/10000000000000:ℚ),(1460580504457/2000000000000:ℚ)⟩,⟨(11849430457/125000000000:ℚ),(947954436561/10000000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(1221940261673/2000000000000:ℚ),(3080912001589/5000000000000:ℚ)⟩,⟨(2947820383671/10000000000000:ℚ),(1505280917557/5000000000000:ℚ)⟩,⟨(7241127476581/10000000000000:ℚ),(1460580504457/2000000000000:ℚ)⟩,⟨(4491916775119/10000000000000:ℚ),(1146880699091/2500000000000:ℚ)⟩,⟨(38473262917/2000000000000:ℚ),(96183157293/5000000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5458298655457/5000000000000:ℚ),(5466703164473/5000000000000:ℚ)⟩,⟨(555520024699/5000000000000:ℚ),(36060577021/312500000000:ℚ)⟩,⟨(2117158266359/2000000000000:ℚ),(2650522746411/2500000000000:ℚ)⟩,⟨(47404375441/200000000000:ℚ),(24617353913/100000000000:ℚ)⟩,⟨(1850239949/5000000000000:ℚ),(3700479899/10000000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5426540493229/2500000000000:ℚ),(880132374749/400000000000:ℚ)⟩,⟨(38964911423/5000000000000:ℚ),(84733203371/10000000000000:ℚ)⟩,⟨(16538028169841/10000000000000:ℚ),(523888318303/312500000000:ℚ)⟩,⟨(415625721849/10000000000000:ℚ),(18076416719/400000000000:ℚ)⟩,⟨(6670118441/2500000000000:ℚ),(5336094753/2000000000000:ℚ)⟩,⟨(346740460021/2500000000000:ℚ),(277392368017/2000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(57/20:ℝ),(29/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(519/1000:ℝ),(121013782379/5000000000000:ℝ),(2473986217621/5000000000000:ℝ),(455228499981/2000000000000:ℝ),(12092384226672827422289829/7220000000000000000000000000:ℝ),(20403763836851/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(242027564757/10000000000000:ℚ),(121013782379/5000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=37) (d:=20) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2086352328037/10000000000000:ℚ),(1043176164019/5000000000000:ℚ)⟩) (x:=(560500000000000/1091027921970861:ℚ)) (n:=40) (d:=17) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(35564726561/156250000000:ℚ),(455228499981/2000000000000:ℚ)⟩) (x:=(560500000000000/1091027921970861:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20403763836851/10000000000000:ℚ),(5100940959213/2500000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=37) (d:=57) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (5358867312681/10000000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(5358867312681/10000000000000:ℚ),(2679433656341/5000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=9) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P1R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(1/4:ℝ),(21886962919/1000000000000:ℝ),(228113037081/1000000000000:ℝ),(570223520621/400000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(3563897003881/2500000000000:ℚ),(570223520621/400000000000:ℚ)⟩) (x:=(118000000000000/100597849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(13758992130027/10000000000000:ℚ),(3439748032507/2500000000000:ℚ)⟩) (x:=(118000000000000/100597849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(1/4:ℚ),(2500000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num <;> exact lb)


end HlawkaDualTwoLightRatio118Head49V2P2R0

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨29,10,3,1,
  (1/16:ℚ),(259/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(8239746093/10000000000000:ℚ),(10440389509/10000000000000:ℚ)⟩,⟨(4545745849609/5000000000000:ℚ),(912040187067/1000000000000:ℚ)⟩,⟨(9/1024:ℚ),(111364154757/10000000000000:ℚ)⟩,⟨(961/1024:ℚ),(9414608382627/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(273815340817/500000000000:ℚ),(5476306816341/10000000000000:ℚ)⟩⟩) (.split (-23/32:ℚ) (.tangent ⟨⟨(64373016357/5000000000000:ℚ),(18605988137/1250000000000:ℚ)⟩,⟨(354950428009/625000000000:ℚ),(5787328004653/10000000000000:ℚ)⟩,⟨(225/4096:ℚ),(635084395073/10000000000000:ℚ)⟩,⟨(2809/4096:ℚ),(1747117888197/2500000000000:ℚ)⟩,⟨(273815340817/500000000000:ℚ),(5476306816341/10000000000000:ℚ)⟩,⟨(767548421687/2000000000000:ℚ),(959435527109/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(353279113769/10000000000000:ℚ),(394924457443/10000000000000:ℚ)⟩,⟨(3960533142089/10000000000000:ℚ),(4084715971239/10000000000000:ℚ)⟩,⟨(441/4096:ℚ),(601789649437/5000000000000:ℚ)⟩,⟨(2209/4096:ℚ),(5562166428921/10000000000000:ℚ)⟩,⟨(767548421687/2000000000000:ℚ),(959435527109/2500000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩⟩))) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(93855857849/1250000000000:ℚ),(25578967681/312500000000:ℚ)⟩,⟨(2629127502441/10000000000000:ℚ),(5368850353/19531250000:ℚ)⟩,⟨(729/4096:ℚ),(1940212067061/10000000000000:ℚ)⟩,⟨(1681/4096:ℚ),(4290889960173/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩,⟨(798614036661/5000000000000:ℚ),(1597228073323/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1370887756347/10000000000000:ℚ),(366191711203/2500000000000:ℚ)⟩,⟨(408887863159/2500000000000:ℚ),(434325584451/2500000000000:ℚ)⟩,⟨(1089/4096:ℚ),(2840759941453/10000000000000:ℚ)⟩,⟨(1225/4096:ℚ),(3176781417699/10000000000000:ℚ)⟩,⟨(798614036661/5000000000000:ℚ),(1597228073323/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(2011656761169/10000000000000:ℚ),(2122114202091/10000000000000:ℚ)⟩,⟨(1082329750061/10000000000000:ℚ),(58279741111/500000000000:ℚ)⟩,⟨(1716613769531/5000000000000:ℚ),(226358848223/625000000000:ℚ)⟩,⟨(1135559082031/5000000000000:ℚ),(2445838315477/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩,⟨(16369827737/250000000000:ℚ),(654793109481/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1267054080963/5000000000000:ℚ),(2652758060143/10000000000000:ℚ)⟩,⟨(19833445549/250000000000:ℚ),(431631261851/5000000000000:ℚ)⟩,⟨(2002258300781/5000000000000:ℚ),(524001592127/1250000000000:ℚ)⟩,⟨(923156738281/5000000000000:ℚ),(125565457993/625000000000:ℚ)⟩,⟨(16369827737/250000000000:ℚ),(654793109481/10000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(34761428833/100000000000:ℚ),(1800380787293/5000000000000:ℚ)⟩,⟨(116033554077/2500000000000:ℚ),(102829753697/2000000000000:ℚ)⟩,⟨(2025/4096:ℚ),(51210831283/100000000000:ℚ)⟩,⟨(529/4096:ℚ),(715337417023/5000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(79066157341/156250000000:ℚ),(5176444787371/10000000000000:ℚ)⟩,⟨(9370803833/500000000000:ℚ),(106991666413/5000000000000:ℚ)⟩,⟨(2601/4096:ℚ),(6495930713563/10000000000000:ℚ)⟩,⟨(289/4096:ℚ),(402792155907/5000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(22964028637/5000000000000:ℚ),(1837122291/400000000000:ℚ)⟩⟩) (.cell (6006774902343/10000000000000:ℚ) (1/512:ℚ) (1837122291/400000000000:ℚ))) (.cell (3375/4096:ℚ) (0:ℚ) (6011447331/2500000000000:ℚ))) (.tangent ⟨⟨(5500827342181/2500000000000:ℚ),(22609863281251/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(3352885237139/2000000000000:ℚ),(17226562500001/10000000000000:ℚ)⟩,⟨(1/16:ℚ),(358968235937/5000000000000:ℚ)⟩,⟨(24045789323/10000000000000:ℚ),(6011447331/2500000000000:ℚ)⟩,⟨(133971682817/1000000000000:ℚ),(1339716828171/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(259/1000:ℝ),(21886962919/1000000000000:ℝ),(237113037081/1000000000000:ℝ),(13080970484673/10000000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(204390163823/156250000000:ℚ),(13080970484673/10000000000000:ℚ)⟩) (x:=(118000000000000/104566849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1273432616167/1000000000000:ℚ),(12734326161671/10000000000000:ℚ)⟩) (x:=(118000000000000/104566849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1/2:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1/2:ℚ),(5000000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=1) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢ <;> exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P2R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨29,10,3,1,
  (1/8:ℚ),(42/125:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(8239746093/10000000000000:ℚ),(10440389509/10000000000000:ℚ)⟩,⟨(2186681265789/2000000000000:ℚ),(5483551025391/5000000000000:ℚ)⟩,⟨(9/1024:ℚ),(111364154757/10000000000000:ℚ)⟩,⟨(10602090985643/10000000000000:ℚ),(10634765625001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(273815340817/500000000000:ℚ),(5476306816341/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(222473144531/10000000000000:ℚ),(252562193211/10000000000000:ℚ)⟩,⟨(6006774902343/10000000000000:ℚ),(3054850654183/5000000000000:ℚ)⟩,⟨(81/1024:ℚ),(179599781839/2000000000000:ℚ)⟩,⟨(729/1024:ℚ),(3620563738291/5000000000000:ℚ)⟩,⟨(273815340817/500000000000:ℚ),(5476306816341/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(93855857849/1250000000000:ℚ),(25578967681/312500000000:ℚ)⟩,⟨(34761428833/100000000000:ℚ),(1800380787293/5000000000000:ℚ)⟩,⟨(729/4096:ℚ),(1940212067061/10000000000000:ℚ)⟩,⟨(2025/4096:ℚ),(51210831283/100000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩,⟨(798614036661/5000000000000:ℚ),(1597228073323/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1370887756347/10000000000000:ℚ),(366191711203/2500000000000:ℚ)⟩,⟨(565710067749/2500000000000:ℚ),(594436467253/2500000000000:ℚ)⟩,⟨(1089/4096:ℚ),(2840759941453/10000000000000:ℚ)⟩,⟨(1521/4096:ℚ),(3901941938891/10000000000000:ℚ)⟩,⟨(798614036661/5000000000000:ℚ),(1597228073323/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(2011656761169/10000000000000:ℚ),(2122114202091/10000000000000:ℚ)⟩,⟨(1566452980041/10000000000000:ℚ),(333260197089/2000000000000:ℚ)⟩,⟨(1716613769531/5000000000000:ℚ),(226358848223/625000000000:ℚ)⟩,⟨(1452941894531/5000000000000:ℚ),(3091109074449/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩,⟨(16369827737/250000000000:ℚ),(654793109481/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1267054080963/5000000000000:ℚ),(2652758060143/10000000000000:ℚ)⟩,⟨(298079252243/2500000000000:ℚ),(639953893649/5000000000000:ℚ)⟩,⟨(2002258300781/5000000000000:ℚ),(524001592127/1250000000000:ℚ)⟩,⟨(1211242675781/5000000000000:ℚ),(2600447567843/10000000000000:ℚ)⟩,⟨(16369827737/250000000000:ℚ),(654793109481/10000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.split (-41/128:ℚ) (.tangent ⟨⟨(298035800457/1000000000000:ℚ),(124123156709/400000000000:ℚ)⟩,⟨(477317869663/5000000000000:ℚ),(206477672169/2000000000000:ℚ)⟩,⟨(892364501953/2000000000000:ℚ),(4645545046419/10000000000000:ℚ)⟩,⟨(417755126953/2000000000000:ℚ),(282362628607/1250000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩,⟨(368268245291/10000000000000:ℚ),(92067061323/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3305216431617/10000000000000:ℚ),(53585415067/156250000000:ℚ)⟩,⟨(203792899847/2500000000000:ℚ),(886218351643/10000000000000:ℚ)⟩,⟨(478042602539/1000000000000:ℚ),(992026486393/2000000000000:ℚ)⟩,⟨(188003540039/1000000000000:ℚ),(1021945486579/5000000000000:ℚ)⟩,⟨(368268245291/10000000000000:ℚ),(92067061323/2500000000000:ℚ)⟩,⟨(147718035229/5000000000000:ℚ),(295436070459/10000000000000:ℚ)⟩⟩)) (.split (-35/128:ℚ) (.tangent ⟨⟨(730572581291/2000000000000:ℚ),(755513547807/2000000000000:ℚ)⟩,⟨(689998269081/10000000000000:ℚ),(188578890641/2500000000000:ℚ)⟩,⟨(255500793457/500000000000:ℚ),(5284466345317/10000000000000:ℚ)⟩,⟨(84114074707/500000000000:ℚ),(1839093181107/10000000000000:ℚ)⟩,⟨(147718035229/5000000000000:ℚ),(295436070459/10000000000000:ℚ)⟩,⟨(232749317757/10000000000000:ℚ),(116374658879/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4024069905281/10000000000000:ℚ),(4148043791949/10000000000000:ℚ)⟩,⟨(578343272209/10000000000000:ℚ),(127196792697/2000000000000:ℚ)⟩,⟨(1090118408203/2000000000000:ℚ),(2809257171267/5000000000000:ℚ)⟩,⟨(299102783203/2000000000000:ℚ),(822282296223/5000000000000:ℚ)⟩,⟨(232749317757/10000000000000:ℚ),(116374658879/5000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩⟩)))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4626746177673/10000000000000:ℚ),(2373576080079/5000000000000:ℚ)⟩,⟨(108629465103/2500000000000:ℚ),(482400087571/10000000000000:ℚ)⟩,⟨(2991027832031/5000000000000:ℚ),(6137732085861/10000000000000:ℚ)⟩,⟨(617980957031/5000000000000:ℚ),(1372160249089/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(19658201973/2000000000000:ℚ),(49145504933/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(689998269081/1250000000000:ℚ),(5630410447211/10000000000000:ℚ)⟩,⟨(141427516937/5000000000000:ℚ),(318550615383/10000000000000:ℚ)⟩,⟨(3364562988281/5000000000000:ℚ),(6863738449933/10000000000000:ℚ)⟩,⟨(464172363281/5000000000000:ℚ),(8167964497/78125000000:ℚ)⟩,⟨(19658201973/2000000000000:ℚ),(49145504933/5000000000000:ℚ)⟩,⟨(22964028637/5000000000000:ℚ),(1837122291/400000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(883069038391/1250000000000:ℚ),(1786714515021/2500000000000:ℚ)⟩,⟨(64373016357/5000000000000:ℚ),(18605988137/1250000000000:ℚ)⟩,⟨(3249/4096:ℚ),(2006135595813/2500000000000:ℚ)⟩,⟨(225/4096:ℚ),(635084395073/10000000000000:ℚ)⟩,⟨(22964028637/5000000000000:ℚ),(1837122291/400000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3221454861/10000000000000:ℚ)⟩⟩)) (.cell (3375/4096:ℚ) (0:ℚ) (6011447331/2500000000000:ℚ))) (.tangent ⟨⟨(5500827342181/2500000000000:ℚ),(22609863281251/10000000000000:ℚ)⟩,⟨(27/4096:ℚ),(77929822847/10000000000000:ℚ)⟩,⟨(3352885237139/2000000000000:ℚ),(17226562500001/10000000000000:ℚ)⟩,⟨(9/256:ℚ),(8312514437/200000000000:ℚ)⟩,⟨(24045789323/10000000000000:ℚ),(6011447331/2500000000000:ℚ)⟩,⟨(133971682817/1000000000000:ℚ),(1339716828171/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(1/8:ℝ),(1/4:ℝ),(1:ℝ),(42/125:ℝ),(21886962919/1000000000000:ℝ),(314113037081/1000000000000:ℝ),(3628147345219/5000000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(27352613299/39062500000:ℚ),(1400453800909/2000000000000:ℚ)⟩) (x:=(118000000000000/138523849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(7256294690437/10000000000000:ℚ),(3628147345219/5000000000000:ℚ)⟩) (x:=(118000000000000/138523849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1/2:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1/2:ℚ),(5000000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=1) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢ <;> exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P2R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨29,10,3,1,
  (1/4:ℚ),(97/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27/4096:ℚ),(77929822847/10000000000000:ℚ)⟩,⟨(11922131899347/10000000000000:ℚ),(11994628906251/10000000000000:ℚ)⟩,⟨(9/256:ℚ),(8312514437/200000000000:ℚ)⟩,⟨(5610415011457/5000000000000:ℚ),(11289062500001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(514984130859/5000000000000:ℚ),(1111040049399/10000000000000:ℚ)⟩,⟨(4768371582031/10000000000000:ℚ),(4887548590209/10000000000000:ℚ)⟩,⟨(225/1024:ℚ),(2370218772051/10000000000000:ℚ)⟩,⟨(625/1024:ℚ),(6256062195467/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(565710067749/2500000000000:ℚ),(594436467253/2500000000000:ℚ)⟩,⟨(2629127502441/10000000000000:ℚ),(5368850353/19531250000:ℚ)⟩,⟨(1521/4096:ℚ),(3901941938891/10000000000000:ℚ)⟩,⟨(1681/4096:ℚ),(4290889960173/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(34761428833/100000000000:ℚ),(1800380787293/5000000000000:ℚ)⟩,⟨(408887863159/2500000000000:ℚ),(434325584451/2500000000000:ℚ)⟩,⟨(2025/4096:ℚ),(51210831283/100000000000:ℚ)⟩,⟨(1225/4096:ℚ),(3176781417699/10000000000000:ℚ)⟩,⟨(112991001619/2500000000000:ℚ),(451964006477/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(79066157341/156250000000:ℚ),(5176444787371/10000000000000:ℚ)⟩,⟨(930366516113/10000000000000:ℚ),(125875811201/1250000000000:ℚ)⟩,⟨(2601/4096:ℚ),(6495930713563/10000000000000:ℚ)⟩,⟨(841/4096:ℚ),(2222359149479/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(22964028637/5000000000000:ℚ),(1837122291/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(883069038391/1250000000000:ℚ),(1786714515021/2500000000000:ℚ)⟩,⟨(116033554077/2500000000000:ℚ),(102829753697/2000000000000:ℚ)⟩,⟨(3249/4096:ℚ),(2006135595813/2500000000000:ℚ)⟩,⟨(529/4096:ℚ),(715337417023/5000000000000:ℚ)⟩,⟨(22964028637/5000000000000:ℚ),(1837122291/400000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3221454861/10000000000000:ℚ)⟩⟩)) (.cell (3375/4096:ℚ) (1/512:ℚ) (6011447331/2500000000000:ℚ))) (.tangent ⟨⟨(5500827342181/2500000000000:ℚ),(22609863281251/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(3221454861/10000000000000:ℚ)⟩,⟨(3352885237139/2000000000000:ℚ),(17226562500001/10000000000000:ℚ)⟩,⟨(1/256:ℚ),(10308655553/2000000000000:ℚ)⟩,⟨(24045789323/10000000000000:ℚ),(6011447331/2500000000000:ℚ)⟩,⟨(133971682817/1000000000000:ℚ),(1339716828171/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(1/4:ℝ),(3/8:ℝ),(1:ℝ),(97/250:ℝ),(21886962919/1000000000000:ℝ),(366113037081/1000000000000:ℝ),(2670708273029/5000000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2490956004169/5000000000000:ℚ),(4981912008339/10000000000000:ℚ)⟩) (x:=(118000000000000/161455849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(5341416546057/10000000000000:ℚ),(2670708273029/5000000000000:ℚ)⟩) (x:=(118000000000000/161455849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1/2:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1/2:ℚ),(5000000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=1) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢ <;> exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P2R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨29,10,3,1,
  (3/8:ℚ),(427/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27/4096:ℚ),(77929822847/10000000000000:ℚ)⟩,⟨(16460290403583/10000000000000:ℚ),(16745605468751/10000000000000:ℚ)⟩,⟨(9/256:ℚ),(8312514437/200000000000:ℚ)⟩,⟨(2772259436393/2000000000000:ℚ),(14101562500001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(514984130859/5000000000000:ℚ),(1111040049399/10000000000000:ℚ)⟩,⟨(3721466064453/5000000000000:ℚ),(1503312443993/2000000000000:ℚ)⟩,⟨(225/1024:ℚ),(2370218772051/10000000000000:ℚ)⟩,⟨(841/1024:ℚ),(829413762203/1000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(706558227539/2500000000000:ℚ),(368477547959/1250000000000:ℚ)⟩,⟨(928268432617/2500000000000:ℚ),(959435527109/2500000000000:ℚ)⟩,⟨(441/1024:ℚ),(56148959689/125000000000:ℚ)⟩,⟨(529/1024:ℚ),(5339467281303/10000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(6006774902343/10000000000000:ℚ),(3054850654183/5000000000000:ℚ)⟩,⟨(1499328613281/10000000000000:ℚ),(1597228073323/10000000000000:ℚ)⟩,⟨(729/1024:ℚ),(3620563738291/5000000000000:ℚ)⟩,⟨(289/1024:ℚ),(751636740387/2500000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3221454861/10000000000000:ℚ)⟩⟩) (.cell (3375/4096:ℚ) (1/64:ℚ) (6011447331/2500000000000:ℚ))) (.cell (14071562212287/10000000000000:ℚ) (0:ℚ) (1339716828171/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(427/1000:ℝ),(21886962919/1000000000000:ℝ),(405113037081/1000000000000:ℝ),(4362489518371/10000000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(3978367377183/10000000000000:ℚ),(124323980537/312500000000:ℚ)⟩) (x:=(118000000000000/178654849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(436248951837/1000000000000:ℚ),(4362489518371/10000000000000:ℚ)⟩) (x:=(118000000000000/178654849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1/2:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1/2:ℚ),(5000000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=1) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢ <;> exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P2R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P2R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨29,10,3,1,
  (1/2:ℚ),(259/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27/4096:ℚ),(77929822847/10000000000000:ℚ)⟩,⟨(5500827342181/2500000000000:ℚ),(22609863281251/10000000000000:ℚ)⟩,⟨(9/256:ℚ),(8312514437/200000000000:ℚ)⟩,⟨(3352885237139/2000000000000:ℚ),(17226562500001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(514984130859/5000000000000:ℚ),(1111040049399/10000000000000:ℚ)⟩,⟨(2186681265789/2000000000000:ℚ),(5483551025391/5000000000000:ℚ)⟩,⟨(225/1024:ℚ),(2370218772051/10000000000000:ℚ)⟩,⟨(10602090985643/10000000000000:ℚ),(10634765625001/10000000000000:ℚ)⟩,⟨(1279446276207/5000000000000:ℚ),(511778510483/2000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(706558227539/2500000000000:ℚ),(368477547959/1250000000000:ℚ)⟩,⟨(6006774902343/10000000000000:ℚ),(3054850654183/5000000000000:ℚ)⟩,⟨(441/1024:ℚ),(56148959689/125000000000:ℚ)⟩,⟨(729/1024:ℚ),(3620563738291/5000000000000:ℚ)⟩,⟨(454785249849/5000000000000:ℚ),(909570499699/10000000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(6006774902343/10000000000000:ℚ),(3054850654183/5000000000000:ℚ)⟩,⟨(706558227539/2500000000000:ℚ),(368477547959/1250000000000:ℚ)⟩,⟨(729/1024:ℚ),(3620563738291/5000000000000:ℚ)⟩,⟨(441/1024:ℚ),(56148959689/125000000000:ℚ)⟩,⟨(11217757373/625000000000:ℚ),(179484117969/10000000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3221454861/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2186681265789/2000000000000:ℚ),(5483551025391/5000000000000:ℚ)⟩,⟨(514984130859/5000000000000:ℚ),(1111040049399/10000000000000:ℚ)⟩,⟨(10602090985643/10000000000000:ℚ),(10634765625001/10000000000000:ℚ)⟩,⟨(225/1024:ℚ),(2370218772051/10000000000000:ℚ)⟩,⟨(161072743/500000000000:ℚ),(3221454861/10000000000000:ℚ)⟩,⟨(24045789323/10000000000000:ℚ),(6011447331/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5500827342181/2500000000000:ℚ),(22609863281251/10000000000000:ℚ)⟩,⟨(27/4096:ℚ),(77929822847/10000000000000:ℚ)⟩,⟨(3352885237139/2000000000000:ℚ),(17226562500001/10000000000000:ℚ)⟩,⟨(9/256:ℚ),(8312514437/200000000000:ℚ)⟩,⟨(24045789323/10000000000000:ℚ),(6011447331/2500000000000:ℚ)⟩,⟨(133971682817/1000000000000:ℚ),(1339716828171/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(29/10:ℝ),(3:ℝ),(59/500:ℝ),(49/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(259/500:ℝ),(21886962919/1000000000000:ℝ),(496113037081/1000000000000:ℝ),(2908878328619/10000000000000:ℝ),(19538694774882840691483/8000000000000000000000000:ℝ),(2053982240131/1000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(218869629189/10000000000000:ℚ),(21886962919/1000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=19) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(253594311133/1000000000000:ℚ),(2535943111331/10000000000000:ℚ)⟩) (x:=(118000000000000/218785849352721:ℚ)) (n:=20) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1454439164309/5000000000000:ℚ),(2908878328619/10000000000000:ℚ)⟩) (x:=(118000000000000/218785849352721:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2053982240131/1000000000000:ℚ),(20539822401311/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=19) (d:=29) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1/2:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1/2:ℚ),(5000000000001/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=1) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢ <;> exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P2R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(0:ℝ),(1/16:ℝ),(10717734625363/10000000000000:ℝ),(1166291239421/5000000000000:ℝ),(44747301793/2500000000000:ℝ),(5351866491286596046824141/25000000000000000000000000:ℝ),(19785221128299/10000000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(9892610564149/5000000000000:ℚ),(19785221128299/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/112389196317018516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(371903976147/200000000000:ℚ),(18595198807351/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/112389196317018516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(1166291239421/5000000000000:ℚ),(2332582478843/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num <;> exact lb)


end HlawkaDualTwoLightRatio118Head49V2P3R0

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨3,1,31,10,
  (1/16:ℚ),(237/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(1625739529/2500000000000:ℚ),(4119873047/5000000000000:ℚ)⟩,⟨(9062673168249/10000000000000:ℚ),(9091491699219/10000000000000:ℚ)⟩,⟨(17341221643/2500000000000:ℚ),(87890625001/10000000000000:ℚ)⟩,⟨(9355017463999/10000000000000:ℚ),(9384765625001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2197/4096:ℚ),(5363769531251/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(48992190209/2500000000000:ℚ),(55618286133/2500000000000:ℚ)⟩,⟨(4652100562207/10000000000000:ℚ),(298023223877/625000000000:ℚ)⟩,⟨(348388908153/5000000000000:ℚ),(791015625001/10000000000000:ℚ)⟩,⟨(47637509757/80000000000:ℚ),(6103515625001/10000000000000:ℚ)⟩,⟨(2197/4096:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(172190726429/2500000000000:ℚ),(750846862793/10000000000000:ℚ)⟩,⟨(2514618095593/10000000000000:ℚ),(1314563751221/5000000000000:ℚ)⟩,⟨(1632623183921/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(61332148673/156250000000:ℚ),(4104003906251/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(1499328613281/10000000000000:ℚ),(749664306641/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1283025518471/10000000000000:ℚ),(342721939087/2500000000000:ℚ)⟩,⟨(769879973109/5000000000000:ℚ),(1635551452637/10000000000000:ℚ)⟩,⟨(2488291914611/10000000000000:ℚ),(2658691406251/10000000000000:ℚ)⟩,⟨(2815561044513/10000000000000:ℚ),(2990722656251/10000000000000:ℚ)⟩,⟨(1499328613281/10000000000000:ℚ),(749664306641/5000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(1906948702747/10000000000000:ℚ),(201165676117/1000000000000:ℚ)⟩,⟨(125626596989/1250000000000:ℚ),(541164875031/5000000000000:ℚ)⟩,⟨(1627262893011/5000000000000:ℚ),(3433227539063/10000000000000:ℚ)⟩,⟨(2108879267487/10000000000000:ℚ),(2271118164063/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(596046447753/10000000000000:ℚ),(298023223877/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2420765117191/10000000000000:ℚ),(2534108161927/10000000000000:ℚ)⟩,⟨(729077056483/10000000000000:ℚ),(793337821961/10000000000000:ℚ)⟩,⟨(3825406604943/10000000000000:ℚ),(4004516601563/10000000000000:ℚ)⟩,⟨(848380574817/5000000000000:ℚ),(1846313476563/10000000000000:ℚ)⟩,⟨(596046447753/10000000000000:ℚ),(298023223877/5000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(52434954969/156250000000:ℚ),(3476142883301/10000000000000:ℚ)⟩,⟨(418984900777/10000000000000:ℚ),(464134216309/10000000000000:ℚ)⟩,⟨(4772746123401/10000000000000:ℚ),(4943847656251/10000000000000:ℚ)⟩,⟨(1165871028249/10000000000000:ℚ),(1291503906251/10000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2473316136191/5000000000000:ℚ),(202409362793/400000000000:ℚ)⟩,⟨(164147297487/10000000000000:ℚ),(187416076661/10000000000000:ℚ)⟩,⟨(6207538537891/10000000000000:ℚ),(6350097656251/10000000000000:ℚ)⟩,⟨(617966296423/10000000000000:ℚ),(705566406251/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(2384185791/625000000000:ℚ),(38146972657/10000000000000:ℚ)⟩⟩) (.cell (2952791217307/5000000000000:ℚ) (1983038077/1250000000000:ℚ) (38146972657/10000000000000:ℚ))) (.cell (4093369612121/5000000000000:ℚ) (0:ℚ) (19531250001/10000000000000:ℚ))) (.tangent ⟨⟨(9261/4096:ℚ),(23233137753517/10000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(441/256:ℚ),(8850719144197/5000000000000:ℚ)⟩,⟨(27204705103/500000000000:ℚ),(625000000001/10000000000000:ℚ)⟩,⟨(1/512:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(1/8:ℚ),(1250000000001/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/16:ℝ),(1/8:ℝ),(10717734625363/10000000000000:ℝ),(237/1000:ℝ),(44747301793/2500000000000:ℝ),(5445410294181596046824141/25000000000000000000000000:ℝ),(19111300191953/10000000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1194456261997/625000000000:ℚ),(19111300191953/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/114353616177813516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(18018490070719/10000000000000:ℚ),(56307781471/31250000000:ℚ)⟩) (x:=(158086585724104250000000000/114353616177813516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1166291239421/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1166291239421/2500000000000:ℚ),(933032991537/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P3R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨3,1,31,10,
  (1/8:ℚ),(311/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(1625739529/2500000000000:ℚ),(4119873047/5000000000000:ℚ)⟩,⟨(10967102050781/10000000000000:ℚ),(5500450809819/5000000000000:ℚ)⟩,⟨(17341221643/2500000000000:ℚ),(87890625001/10000000000000:ℚ)⟩,⟨(1089/1024:ℚ),(10667540964497/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2197/4096:ℚ),(5363769531251/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(48992190209/2500000000000:ℚ),(55618286133/2500000000000:ℚ)⟩,⟨(2952791217307/5000000000000:ℚ),(750846862793/1250000000000:ℚ)⟩,⟨(348388908153/5000000000000:ℚ),(791015625001/10000000000000:ℚ)⟩,⟨(3499604405697/5000000000000:ℚ),(7119140625001/10000000000000:ℚ)⟩,⟨(2197/4096:ℚ),(5363769531251/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(172190726429/2500000000000:ℚ),(750846862793/10000000000000:ℚ)⟩,⟨(52434954969/156250000000:ℚ),(3476142883301/10000000000000:ℚ)⟩,⟨(1632623183921/10000000000000:ℚ),(1779785156251/10000000000000:ℚ)⟩,⟨(4772746123401/10000000000000:ℚ),(4943847656251/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(1499328613281/10000000000000:ℚ),(749664306641/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1283025518471/10000000000000:ℚ),(342721939087/2500000000000:ℚ)⟩,⟨(1076743767863/5000000000000:ℚ),(2262840270997/10000000000000:ℚ)⟩,⟨(2488291914611/10000000000000:ℚ),(2658691406251/10000000000000:ℚ)⟩,⟨(883482065939/2500000000000:ℚ),(3713378906251/10000000000000:ℚ)⟩,⟨(1499328613281/10000000000000:ℚ),(749664306641/5000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(1906948702747/10000000000000:ℚ),(201165676117/1000000000000:ℚ)⟩,⟨(1472588061889/10000000000000:ℚ),(783226490021/5000000000000:ℚ)⟩,⟨(1627262893011/5000000000000:ℚ),(3433227539063/10000000000000:ℚ)⟩,⟨(546351512817/2000000000000:ℚ),(2905883789063/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(596046447753/10000000000000:ℚ),(298023223877/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2420765117191/10000000000000:ℚ),(2534108161927/10000000000000:ℚ)⟩,⟨(277680131333/2500000000000:ℚ),(1192317008973/10000000000000:ℚ)⟩,⟨(3825406604943/10000000000000:ℚ),(4004516601563/10000000000000:ℚ)⟩,⟨(2256702019723/10000000000000:ℚ),(2422485351563/10000000000000:ℚ)⟩,⟨(596046447753/10000000000000:ℚ),(298023223877/5000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.tangent ⟨⟨(755264002667/2500000000000:ℚ),(3139986991883/10000000000000:ℚ)⟩,⟨(162888769421/2000000000000:ℚ),(110383629799/1250000000000:ℚ)⟩,⟨(4444772061673/10000000000000:ℚ),(4619750976563/10000000000000:ℚ)⟩,⟨(1828926533849/10000000000000:ℚ),(1983032226563/10000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩,⟨(261650085449/10000000000000:ℚ),(5233001709/200000000000:ℚ)⟩⟩) (.tangent ⟨⟨(37148923611/100000000000:ℚ),(14982316643/39062500000:ℚ)⟩,⟨(576921388391/10000000000000:ℚ),(632529258729/10000000000000:ℚ)⟩,⟨(5112970131407/10000000000000:ℚ),(5278930664063/10000000000000:ℚ)⟩,⟨(723979781511/5000000000000:ℚ),(1587524414063/10000000000000:ℚ)⟩,⟨(261650085449/10000000000000:ℚ),(5233001709/200000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2473316136191/5000000000000:ℚ),(202409362793/400000000000:ℚ)⟩,⟨(1580126653/50000000000:ℚ),(35327911377/1000000000000:ℚ)⟩,⟨(6207538537891/10000000000000:ℚ),(6350097656251/10000000000000:ℚ)⟩,⟨(963124817069/10000000000000:ℚ),(1076660156251/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(2384185791/625000000000:ℚ),(38146972657/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(279327776657/400000000000:ℚ),(7064552307129/10000000000000:ℚ)⟩,⟨(4454356527/400000000000:ℚ),(25749206543/2000000000000:ℚ)⟩,⟨(1568155939127/2000000000000:ℚ),(7932128906251/10000000000000:ℚ)⟩,⟨(475131362881/10000000000000:ℚ),(549316406251/10000000000000:ℚ)⟩,⟨(2384185791/625000000000:ℚ),(38146972657/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(2441406251/10000000000000:ℚ)⟩⟩)) (.cell (4093369612121/5000000000000:ℚ) (0:ℚ) (19531250001/10000000000000:ℚ))) (.tangent ⟨⟨(9261/4096:ℚ),(23233137753517/10000000000000:ℚ)⟩,⟨(27878791747/5000000000000:ℚ),(65917968751/10000000000000:ℚ)⟩,⟨(441/256:ℚ),(8850719144197/5000000000000:ℚ)⟩,⟨(297373778639/10000000000000:ℚ),(351562500001/10000000000000:ℚ)⟩,⟨(1/512:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(1/8:ℚ),(1250000000001/10000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/8:ℝ),(1/4:ℝ),(10717734625363/10000000000000:ℝ),(311/1000:ℝ),(44747301793/2500000000000:ℝ),(7295410294181596046824141/25000000000000000000000000:ℝ),(2661901712601/2500000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(10647606850403/10000000000000:ℚ),(2661901712601/2500000000000:ℚ)⟩) (x:=(158086585724104250000000000/153203616177813516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(2646759986987/2500000000000:ℚ),(10587039947949/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/153203616177813516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1166291239421/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1166291239421/2500000000000:ℚ),(933032991537/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P3R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨3,1,31,10,
  (1/4:ℚ),(91/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27878791747/5000000000000:ℚ),(65917968751/10000000000000:ℚ)⟩,⟨(4913/4096:ℚ),(1206756675847/1000000000000:ℚ)⟩,⟨(297373778639/10000000000000:ℚ),(351562500001/10000000000000:ℚ)⟩,⟨(289/256:ℚ),(454308395613/400000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(190962444733/2000000000000:ℚ),(1029968261719/10000000000000:ℚ)⟩,⟨(4652100562207/10000000000000:ℚ),(298023223877/625000000000:ℚ)⟩,⟨(101846637191/500000000000:ℚ),(2197265625001/10000000000000:ℚ)⟩,⟨(47637509757/80000000000:ℚ),(6103515625001/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(1076743767863/5000000000000:ℚ),(2262840270997/10000000000000:ℚ)⟩,⟨(2514618095593/10000000000000:ℚ),(1314563751221/5000000000000:ℚ)⟩,⟨(883482065939/2500000000000:ℚ),(3713378906251/10000000000000:ℚ)⟩,⟨(61332148673/156250000000:ℚ),(4104003906251/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(52434954969/156250000000:ℚ),(3476142883301/10000000000000:ℚ)⟩,⟨(769879973109/5000000000000:ℚ),(1635551452637/10000000000000:ℚ)⟩,⟨(4772746123401/10000000000000:ℚ),(4943847656251/10000000000000:ℚ)⟩,⟨(2815561044513/10000000000000:ℚ),(2990722656251/10000000000000:ℚ)⟩,⟨(406188964843/10000000000000:ℚ),(101547241211/2500000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(2473316136191/5000000000000:ℚ),(202409362793/400000000000:ℚ)⟩,⟨(859559360577/10000000000000:ℚ),(465183258057/5000000000000:ℚ)⟩,⟨(6207538537891/10000000000000:ℚ),(6350097656251/10000000000000:ℚ)⟩,⟨(1896958588861/10000000000000:ℚ),(2053222656251/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(2384185791/625000000000:ℚ),(38146972657/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(279327776657/400000000000:ℚ),(7064552307129/10000000000000:ℚ)⟩,⟨(418984900777/10000000000000:ℚ),(464134216309/10000000000000:ℚ)⟩,⟨(1568155939127/2000000000000:ℚ),(7932128906251/10000000000000:ℚ)⟩,⟨(1165871028249/10000000000000:ℚ),(1291503906251/10000000000000:ℚ)⟩,⟨(2384185791/625000000000:ℚ),(38146972657/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(2441406251/10000000000000:ℚ)⟩⟩)) (.cell (4093369612121/5000000000000:ℚ) (1983038077/1250000000000:ℚ) (19531250001/10000000000000:ℚ))) (.cell (729/512:ℚ) (0:ℚ) (1250000000001/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/4:ℝ),(3/8:ℝ),(10717734625363/10000000000000:ℝ),(91/250:ℝ),(44747301793/2500000000000:ℝ),(8620410294181596046824141/25000000000000000000000000:ℝ),(488512854537/625000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1525195700211/2000000000000:ℚ),(119155914079/156250000000:ℚ)⟩) (x:=(158086585724104250000000000/181028616177813516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(7816205672591/10000000000000:ℚ),(488512854537/625000000000:ℚ)⟩) (x:=(158086585724104250000000000/181028616177813516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1166291239421/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1166291239421/2500000000000:ℚ),(933032991537/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P3R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨3,1,31,10,
  (3/8:ℚ),(101/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27878791747/5000000000000:ℚ),(65917968751/10000000000000:ℚ)⟩,⟨(6859/4096:ℚ),(17035866053371/10000000000000:ℚ)⟩,⟨(297373778639/10000000000000:ℚ),(351562500001/10000000000000:ℚ)⟩,⟨(361/256:ℚ),(14345992465997/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(190962444733/2000000000000:ℚ),(1029968261719/10000000000000:ℚ)⟩,⟨(1474004659427/2000000000000:ℚ),(7442932128907/10000000000000:ℚ)⟩,⟨(101846637191/500000000000:ℚ),(2197265625001/10000000000000:ℚ)⟩,⟨(8132439500287/10000000000000:ℚ),(8212890625001/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1354830251309/5000000000000:ℚ),(2826232910157/10000000000000:ℚ)⟩,⟨(3592455182851/10000000000000:ℚ),(3713073730469/10000000000000:ℚ)⟩,⟨(206450324009/500000000000:ℚ),(4306640625001/10000000000000:ℚ)⟩,⟨(4998198515271/10000000000000:ℚ),(5166015625001/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(2952791217307/5000000000000:ℚ),(750846862793/1250000000000:ℚ)⟩,⟨(1407429739153/10000000000000:ℚ),(749664306641/5000000000000:ℚ)⟩,⟨(3499604405697/5000000000000:ℚ),(7119140625001/10000000000000:ℚ)⟩,⟨(1324639754497/5000000000000:ℚ),(2822265625001/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(2441406251/10000000000000:ℚ)⟩⟩) (.cell (4093369612121/5000000000000:ℚ) (27204705103/2000000000000:ℚ) (19531250001/10000000000000:ℚ))) (.cell (729/512:ℚ) (0:ℚ) (1250000000001/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(3/8:ℝ),(1/2:ℝ),(10717734625363/10000000000000:ℝ),(101/250:ℝ),(44747301793/2500000000000:ℝ),(9620410294181596046824141/25000000000000000000000000:ℝ),(1600557038521/2500000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1224600006051/2000000000000:ℚ),(382687501891/625000000000:ℚ)⟩) (x:=(158086585724104250000000000/202028616177813516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(6402228154083/10000000000000:ℚ),(1600557038521/2500000000000:ℚ)⟩) (x:=(158086585724104250000000000/202028616177813516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1166291239421/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1166291239421/2500000000000:ℚ),(933032991537/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P3R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P3R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨3,1,31,10,
  (1/2:ℚ),(1/2:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(27878791747/5000000000000:ℚ),(65917968751/10000000000000:ℚ)⟩,⟨(9261/4096:ℚ),(23233137753517/10000000000000:ℚ)⟩,⟨(297373778639/10000000000000:ℚ),(351562500001/10000000000000:ℚ)⟩,⟨(441/256:ℚ),(8850719144197/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(190962444733/2000000000000:ℚ),(1029968261719/10000000000000:ℚ)⟩,⟨(10967102050781/10000000000000:ℚ),(5500450809819/5000000000000:ℚ)⟩,⟨(101846637191/500000000000:ℚ),(2197265625001/10000000000000:ℚ)⟩,⟨(1089/1024:ℚ),(10667540964497/10000000000000:ℚ)⟩,⟨(125/512:ℚ),(2441406250001/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1354830251309/5000000000000:ℚ),(2826232910157/10000000000000:ℚ)⟩,⟨(2952791217307/5000000000000:ℚ),(750846862793/1250000000000:ℚ)⟩,⟨(206450324009/500000000000:ℚ),(4306640625001/10000000000000:ℚ)⟩,⟨(3499604405697/5000000000000:ℚ),(7119140625001/10000000000000:ℚ)⟩,⟨(343/4096:ℚ),(837402343751/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(2952791217307/5000000000000:ℚ),(750846862793/1250000000000:ℚ)⟩,⟨(1354830251309/5000000000000:ℚ),(2826232910157/10000000000000:ℚ)⟩,⟨(3499604405697/5000000000000:ℚ),(7119140625001/10000000000000:ℚ)⟩,⟨(206450324009/500000000000:ℚ),(4306640625001/10000000000000:ℚ)⟩,⟨(1/64:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(2441406251/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(10967102050781/10000000000000:ℚ),(5500450809819/5000000000000:ℚ)⟩,⟨(190962444733/2000000000000:ℚ),(1029968261719/10000000000000:ℚ)⟩,⟨(1089/1024:ℚ),(10667540964497/10000000000000:ℚ)⟩,⟨(101846637191/500000000000:ℚ),(2197265625001/10000000000000:ℚ)⟩,⟨(1/4096:ℚ),(2441406251/10000000000000:ℚ)⟩,⟨(1/512:ℚ),(19531250001/10000000000000:ℚ)⟩⟩)) (.cell (729/512:ℚ) (0:ℚ) (1250000000001/10000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(3:ℝ),(31/10:ℝ),(59/500:ℝ),(49/100:ℝ),(1/2:ℝ),(1:ℝ),(10717734625363/10000000000000:ℝ),(1/2:ℝ),(44747301793/2500000000000:ℝ),(12020410294181596046824141/25000000000000000000000000:ℝ),(4270377247571/10000000000000:ℝ),(37371904969819852473290191/8820000000000000000000000000:ℝ),(20800838230519/10000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(5358867312681/5000000000000:ℚ),(10717734625363/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(178989207171/10000000000000:ℚ),(44747301793/2500000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(39220476597/100000000000:ℚ),(3922047659701/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/252428616177813516983306961:ℚ)) (n:=2) (d:=1) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(427037724757/1000000000000:ℚ),(4270377247571/10000000000000:ℚ)⟩) (x:=(158086585724104250000000000/252428616177813516983306961:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(20800838230519/10000000000000:ℚ),(520020955763/250000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=2) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (1166291239421/2500000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(1166291239421/2500000000000:ℚ),(933032991537/2000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P3R5

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(0:ℝ),(1/16:ℝ),(11486983549971/10000000000000:ℝ),(27204705103/125000000000:ℝ),(146375430903/10000000000000:ℝ),(20082351915497322241846187/100000000000000000000000000:ℝ),(25782366628649/10000000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(3222795828581/1250000000000:ℚ),(25782366628649/10000000000000:ℚ)⟩) (x:=(451821352965526000000000000/268373248325282397231944499:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(476514233081/200000000000:ℚ),(23825711654051/10000000000000:ℚ)⟩) (x:=(451821352965526000000000000/268373248325282397231944499:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(27204705103/125000000000:ℚ),(2176376408241/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=11) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num <;> exact lb)


end HlawkaDualTwoLightRatio118Head49V2P4R0

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨31,10,16,5,
  (1/16:ℚ),(227/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5132253321/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(361357839491/400000000000:ℚ),(36250692673/40000000000:ℚ)⟩,⟨(6843004429/1250000000000:ℚ),(69364886573/10000000000000:ℚ)⟩,⟨(1165670449971/1250000000000:ℚ),(1169377183/1250000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5253544870517/10000000000000:ℚ),(2626772435259/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(172621982327/10000000000000:ℚ),(195968760837/10000000000000:ℚ)⟩,⟨(4538664671697/10000000000000:ℚ),(145378142569/312500000000:ℚ)⟩,⟨(613767048277/10000000000000:ℚ),(696777816307/10000000000000:ℚ)⟩,⟨(1452372694943/2500000000000:ℚ),(2977344359813/5000000000000:ℚ)⟩,⟨(5253544870517/10000000000000:ℚ),(2626772435259/5000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(78976546983/1250000000000:ℚ),(688762905717/10000000000000:ℚ)⟩,⟨(601274012083/2500000000000:ℚ),(1257309047797/5000000000000:ℚ)⟩,⟨(748814667691/5000000000000:ℚ),(816311591961/5000000000000:ℚ)⟩,⟨(3754296270567/10000000000000:ℚ),(3925257515073/10000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(1407429739153/10000000000000:ℚ),(703714869577/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(300198625567/2500000000000:ℚ),(160378189809/1250000000000:ℚ)⟩,⟨(1449578787727/10000000000000:ℚ),(1539759946219/10000000000000:ℚ)⟩,⟨(582203395039/2500000000000:ℚ),(622072978653/2500000000000:ℚ)⟩,⟨(2650658354701/10000000000000:ℚ),(1407780522257/5000000000000:ℚ)⟩,⟨(1407429739153/10000000000000:ℚ),(703714869577/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(1807690767681/10000000000000:ℚ),(476737175687/2500000000000:ℚ)⟩,⟨(933218993277/10000000000000:ℚ),(1005012775913/10000000000000:ℚ)⟩,⟨(3085125576843/10000000000000:ℚ),(3254525786023/10000000000000:ℚ)⟩,⟨(48955750467/250000000000:ℚ),(65902477109/312500000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩,⟨(27128520653/500000000000:ℚ),(542570413061/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(578122891581/2500000000000:ℚ),(302595639649/1250000000000:ℚ)⟩,⟨(167505361391/2500000000000:ℚ),(182269264121/2500000000000:ℚ)⟩,⟨(913576915091/2500000000000:ℚ),(239087912809/625000000000:ℚ)⟩,⟨(1559322636949/10000000000000:ℚ),(339352229927/2000000000000:ℚ)⟩,⟨(27128520653/500000000000:ℚ),(542570413061/10000000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(647939002551/2000000000000:ℚ),(3355837118017/10000000000000:ℚ)⟩,⟨(378227549081/10000000000000:ℚ),(209492450389/5000000000000:ℚ)⟩,⟨(1151891560091/2500000000000:ℚ),(2386373061701/5000000000000:ℚ)⟩,⟨(1052459267009/10000000000000:ℚ),(4663484113/40000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(4835580825023/10000000000000:ℚ),(4946632272383/10000000000000:ℚ)⟩,⟨(143767470499/10000000000000:ℚ),(10259206093/625000000000:ℚ)⟩,⟨(1517044964713/2500000000000:ℚ),(1551884634473/2500000000000:ℚ)⟩,⟨(541242241881/10000000000000:ℚ),(77245787053/1250000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(31684151457/10000000000000:ℚ),(15842075729/5000000000000:ℚ)⟩⟩) (.cell (2903047347289/5000000000000:ℚ) (12885819441/10000000000000:ℚ) (15842075729/5000000000000:ℚ))) (.cell (325362934067/400000000000:ℚ) (0:ℚ) (15864304617/10000000000000:ℚ))) (.tangent ⟨⟨(5808284438379/2500000000000:ℚ),(4774718742519/2000000000000:ℚ)⟩,⟨(59207678379/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(17701438288393/10000000000000:ℚ),(9094702366703/5000000000000:ℚ)⟩,⟨(236830713517/5000000000000:ℚ),(544094102061/10000000000000:ℚ)⟩,⟨(1983038077/1250000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(1166291239421/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(1/16:ℝ),(1/8:ℝ),(11486983549971/10000000000000:ℝ),(227/1000:ℝ),(146375430903/10000000000000:ℝ),(21018587833097322241846187/100000000000000000000000000:ℝ),(1186623256121/500000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(23732465122419/10000000000000:ℚ),(1186623256121/500000000000:ℚ)⟩) (x:=(4970034882620786000000000000/3089732411465306369551389489:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(11041657830923/5000000000000:ℚ),(22083315661847/10000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/3089732411465306369551389489:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P4R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨31,10,16,5,
  (1/8:ℚ),(153/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(5132253321/10000000000000:ℚ),(6502958117/10000000000000:ℚ)⟩,⟨(11000901619637/10000000000000:ℚ),(11034805355561/10000000000000:ℚ)⟩,⟨(6843004429/1250000000000:ℚ),(69364886573/10000000000000:ℚ)⟩,⟨(666721310281/625000000000:ℚ),(2675104328621/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(5253544870517/10000000000000:ℚ),(2626772435259/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(172621982327/10000000000000:ℚ),(195968760837/10000000000000:ℚ)⟩,⟨(2903047347289/5000000000000:ℚ),(1181116486923/2000000000000:ℚ)⟩,⟨(613767048277/10000000000000:ℚ),(696777816307/10000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(1399841762279/2000000000000:ℚ)⟩,⟨(5253544870517/10000000000000:ℚ),(2626772435259/5000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(78976546983/1250000000000:ℚ),(688762905717/10000000000000:ℚ)⟩,⟨(647939002551/2000000000000:ℚ),(3355837118017/10000000000000:ℚ)⟩,⟨(748814667691/5000000000000:ℚ),(816311591961/5000000000000:ℚ)⟩,⟨(1151891560091/2500000000000:ℚ),(2386373061701/5000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(1407429739153/10000000000000:ℚ),(703714869577/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(300198625567/2500000000000:ℚ),(160378189809/1250000000000:ℚ)⟩,⟨(2049419318707/10000000000000:ℚ),(2153487535727/10000000000000:ℚ)⟩,⟨(582203395039/2500000000000:ℚ),(622072978653/2500000000000:ℚ)⟩,⟨(840787412803/2500000000000:ℚ),(3533928263757/10000000000000:ℚ)⟩,⟨(1407429739153/10000000000000:ℚ),(703714869577/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(1807690767681/10000000000000:ℚ),(476737175687/2500000000000:ℚ)⟩,⟨(138434771273/1000000000000:ℚ),(147258806189/1000000000000:ℚ)⟩,⟨(3085125576843/10000000000000:ℚ),(3254525786023/10000000000000:ℚ)⟩,⟨(1284032661083/5000000000000:ℚ),(1365878782043/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩,⟨(27128520653/500000000000:ℚ),(542570413061/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(578122891581/2500000000000:ℚ),(302595639649/1250000000000:ℚ)⟩,⟨(258677028867/2500000000000:ℚ),(1110720525333/10000000000000:ℚ)⟩,⟨(913576915091/2500000000000:ℚ),(239087912809/625000000000:ℚ)⟩,⟨(2102264107619/10000000000000:ℚ),(564175504931/2500000000000:ℚ)⟩,⟨(27128520653/500000000000:ℚ),(542570413061/10000000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.split (-41/128:ℚ) (.tangent ⟨⟨(2749284377549/10000000000000:ℚ),(2862490471857/10000000000000:ℚ)⟩,⟨(816256905833/10000000000000:ℚ),(882738927873/10000000000000:ℚ)⟩,⟨(2057943861557/5000000000000:ℚ),(1071341463151/2500000000000:ℚ)⟩,⟨(1785998016183/10000000000000:ℚ),(965731476647/5000000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩,⟨(293277705537/10000000000000:ℚ),(146638852769/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1535028940083/5000000000000:ℚ),(3185467901509/10000000000000:ℚ)⟩,⟨(8621357537/125000000000:ℚ),(749820555191/10000000000000:ℚ)⟩,⟨(4440309702387/10000000000000:ℚ),(2303615205611/5000000000000:ℚ)⟩,⟨(39766982513/250000000000:ℚ),(345863175007/2000000000000:ℚ)⟩,⟨(293277705537/10000000000000:ℚ),(146638852769/5000000000000:ℚ)⟩,⟨(115863928039/5000000000000:ℚ),(231727856079/10000000000000:ℚ)⟩⟩)) (.split (-35/128:ℚ) (.tangent ⟨⟨(3415667584123/10000000000000:ℚ),(3532274822099/10000000000000:ℚ)⟩,⟨(577348268961/10000000000000:ℚ),(63116503883/1000000000000:ℚ)⟩,⟨(955640329547/2000000000000:ℚ),(308832771331/625000000000:ℚ)⟩,⟨(703815032639/5000000000000:ℚ),(1538840475623/10000000000000:ℚ)⟩,⟨(115863928039/5000000000000:ℚ),(231727856079/10000000000000:ℚ)⟩,⟨(22447606701/1250000000000:ℚ),(179580853609/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3787127131461/10000000000000:ℚ),(1951900632537/5000000000000:ℚ)⟩,⟨(478260742453/10000000000000:ℚ),(52592668953/1000000000000:ℚ)⟩,⟨(5129653680709/10000000000000:ℚ),(211507539441/400000000000:ℚ)⟩,⟨(77294665447/625000000000:ℚ),(1359972045653/10000000000000:ℚ)⟩,⟨(22447606701/1250000000000:ℚ),(179580853609/10000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩⟩)))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4395018624927/10000000000000:ℚ),(4509394152621/10000000000000:ℚ)⟩,⟨(176269894891/5000000000000:ℚ),(391388343167/10000000000000:ℚ)⟩,⟨(5682448323139/10000000000000:ℚ),(728790974161/1250000000000:ℚ)⟩,⟨(1002779846493/10000000000000:ℚ),(1113282398341/10000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(71460569473/10000000000000:ℚ),(35730284737/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5305592054533/10000000000000:ℚ),(1082345502557/2000000000000:ℚ)⟩,⟨(223015392791/10000000000000:ℚ),(251159364713/10000000000000:ℚ)⟩,⟨(1616942340429/2500000000000:ℚ),(1319430707879/2000000000000:ℚ)⟩,⟨(182986988957/2500000000000:ℚ),(824317914953/10000000000000:ℚ)⟩,⟨(71460569473/10000000000000:ℚ),(35730284737/5000000000000:ℚ)⟩,⟨(31684151457/10000000000000:ℚ),(15842075729/5000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(3451386736027/5000000000000:ℚ),(3491597208213/5000000000000:ℚ)⟩,⟨(96319919783/10000000000000:ℚ),(13919864147/1250000000000:ℚ)⟩,⟨(3875241247469/5000000000000:ℚ),(1960194923909/2500000000000:ℚ)⟩,⟨(205482495539/5000000000000:ℚ),(237565681441/5000000000000:ℚ)⟩,⟨(31684151457/10000000000000:ℚ),(15842075729/5000000000000:ℚ)⟩,⟨(1850239949/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩⟩)) (.cell (325362934067/400000000000:ℚ) (0:ℚ) (15864304617/10000000000000:ℚ))) (.tangent ⟨⟨(5808284438379/2500000000000:ℚ),(4774718742519/2000000000000:ℚ)⟩,⟨(9432657517/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(17701438288393/10000000000000:ℚ),(9094702366703/5000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(3717172233/125000000000:ℚ)⟩,⟨(1983038077/1250000000000:ℚ),(15864304617/10000000000000:ℚ)⟩,⟨(1166291239421/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(1/8:ℝ),(1/4:ℝ),(11486983549971/10000000000000:ℝ),(153/500:ℝ),(146375430903/10000000000000:ℝ),(28918587833097322241846187/100000000000000000000000000:ℝ),(13285899002681/10000000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(332147475067/250000000000:ℚ),(13285899002681/10000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/4251032411465306369551389489:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1621878739249/1250000000000:ℚ),(12975029913993/10000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/4251032411465306369551389489:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P4R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨31,10,16,5,
  (1/4:ℚ),(361/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(9432657517/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(12067566758469/10000000000000:ℚ),(12140948136731/10000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(3717172233/125000000000:ℚ)⟩,⟨(2839427472581/2500000000000:ℚ),(2856693679231/2500000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(442570133637/5000000000000:ℚ),(477406111833/5000000000000:ℚ)⟩,⟨(4538664671697/10000000000000:ℚ),(145378142569/312500000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2036932743821/10000000000000:ℚ)⟩,⟨(1452372694943/2500000000000:ℚ),(2977344359813/5000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2049419318707/10000000000000:ℚ),(2153487535727/10000000000000:ℚ)⟩,⟨(601274012083/2500000000000:ℚ),(1257309047797/5000000000000:ℚ)⟩,⟨(840787412803/2500000000000:ℚ),(3533928263757/10000000000000:ℚ)⟩,⟨(3754296270567/10000000000000:ℚ),(3925257515073/10000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩⟩) (.tangent ⟨⟨(647939002551/2000000000000:ℚ),(3355837118017/10000000000000:ℚ)⟩,⟨(1449578787727/10000000000000:ℚ),(1539759946219/10000000000000:ℚ)⟩,⟨(1151891560091/2500000000000:ℚ),(2386373061701/5000000000000:ℚ)⟩,⟨(2650658354701/10000000000000:ℚ),(1407780522257/5000000000000:ℚ)⟩,⟨(73010006459/2000000000000:ℚ),(45631254037/1250000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(4835580825023/10000000000000:ℚ),(4946632272383/10000000000000:ℚ)⟩,⟨(158828221257/2000000000000:ℚ),(429779680289/5000000000000:ℚ)⟩,⟨(1517044964713/2500000000000:ℚ),(1551884634473/2500000000000:ℚ)⟩,⟨(1752587269043/10000000000000:ℚ),(948479294431/5000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(31684151457/10000000000000:ℚ),(15842075729/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3451386736027/5000000000000:ℚ),(3491597208213/5000000000000:ℚ)⟩,⟨(378227549081/10000000000000:ℚ),(209492450389/5000000000000:ℚ)⟩,⟨(3875241247469/5000000000000:ℚ),(1960194923909/2500000000000:ℚ)⟩,⟨(1052459267009/10000000000000:ℚ),(4663484113/40000000000:ℚ)⟩,⟨(31684151457/10000000000000:ℚ),(15842075729/5000000000000:ℚ)⟩,⟨(1850239949/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩⟩)) (.cell (325362934067/400000000000:ℚ) (12885819441/10000000000000:ℚ) (15864304617/10000000000000:ℚ))) (.cell (14406975565021/10000000000000:ℚ) (0:ℚ) (583145619711/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(1/4:ℝ),(3/8:ℝ),(11486983549971/10000000000000:ℝ),(361/1000:ℝ),(146375430903/10000000000000:ℝ),(34418587833097322241846187/100000000000000000000000000:ℝ),(4853463432657/5000000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(4840356799733/5000000000000:ℚ),(9680713599467/10000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/5059532411465306369551389489:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(9706926865313/10000000000000:ℚ),(4853463432657/5000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/5059532411465306369551389489:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P4R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨31,10,16,5,
  (3/8:ℚ),(101/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(9432657517/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(1703586605337/1000000000000:ℚ),(8665578940397/5000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(3717172233/125000000000:ℚ)⟩,⟨(3586498116499/2500000000000:ℚ),(14594659268037/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(442570133637/5000000000000:ℚ),(477406111833/5000000000000:ℚ)⟩,⟨(3648914329701/5000000000000:ℚ),(460626456071/625000000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2036932743821/10000000000000:ℚ)⟩,⟨(4026388225877/5000000000000:ℚ),(15883670899/19531250000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(6494740767/25000000000:ℚ),(2709660502619/10000000000000:ℚ)⟩,⟨(868938726889/2500000000000:ℚ),(898113795713/2500000000000:ℚ)⟩,⟨(3958699134171/10000000000000:ℚ),(4129006480181/10000000000000:ℚ)⟩,⟨(241791645743/500000000000:ℚ),(624774814409/1250000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(2903047347289/5000000000000:ℚ),(1181116486923/2000000000000:ℚ)⟩,⟨(660581827461/5000000000000:ℚ),(703714869577/5000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(1399841762279/2000000000000:ℚ)⟩,⟨(1243448145809/5000000000000:ℚ),(529855901799/2000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(1850239949/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩⟩) (.cell (325362934067/400000000000:ℚ) (59207678379/5000000000000:ℚ) (15864304617/10000000000000:ℚ))) (.cell (14406975565021/10000000000000:ℚ) (0:ℚ) (583145619711/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(3/8:ℝ),(1/2:ℝ),(11486983549971/10000000000000:ℝ),(101/250:ℝ),(146375430903/10000000000000:ℝ),(38718587833097322241846187/100000000000000000000000000:ℝ),(7977576700401/10000000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(7815381259797/10000000000000:ℚ),(3907690629899/5000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/5691632411465306369551389489:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(19943941751/25000000000:ℚ),(7977576700401/10000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/5691632411465306369551389489:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P4R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio118Head49V2P4R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨31,10,16,5,
  (1/2:ℚ),(511/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(9432657517/2000000000000:ℚ),(11151516699/2000000000000:ℚ)⟩,⟨(5808284438379/2500000000000:ℚ),(4774718742519/2000000000000:ℚ)⟩,⟨(62884383447/2500000000000:ℚ),(3717172233/125000000000:ℚ)⟩,⟨(17701438288393/10000000000000:ℚ),(9094702366703/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(442570133637/5000000000000:ℚ),(477406111833/5000000000000:ℚ)⟩,⟨(11000901619637/10000000000000:ℚ),(11034805355561/10000000000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2036932743821/10000000000000:ℚ)⟩,⟨(666721310281/625000000000:ℚ),(2675104328621/2500000000000:ℚ)⟩,⟨(2329314090157/10000000000000:ℚ),(1164657045079/5000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(6494740767/25000000000:ℚ),(2709660502619/10000000000000:ℚ)⟩,⟨(2903047347289/5000000000000:ℚ),(1181116486923/2000000000000:ℚ)⟩,⟨(3958699134171/10000000000000:ℚ),(4129006480181/10000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(1399841762279/2000000000000:ℚ)⟩,⟨(770960234033/10000000000000:ℚ),(385480117017/5000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(2903047347289/5000000000000:ℚ),(1181116486923/2000000000000:ℚ)⟩,⟨(6494740767/25000000000:ℚ),(2709660502619/10000000000000:ℚ)⟩,⟨(6881297415797/10000000000000:ℚ),(1399841762279/2000000000000:ℚ)⟩,⟨(3958699134171/10000000000000:ℚ),(4129006480181/10000000000000:ℚ)⟩,⟨(27204705103/2000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(1850239949/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩⟩) (.tangent ⟨⟨(11000901619637/10000000000000:ℚ),(11034805355561/10000000000000:ℚ)⟩,⟨(442570133637/5000000000000:ℚ),(477406111833/5000000000000:ℚ)⟩,⟨(666721310281/625000000000:ℚ),(2675104328621/2500000000000:ℚ)⟩,⟨(1888299236851/10000000000000:ℚ),(2036932743821/10000000000000:ℚ)⟩,⟨(1850239949/10000000000000:ℚ),(37004799/200000000000:ℚ)⟩,⟨(1983038077/1250000000000:ℚ),(15864304617/10000000000000:ℚ)⟩⟩)) (.cell (14406975565021/10000000000000:ℚ) (0:ℚ) (583145619711/5000000000000:ℚ)))

noncomputable def profile : Window :=
  ⟨(31/10:ℝ),(16/5:ℝ),(59/500:ℝ),(49/100:ℝ),(1/2:ℝ),(1:ℝ),(11486983549971/10000000000000:ℝ),(511/1000:ℝ),(146375430903/10000000000000:ℝ),(49418587833097322241846187/100000000000000000000000000:ℝ),(212477497733/400000000000:ℝ),(469122606436492473596761/75625000000000000000000000:ℝ),(10524008177819/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · have proof := (PowerBounds.sound (b:=⟨(1148698354997/1000000000000:ℚ),(11486983549971/10000000000000:ℚ)⟩) (x:=(2:ℚ)) (n:=1) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(73187715451/5000000000000:ℚ),(146375430903/10000000000000:ℚ)⟩) (x:=(59/441:ℚ)) (n:=21) (d:=10) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢ <;> exact proof
  · have proof := (PowerBounds.sound (b:=⟨(313441115919/625000000000:ℚ),(1003011570941/2000000000000:ℚ)⟩) (x:=(4970034882620786000000000000/7264532411465306369551389489:ℚ)) (n:=20) (d:=11) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1327984360831/2500000000000:ℚ),(212477497733/400000000000:ℚ)⟩) (x:=(4970034882620786000000000000/7264532411465306369551389489:ℚ)) (n:=5) (d:=3) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢ <;> exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10524008177819/5000000000000:ℚ),(21048016355639/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=21) (d:=31) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢ <;> exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (27204705103/62500000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(27204705103/62500000000:ℚ),(4352752816481/10000000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=6) (d:=5) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio118Head49V2P4R5

end

section

open Set HlawkaDualTwoLightJointPositiveRatio
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaDualTwoLightRatio118Head49V2GroupedVerified

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

private theorem select {p w u v : ℝ} (hP : p∈Icc (14/5:ℝ) (16/5:ℝ))
    (hHead : w≤(49/100:ℝ)) (hu : 0<u) (hv : 0<v) (hsum : u+v≤(59/500:ℝ)) :
    ∃ D : Window, D.Valid ∧ p∈Icc D.lo D.hi ∧ w≤D.head ∧ D.pair u v := by
  let r := lightRatio u v
  have rRange : r∈Ioc (0:ℝ) 1 := lightRatio_mem hu hv
  by_cases pUp0 : p≤(57/20:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R0.profile,HlawkaDualTwoLightRatio118Head49V2P0R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R1.profile,HlawkaDualTwoLightRatio118Head49V2P0R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(5/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R2.profile,HlawkaDualTwoLightRatio118Head49V2P0R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(3/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R3.profile,HlawkaDualTwoLightRatio118Head49V2P0R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R3.profile] using rUp3⟩⟩⟩
    by_cases rUp4 : r≤(7/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R4.profile,HlawkaDualTwoLightRatio118Head49V2P0R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R4.profile] using rUp4⟩⟩⟩
    by_cases rUp5 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R5.profile,HlawkaDualTwoLightRatio118Head49V2P0R5.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R5.profile] using rUp5⟩⟩⟩
    by_cases rUp6 : r≤(9/32:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R6.profile,HlawkaDualTwoLightRatio118Head49V2P0R6.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using (le_of_not_ge rUp5),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R6.profile] using rUp6⟩⟩⟩
    by_cases rUp7 : r≤(5/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R7.profile,HlawkaDualTwoLightRatio118Head49V2P0R7.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using (le_of_not_ge rUp6),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R7.profile] using rUp7⟩⟩⟩
    by_cases rUp8 : r≤(3/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R8.profile,HlawkaDualTwoLightRatio118Head49V2P0R8.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using (le_of_not_ge rUp7),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R8.profile] using rUp8⟩⟩⟩
    by_cases rUp9 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R9.profile,HlawkaDualTwoLightRatio118Head49V2P0R9.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using (le_of_not_ge rUp8),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R9.profile] using rUp9⟩⟩⟩
    by_cases rUp10 : r≤(3/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R10.profile,HlawkaDualTwoLightRatio118Head49V2P0R10.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using (le_of_not_ge rUp9),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R10.profile] using rUp10⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio118Head49V2P0R11.profile,HlawkaDualTwoLightRatio118Head49V2P0R11.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using pUp0⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using (le_of_not_ge rUp10),by simpa [HlawkaDualTwoLightRatio118Head49V2P0R11.profile] using rRange.2⟩⟩⟩
  by_cases pUp1 : p≤(29/10:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R0.profile,HlawkaDualTwoLightRatio118Head49V2P1R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio118Head49V2P1R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R1.profile,HlawkaDualTwoLightRatio118Head49V2P1R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R2.profile,HlawkaDualTwoLightRatio118Head49V2P1R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(3/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R3.profile,HlawkaDualTwoLightRatio118Head49V2P1R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R3.profile] using rUp3⟩⟩⟩
    by_cases rUp4 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R4.profile,HlawkaDualTwoLightRatio118Head49V2P1R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R4.profile] using rUp4⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio118Head49V2P1R5.profile,HlawkaDualTwoLightRatio118Head49V2P1R5.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using (le_of_not_ge pUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using pUp1⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio118Head49V2P1R5.profile] using rRange.2⟩⟩⟩
  by_cases pUp2 : p≤(3:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R0.profile,HlawkaDualTwoLightRatio118Head49V2P2R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio118Head49V2P2R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R1.profile,HlawkaDualTwoLightRatio118Head49V2P2R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R2.profile,HlawkaDualTwoLightRatio118Head49V2P2R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(3/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R3.profile,HlawkaDualTwoLightRatio118Head49V2P2R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R3.profile] using rUp3⟩⟩⟩
    by_cases rUp4 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R4.profile,HlawkaDualTwoLightRatio118Head49V2P2R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R4.profile] using rUp4⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio118Head49V2P2R5.profile,HlawkaDualTwoLightRatio118Head49V2P2R5.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using (le_of_not_ge pUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using pUp2⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio118Head49V2P2R5.profile] using rRange.2⟩⟩⟩
  by_cases pUp3 : p≤(31/10:ℝ)
  · by_cases rUp0 : r≤(1/16:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R0.profile,HlawkaDualTwoLightRatio118Head49V2P3R0.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio118Head49V2P3R0.profile] using rUp0⟩⟩⟩
    by_cases rUp1 : r≤(1/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R1.profile,HlawkaDualTwoLightRatio118Head49V2P3R1.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R1.profile] using rUp1⟩⟩⟩
    by_cases rUp2 : r≤(1/4:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R2.profile,HlawkaDualTwoLightRatio118Head49V2P3R2.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R2.profile] using rUp2⟩⟩⟩
    by_cases rUp3 : r≤(3/8:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R3.profile,HlawkaDualTwoLightRatio118Head49V2P3R3.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R3.profile] using rUp3⟩⟩⟩
    by_cases rUp4 : r≤(1/2:ℝ)
    · exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R4.profile,HlawkaDualTwoLightRatio118Head49V2P3R4.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R4.profile] using rUp4⟩⟩⟩
    exact ⟨HlawkaDualTwoLightRatio118Head49V2P3R5.profile,HlawkaDualTwoLightRatio118Head49V2P3R5.checked,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using (le_of_not_ge pUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using pUp3⟩,
        by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using hHead,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using hsum,
          ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio118Head49V2P3R5.profile] using rRange.2⟩⟩⟩
  by_cases rUp0 : r≤(1/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R0.profile,HlawkaDualTwoLightRatio118Head49V2P4R0.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio118Head49V2P4R0.profile] using rUp0⟩⟩⟩
  by_cases rUp1 : r≤(1/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R1.profile,HlawkaDualTwoLightRatio118Head49V2P4R1.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R1.profile] using rUp1⟩⟩⟩
  by_cases rUp2 : r≤(1/4:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R2.profile,HlawkaDualTwoLightRatio118Head49V2P4R2.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R2.profile] using rUp2⟩⟩⟩
  by_cases rUp3 : r≤(3/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R3.profile,HlawkaDualTwoLightRatio118Head49V2P4R3.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R3.profile] using rUp3⟩⟩⟩
  by_cases rUp4 : r≤(1/2:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R4.profile,HlawkaDualTwoLightRatio118Head49V2P4R4.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R4.profile] using rUp4⟩⟩⟩
  exact ⟨HlawkaDualTwoLightRatio118Head49V2P4R5.profile,HlawkaDualTwoLightRatio118Head49V2P4R5.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using (le_of_not_ge pUp3),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio118Head49V2P4R5.profile] using rRange.2⟩⟩⟩

theorem scalar {p : ℝ} (hP : p∈Icc (14/5:ℝ) (16/5:ℝ))
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) (hHead : w 0≤(49/100:ℝ))
    (hPair : w 2+w 3≤(59/500:ℝ) ∨ w 1+w 3≤(59/500:ℝ) ∨ w 2+w 1≤(59/500:ℝ)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  rcases hPair with lower|lower|lower
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inl pair)
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 1) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inl pair))
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 1) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inr pair))


end HlawkaDualTwoLightRatio118Head49V2GroupedVerified

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(0:ℝ),(1/16:ℝ),(1:ℝ),(3035487210987/10000000000000:ℝ),(8066792301/400000000000:ℝ),(1416908701731/5000000000000:ℝ),(535670023569/2000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(2648863082641/10000000000000:ℚ),(1324431541321/5000000000000:ℚ)⟩) (x:=(266600000000000/428378730823339:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(669587529461/2500000000000:ℚ),(535670023569/2000000000000:ℚ)⟩) (x:=(266600000000000/428378730823339:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr _ z
    have lb := (PowerBounds.sound (b:=⟨(3035487210987/10000000000000:ℚ),(758871802747/2500000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=43) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at lb hp ⊢
    exact universal_of_exponent (by linarith only [hp.1]) hp.2 hr (by norm_num; exact lb)


end HlawkaDualTwoLightRatio093NearEndpointP0R0

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (1/16:ℚ),(357/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(7993406073/5000000000000:ℚ),(1013468049/625000000000:ℚ)⟩,⟨(458633602203/500000000000:ℚ),(4587209766441/5000000000000:ℚ)⟩,⟨(170525996231/10000000000000:ℚ),(172965213693/10000000000000:ℚ)⟩,⟨(4734282345321/5000000000000:ℚ),(1183796068759/1250000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(317345017949/10000000000000:ℚ),(39971195931/1250000000000:ℚ)⟩,⟨(2554811644179/5000000000000:ℚ),(1023439413597/2000000000000:ℚ)⟩,⟨(564168920799/5000000000000:ℚ),(227391692407/2000000000000:ℚ)⟩,⟨(3270158904549/5000000000000:ℚ),(327500612351/500000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.split (-17/32:ℚ) (.tangent ⟨⟨(239023123823/2500000000000:ℚ),(192211249623/2000000000000:ℚ)⟩,⟨(1489129836677/5000000000000:ℚ),(2986227824589/10000000000000:ℚ)⟩,⟨(90651732887/400000000000:ℚ),(227805925479/1000000000000:ℚ)⟩,⟨(2324495354813/5000000000000:ℚ),(2330714399679/5000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(898320552217/5000000000000:ℚ),(359328220887/2000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(1650244854293/10000000000000:ℚ),(1656816394907/10000000000000:ℚ)⟩,⟨(1936669671041/10000000000000:ℚ),(1943695472149/10000000000000:ℚ)⟩,⟨(3200474868933/10000000000000:ℚ),(3213219674971/10000000000000:ℚ)⟩,⟨(3541338827047/10000000000000:ℚ),(444273250777/1250000000000:ℚ)⟩,⟨(898320552217/5000000000000:ℚ),(359328220887/2000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩)) (.split (-11/32:ℚ) (.split (-25/64:ℚ) (.tangent ⟨⟨(467288953529/2000000000000:ℚ),(585987591663/2500000000000:ℚ)⟩,⟨(665972104219/5000000000000:ℚ),(3344701179/25000000000:ℚ)⟩,⟨(3987532403449/10000000000000:ℚ),(800068391817/2000000000000:ℚ)⟩,⟨(10917575479/39062500000:ℚ),(701838935921/2500000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(389948037033/5000000000000:ℚ),(779896074067/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(2880501686969/10000000000000:ℚ),(2888420932029/10000000000000:ℚ)⟩,⟨(1005021605173/10000000000000:ℚ),(505064083811/5000000000000:ℚ)⟩,⟨(1137975975099/2500000000000:ℚ),(4564418262959/10000000000000:ℚ)⟩,⟨(58473984301/250000000000:ℚ),(470168747111/2000000000000:ℚ)⟩,⟨(389948037033/5000000000000:ℚ),(779896074067/10000000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩)) (.split (-19/64:ℚ) (.tangent ⟨⟨(3498494936517/10000000000000:ℚ),(3506609410643/10000000000000:ℚ)⟩,⟨(36702210741/500000000000:ℚ),(92285679989/1250000000000:ℚ)⟩,⟨(2573605470541/5000000000000:ℚ),(161223421179/312500000000:ℚ)⟩,⟨(958751627521/5000000000000:ℚ),(120536398353/625000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(92577368587/2500000000000:ℚ),(370309474349/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(4194329091051/10000000000000:ℚ),(420237558613/1000000000000:ℚ)⟩,⟨(257272333749/5000000000000:ℚ),(258961698657/5000000000000:ℚ)⟩,⟨(5772840039297/10000000000000:ℚ),(5783914785211/10000000000000:ℚ)⟩,⟨(1531667847437/10000000000000:ℚ),(385431365443/2500000000000:ℚ)⟩,⟨(92577368587/2500000000000:ℚ),(370309474349/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩))))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.split (-13/64:ℚ) (.tangent ⟨⟨(4971833907397/10000000000000:ℚ),(4979503712677/10000000000000:ℚ)⟩,⟨(170949398233/5000000000000:ℚ),(172227154303/5000000000000:ℚ)⟩,⟨(6428229698453/10000000000000:ℚ),(643814621437/1000000000000:ℚ)⟩,⟨(236557005123/2000000000000:ℚ),(595812858129/5000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(4131614857/312500000000:ℚ),(5288467017/400000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5834770466249/10000000000000:ℚ),(1460427185781/2500000000000:ℚ)⟩,⟨(52824172011/2500000000000:ℚ),(106551062263/5000000000000:ℚ)⟩,⟨(7112863044571/10000000000000:ℚ),(284852845379/400000000000:ℚ)⟩,⟨(872450840959/10000000000000:ℚ),(879905546427/10000000000000:ℚ)⟩,⟨(4131614857/312500000000:ℚ),(5288467017/400000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(16626796067/2000000000000:ℚ),(328191503/39062500000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(483688612859/10000000000000:ℚ),(488826325921/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.cell (262187446257/312500000000:ℚ) (0:ℚ) (8850214241/2500000000000:ℚ))) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(230354565201/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(460709130403/5000000000000:ℚ),(92911436527/1000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(1/16:ℝ),(1/8:ℝ),(1:ℝ),(357/1000:ℝ),(8066792301/400000000000:ℝ),(134733207699/400000000000:ℝ),(33147069219/200000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(10203181689/62500000000:ℚ),(1632509070241/10000000000000:ℚ)⟩) (x:=(21328000000000/40734339794331:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1657353460949/10000000000000:ℚ),(33147069219/200000000000:ℚ)⟩) (x:=(21328000000000/40734339794331:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R1

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (1/8:ℚ),(191/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(7993406073/5000000000000:ℚ),(1013468049/625000000000:ℚ)⟩,⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(170525996231/10000000000000:ℚ),(172965213693/10000000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(317345017949/10000000000000:ℚ),(39971195931/1250000000000:ℚ)⟩,⟨(6299433526401/10000000000000:ℚ),(19705807521/31250000000:ℚ)⟩,⟨(564168920799/5000000000000:ℚ),(227391692407/2000000000000:ℚ)⟩,⟨(7465995290549/10000000000000:ℚ),(7473609963519/10000000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(636002080483/2000000000000:ℚ),(3188057345779/10000000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(4845730137013/10000000000000:ℚ),(1214498036487/2500000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(1650244854293/10000000000000:ℚ),(1656816394907/10000000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(3200474868933/10000000000000:ℚ),(3213219674971/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(239023123823/2500000000000:ℚ),(192211249623/2000000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(90651732887/400000000000:ℚ),(227805925479/1000000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(241322022683/5000000000000:ℚ),(485881894881/10000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(36772879647/250000000000:ℚ),(1480782917733/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(48316860147/2500000000000:ℚ),(97478588521/5000000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(82460774651/1000000000000:ℚ),(831817288709/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.cell (262187446257/312500000000:ℚ) (0:ℚ) (8850214241/2500000000000:ℚ))) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(1/8:ℝ),(5/32:ℝ),(1:ℝ),(191/500:ℝ),(8066792301/400000000000:ℝ),(144733207699/400000000000:ℝ),(679225848857/5000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(333963394501/2500000000000:ℚ),(267170715601/2000000000000:ℚ)⟩) (x:=(63984000000000/131273019382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1358451697713/10000000000000:ℚ),(679225848857/5000000000000:ℚ)⟩) (x:=(63984000000000/131273019382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R2

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (5/32:ℚ),(403/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.split (-13/16:ℚ) (.tangent ⟨⟨(7993406073/5000000000000:ℚ),(1013468049/625000000000:ℚ)⟩,⟨(5894225459999/5000000000000:ℚ),(5896369861123/5000000000000:ℚ)⟩,⟨(170525996231/10000000000000:ℚ),(172965213693/10000000000000:ℚ)⟩,⟨(5547506315293/5000000000000:ℚ),(11099049150349/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(317345017949/10000000000000:ℚ),(39971195931/1250000000000:ℚ)⟩,⟨(6954435831057/10000000000000:ℚ),(3480004938349/5000000000000:ℚ)⟩,⟨(564168920799/5000000000000:ℚ),(227391692407/2000000000000:ℚ)⟩,⟨(1589585332813/2000000000000:ℚ),(7954297001941/10000000000000:ℚ)⟩,⟨(2845972043191/5000000000000:ℚ),(5691944086383/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩)) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(721791471877/2000000000000:ℚ),(353230469/976562500:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(2624696261371/5000000000000:ℚ),(105224145529/200000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(1936669671041/10000000000000:ℚ),(1943695472149/10000000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(3541338827047/10000000000000:ℚ),(444273250777/1250000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(580608018519/5000000000000:ℚ),(1166744378019/10000000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(1281341833973/5000000000000:ℚ),(2574884144593/10000000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(24725789981/400000000000:ℚ),(124390408263/2000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(1720054955201/10000000000000:ℚ),(1730649158439/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(434641829/16000000000:ℚ),(34227559669/1250000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(127835832059/1250000000000:ℚ),(1030853561793/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.cell (262187446257/312500000000:ℚ) (161072743/2000000000000:ℚ) (8850214241/2500000000000:ℚ))) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(410554148379/10000000000000:ℚ),(207576186457/5000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(5/32:ℝ),(3/16:ℝ),(1:ℝ),(403/1000:ℝ),(8066792301/400000000000:ℝ),(153133207699/400000000000:ℝ),(1161409390161/10000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(1140586079719/10000000000000:ℚ),(28514651993/250000000000:ℚ)⟩) (x:=(63984000000000/138891819382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(14517617377/125000000000:ℚ),(1161409390161/10000000000000:ℚ)⟩) (x:=(63984000000000/138891819382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R3

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (3/16:ℚ),(421/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(2036393852321/5000000000000:ℚ),(816173146159/2000000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(2833243620621/5000000000000:ℚ),(5677726234149/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(2252678220677/10000000000000:ℚ),(565024186127/2500000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(3896524489821/10000000000000:ℚ),(3909356531041/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(43505513563/312500000000:ℚ),(1398244718833/10000000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(574834140497/2000000000000:ℚ),(721674693591/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(387754903619/5000000000000:ℚ),(779896074067/10000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(1985305106531/10000000000000:ℚ),(1996533949611/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(367620960447/10000000000000:ℚ),(370309474349/10000000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(619151091279/5000000000000:ℚ),(1247358229387/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(16037271421/2500000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(410554148379/10000000000000:ℚ),(207576186457/5000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(34961916833/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(34961916833/1250000000000:ℚ),(283206855709/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(3/16:ℝ),(7/32:ℝ),(1:ℝ),(421/1000:ℝ),(8066792301/400000000000:ℝ),(160333207699/400000000000:ℝ),(511125181307/5000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(200569190099/2000000000000:ℚ),(31338935953/312500000000:ℚ)⟩) (x:=(63984000000000/145422219382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(1022250362613/10000000000000:ℚ),(511125181307/5000000000000:ℚ)⟩) (x:=(63984000000000/145422219382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R4

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (7/32:ℚ),(109/250:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(2286318027563/5000000000000:ℚ),(2290267831697/5000000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(6096848073501/10000000000000:ℚ),(244295235381/400000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(1650244854293/10000000000000:ℚ),(1656816394907/10000000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(3200474868933/10000000000000:ℚ),(3213219674971/10000000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(239023123823/2500000000000:ℚ),(192211249623/2000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(90651732887/400000000000:ℚ),(227805925479/1000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(241322022683/5000000000000:ℚ),(485881894881/10000000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(36772879647/250000000000:ℚ),(1480782917733/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(7993406073/5000000000000:ℚ),(1013468049/625000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(170525996231/10000000000000:ℚ),(172965213693/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(7/32:ℝ),(1/4:ℝ),(1:ℝ),(109/250:ℝ),(8066792301/400000000000:ℝ),(166333207699/400000000000:ℝ),(923073942173/10000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(452387924561/5000000000000:ℚ),(904775849123/10000000000000:ℚ)⟩) (x:=(63984000000000/150864219382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(230768485543/2500000000000:ℚ),(923073942173/10000000000000:ℚ)⟩) (x:=(63984000000000/150864219382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R5

end

section

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (1/4:ℚ),(463/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(5894225459999/5000000000000:ℚ),(5896369861123/5000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(5547506315293/5000000000000:ℚ),(11099049150349/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(2554811644179/5000000000000:ℚ),(1023439413597/2000000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(3270158904549/5000000000000:ℚ),(327500612351/500000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(1489129836677/5000000000000:ℚ),(2986227824589/10000000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(2324495354813/5000000000000:ℚ),(2330714399679/5000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(1936669671041/10000000000000:ℚ),(1943695472149/10000000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(3541338827047/10000000000000:ℚ),(444273250777/1250000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(580608018519/5000000000000:ℚ),(1166744378019/10000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(1281341833973/5000000000000:ℚ),(2574884144593/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(24725789981/400000000000:ℚ),(124390408263/2000000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(1720054955201/10000000000000:ℚ),(1730649158439/10000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(10012412763/625000000000:ℚ),(40416532243/2500000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(366168238191/5000000000000:ℚ),(739045161013/10000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(42450580567/5000000000000:ℚ),(690602803/80000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(1/4:ℝ),(5/16:ℝ),(1:ℝ),(463/1000:ℝ),(8066792301/400000000000:ℝ),(177133207699/400000000000:ℝ),(48442302133/625000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(151719539201/2000000000000:ℚ),(379298848003/5000000000000:ℚ)⟩) (x:=(63984000000000/160659819382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(775076834127/10000000000000:ℚ),(48442302133/625000000000:ℚ)⟩) (x:=(63984000000000/160659819382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R6

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (5/16:ℚ),(243/500:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(13766639690449/10000000000000:ℚ),(110210975909/80000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(12237013058177/10000000000000:ℚ),(12245663989889/10000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(6299433526401/10000000000000:ℚ),(19705807521/31250000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(7465995290549/10000000000000:ℚ),(7473609963519/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.split (-11/32:ℚ) (.tangent ⟨⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(3836440863859/10000000000000:ℚ),(3844557077803/10000000000000:ℚ)⟩,⟨(2599478332963/10000000000000:ℚ),(651803822043/2500000000000:ℚ)⟩,⟨(2728135725411/5000000000000:ℚ),(5467814510653/10000000000000:ℚ)⟩,⟨(4265810597683/10000000000000:ℚ),(1069626784891/2500000000000:ℚ)⟩,⟨(11025358047/200000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩)))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.split (-5/32:ℚ) (.tangent ⟨⟨(1078478136853/2000000000000:ℚ),(2699870992761/5000000000000:ℚ)⟩,⟨(1650244854293/10000000000000:ℚ),(1656816394907/10000000000000:ℚ)⟩,⟨(6766921643/10000000000:ℚ),(6776146805361/10000000000000:ℚ)⟩,⟨(3200474868933/10000000000000:ℚ),(3213219674971/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(912179044991/1250000000000:ℚ),(3651252885873/5000000000000:ℚ)⟩,⟨(239023123823/2500000000000:ℚ),(192211249623/2000000000000:ℚ)⟩,⟨(8193608263779/10000000000000:ℚ),(8199304726171/10000000000000:ℚ)⟩,⟨(90651732887/400000000000:ℚ),(227805925479/1000000000000:ℚ)⟩,⟨(64867558267/10000000000000:ℚ),(16216889567/2500000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(317345017949/10000000000000:ℚ),(39971195931/1250000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(564168920799/5000000000000:ℚ),(227391692407/2000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(0:ℚ),(1/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(5/16:ℝ),(3/8:ℝ),(1:ℝ),(243/500:ℝ),(8066792301/400000000000:ℝ),(186333207699/400000000000:ℝ),(134676140059/2000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(658285237609/10000000000000:ℚ),(65828523761/1000000000000:ℚ)⟩) (x:=(21328000000000/56334739794331:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(336690350147/5000000000000:ℚ),(134676140059/2000000000000:ℚ)⟩) (x:=(21328000000000/56334739794331:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R7

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (3/8:ℚ),(13/25:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(1594247116141/1000000000000:ℚ),(498716185803/312500000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(6712619436383/5000000000000:ℚ),(1679886099547/1250000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(7650936777693/10000000000000:ℚ),(478466066571/625000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(2110603249019/2500000000000:ℚ),(8447400899461/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(636002080483/2000000000000:ℚ),(3188057345779/10000000000000:ℚ)⟩,⟨(2036393852321/5000000000000:ℚ),(816173146159/2000000000000:ℚ)⟩,⟨(4845730137013/10000000000000:ℚ),(1214498036487/2500000000000:ℚ)⟩,⟨(2833243620621/5000000000000:ℚ),(5677726234149/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(6299433526401/10000000000000:ℚ),(19705807521/31250000000:ℚ)⟩,⟨(1789835530469/10000000000000:ℚ),(359328220887/2000000000000:ℚ)⟩,⟨(7465995290549/10000000000000:ℚ),(7473609963519/10000000000000:ℚ)⟩,⟨(134764087/400000000:ℚ),(3381912667171/10000000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(54774719547/1000000000000:ℚ),(551267902351/10000000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(1593446386823/10000000000000:ℚ),(1603688443201/10000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(530632257/1000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(42450580567/5000000000000:ℚ),(690602803/80000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(3/8:ℝ),(1/2:ℝ),(1:ℝ),(13/25:ℝ),(8066792301/400000000000:ℝ),(199933207699/400000000000:ℝ),(553701195131/10000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(270199633019/5000000000000:ℚ),(540399266039/10000000000000:ℚ)⟩) (x:=(63984000000000/181339419382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(55370119513/1000000000000:ℚ),(553701195131/10000000000000:ℚ)⟩) (x:=(63984000000000/181339419382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R8

open Set HlawkaDualHalfFarRational HlawkaDualTwoLightJointInterval HlawkaDualTwoLightJointPower
open HlawkaDualTwoLightJointPositiveRatio

namespace HlawkaDualTwoLightRatio093NearEndpointP0R9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 14000
set_option exponentiation.threshold 40000

private def angular : Params := ⟨1357,500,68,25,
  (1/2:ℚ),(599/1000:ℚ)⟩

private def trace : HlawkaDualTwoLightJointTangent.Cover :=
  .split (-1/4:ℚ) (.split (-5/8:ℚ) (.tangent ⟨⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(1:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩⟩) (.split (-7/16:ℚ) (.tangent ⟨⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(349082743161/1250000000000:ℚ),(2792661945289/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩⟩) (.tangent ⟨⟨(636002080483/2000000000000:ℚ),(3188057345779/10000000000000:ℚ)⟩,⟨(6299433526401/10000000000000:ℚ),(19705807521/31250000000:ℚ)⟩,⟨(4845730137013/10000000000000:ℚ),(1214498036487/2500000000000:ℚ)⟩,⟨(7465995290549/10000000000000:ℚ),(7473609963519/10000000000000:ℚ)⟩,⟨(1060753437123/10000000000000:ℚ),(265188359281/2500000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩⟩))) (.split (1/8:ℚ) (.split (-1/16:ℚ) (.tangent ⟨⟨(6299433526401/10000000000000:ℚ),(19705807521/31250000000:ℚ)⟩,⟨(636002080483/2000000000000:ℚ),(3188057345779/10000000000000:ℚ)⟩,⟨(7465995290549/10000000000000:ℚ),(7473609963519/10000000000000:ℚ)⟩,⟨(4845730137013/10000000000000:ℚ),(1214498036487/2500000000000:ℚ)⟩,⟨(232278591317/10000000000000:ℚ),(116139295659/5000000000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩⟩) (.tangent ⟨⟨(5435503703717/5000000000000:ℚ),(2718253676577/2500000000000:ℚ)⟩,⟨(1273386623991/10000000000000:ℚ),(63959438181/500000000000:ℚ)⟩,⟨(5270791470271/5000000000000:ℚ),(5271764706089/5000000000000:ℚ)⟩,⟨(2716558131181/10000000000000:ℚ),(21319812727/78125000000:ℚ)⟩,⟨(2697667199/5000000000000:ℚ),(5395334399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩⟩)) (.tangent ⟨⟨(20918066194793/10000000000000:ℚ),(10476112008987/5000000000000:ℚ)⟩,⟨(10533275903/1000000000000:ℚ),(53198018569/5000000000000:ℚ)⟩,⟨(15937574243651/10000000000000:ℚ),(1596359925179/1000000000000:ℚ)⟩,⟨(140443678707/2500000000000:ℚ),(567445531399/10000000000000:ℚ)⟩,⟨(35400856963/10000000000000:ℚ),(8850214241/2500000000000:ℚ)⟩,⟨(304813773519/2000000000000:ℚ),(381017216899/2500000000000:ℚ)⟩⟩))

noncomputable def profile : Window :=
  ⟨(1357/500:ℝ),(68/25:ℝ),(93/1000:ℝ),(47/100:ℝ),(1/2:ℝ),(1:ℝ),(1:ℝ),(599/1000:ℝ),(8066792301/400000000000:ℝ),(231533207699/400000000000:ℝ),(73668571539/2000000000000:ℝ),(342121891941/2687500000000000:ℝ),(10006708272391/5000000000000:ℝ)⟩

theorem checked : profile.Valid := by
  refine ⟨(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,?_,
    (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_,(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),(by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def]),?_⟩
  · exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num [profile,Window.rho,Window.arg,Window.epsilon,max_def])
  · have proof := (PowerBounds.sound (b:=⟨(50417451881/2500000000000:ℚ),(8066792301/400000000000:ℚ)⟩) (x:=(93/907:ℚ)) (n:=857) (d:=500) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.rho] at proof ⊢
    exact proof
  · have proof := (PowerBounds.sound (b:=⟨(358264645327/10000000000000:ℚ),(22391540333/625000000000:ℚ)⟩) (x:=(63984000000000/210000619382993:ℚ)) (n:=1000) (d:=357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(184171428847/5000000000000:ℚ),(73668571539/2000000000000:ℚ)⟩) (x:=(63984000000000/210000619382993:ℚ)) (n:=25) (d:=9) (by decide) (by unfold PowerBounds.valid; decide +kernel)).2
    norm_num [profile,Window.arg,Window.rho] at proof ⊢
    exact proof.trans (by norm_num)
  · have proof := (PowerBounds.sound (b:=⟨(10006708272391/5000000000000:ℚ),(20013416544783/10000000000000:ℚ)⟩) (x:=(3:ℚ)) (n:=857) (d:=1357) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
    norm_num [profile] at proof ⊢
    exact proof
  · intro p hp r hr rlower z
    have angle_pos : 0<angular.ratio := by decide +kernel
    have exp_pos : 2<angular.pLo := by norm_num [angular,Params.pLo]
    have ap : angular.pLo≤p := by simpa [Params.pLo,angular,profile] using hp.1
    have bp : p≤angular.pHi := by simpa [Params.pHi,angular,profile] using hp.2
    have half : (242838976879/400000000000:ℝ)≤(1/2:ℝ)^(Params.pHi angular-2) := by
      have proof := (PowerBounds.sound (b:=⟨(242838976879/400000000000:ℚ),(758871802747/1250000000000:ℚ)⟩) (x:=(1/2:ℚ)) (n:=18) (d:=25) (by decide) (by unfold PowerBounds.valid; decide +kernel)).1
      norm_num [Params.pHi,angular] at proof ⊢
      exact proof
    have checkedTrace : trace.check angular (-1) (1/2)=true := by decide +kernel
    have narrow (y : ℝ) (hy : y∈Icc (-1:ℝ) (1/2)) :=
      HlawkaDualTwoLightJointTangent.Cover.sound checkedTrace (by decide) (by decide) angle_pos exp_pos
        (by decide) (by decide) ap bp (by norm_num; exact hy)
    have base := whole_of_compact angle_pos exp_pos (by norm_num [angular,Params.pLo])
      (by norm_num) half (by norm_num [angular,Params.pLo]) ap bp narrow z
    have mono := joint_mono (b:=z) (show 2<p from exp_pos.trans_le ap)
      (show (0:ℝ)<angular.ratio by exact_mod_cast angle_pos)
      (by norm_num [angular,profile] at rlower ⊢; exact rlower)
    norm_num [angular,profile] at base mono ⊢
    exact base.trans mono


end HlawkaDualTwoLightRatio093NearEndpointP0R9

end

section

open Set HlawkaDualTwoLightJointPositiveRatio
open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaDualTwoLightRatio093NearEndpointGroupedVerified

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0

private theorem select {p w u v : ℝ} (hP : p∈Icc (1357/500:ℝ) (68/25:ℝ))
    (hHead : w≤(47/100:ℝ)) (hu : 0<u) (hv : 0<v) (hsum : u+v≤(93/1000:ℝ)) :
    ∃ D : Window, D.Valid ∧ p∈Icc D.lo D.hi ∧ w≤D.head ∧ D.pair u v := by
  let r := lightRatio u v
  have rRange : r∈Ioc (0:ℝ) 1 := lightRatio_mem hu hv
  by_cases rUp0 : r≤(1/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R0.profile,HlawkaDualTwoLightRatio093NearEndpointP0R0.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using rRange.1.le,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R0.profile] using rUp0⟩⟩⟩
  by_cases rUp1 : r≤(1/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R1.profile,HlawkaDualTwoLightRatio093NearEndpointP0R1.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using (le_of_not_ge rUp0),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R1.profile] using rUp1⟩⟩⟩
  by_cases rUp2 : r≤(5/32:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R2.profile,HlawkaDualTwoLightRatio093NearEndpointP0R2.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using (le_of_not_ge rUp1),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R2.profile] using rUp2⟩⟩⟩
  by_cases rUp3 : r≤(3/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R3.profile,HlawkaDualTwoLightRatio093NearEndpointP0R3.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using (le_of_not_ge rUp2),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R3.profile] using rUp3⟩⟩⟩
  by_cases rUp4 : r≤(7/32:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R4.profile,HlawkaDualTwoLightRatio093NearEndpointP0R4.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using (le_of_not_ge rUp3),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R4.profile] using rUp4⟩⟩⟩
  by_cases rUp5 : r≤(1/4:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R5.profile,HlawkaDualTwoLightRatio093NearEndpointP0R5.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using (le_of_not_ge rUp4),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R5.profile] using rUp5⟩⟩⟩
  by_cases rUp6 : r≤(5/16:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R6.profile,HlawkaDualTwoLightRatio093NearEndpointP0R6.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using (le_of_not_ge rUp5),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R6.profile] using rUp6⟩⟩⟩
  by_cases rUp7 : r≤(3/8:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R7.profile,HlawkaDualTwoLightRatio093NearEndpointP0R7.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using (le_of_not_ge rUp6),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R7.profile] using rUp7⟩⟩⟩
  by_cases rUp8 : r≤(1/2:ℝ)
  · exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R8.profile,HlawkaDualTwoLightRatio093NearEndpointP0R8.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using (le_of_not_ge rUp7),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R8.profile] using rUp8⟩⟩⟩
  exact ⟨HlawkaDualTwoLightRatio093NearEndpointP0R9.profile,HlawkaDualTwoLightRatio093NearEndpointP0R9.checked,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using hP.1,by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using hP.2⟩,
      by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using hHead,
      ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using hsum,
        ⟨by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using (le_of_not_ge rUp8),by simpa [HlawkaDualTwoLightRatio093NearEndpointP0R9.profile] using rRange.2⟩⟩⟩

theorem scalar {p : ℝ} (hP : p∈Icc (1357/500:ℝ) (68/25:ℝ))
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hW : ∑ i,w i=1) (hHead : w 0≤(47/100:ℝ))
    (hPair : w 2+w 3≤(93/1000:ℝ) ∨ w 1+w 3≤(93/1000:ℝ) ∨ w 2+w 1≤(93/1000:ℝ)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  rcases hPair with lower|lower|lower
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inl pair)
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 1) (hw 3) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inl pair))
  · obtain ⟨D,sound,span,head,pair⟩ := select hP hHead (hw 2) (hw 1) lower
    exact scalar_of_window sound span w hw hW head (.inr (.inr pair))


end HlawkaDualTwoLightRatio093NearEndpointGroupedVerified

end

section
namespace HlawkaDualTwoLightActivationScalar
theorem activation_lower : (27/10:ℝ)≤Real.log 3/Real.log (3/2) := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^27 by positivity)
    (show (3/2:ℝ)^27<(3:ℝ)^10 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  linarith only [h]

end HlawkaDualTwoLightActivationScalar

end


open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction


theorem solution :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤(16/5:ℝ) →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
        cap < 2*(1-w 0) →
        (∀ i, cap < 1+2*w i) →
        ¬((11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))) →
        ¬(p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ¬(p≤(11/4:ℝ) ∧
          ((w 2+w 3≤11/200 ∨ w 1+w 3≤11/200 ∨ w 2+w 1≤11/200) ∨
            ((197/400:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/25:ℝ)≤w i/(1-w 0)))) →
        ¬((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ¬(p≤(11/4:ℝ) ∧ (47/100:ℝ)≤w 0 ∧ ∀ i : Fin 4, i≠0 → (3/50:ℝ)≤w i) →
        ¬(p≤(11/4:ℝ) ∧ ((w 2+w 3≤17/250 ∨ w 1+w 3≤17/250 ∨ w 2+w 1≤17/250) ∨
            (w 0≤47/100 ∧ (((w 2+w 3≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 2+w 3≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 1+w 3≤2/25 ∧ (1/50:ℝ)≤w 1 ∧ (1/50:ℝ)≤w 3) ∨
                  (w 1+w 3≤16/125 ∧ (1/25:ℝ)≤w 1 ∧ (1/25:ℝ)≤w 3)) ∨
                ((w 2+w 1≤2/25 ∧ (1/50:ℝ)≤w 2 ∧ (1/50:ℝ)≤w 1) ∨
                  (w 2+w 1≤16/125 ∧ (1/25:ℝ)≤w 2 ∧ (1/25:ℝ)≤w 1)))))) →
        ¬(w 0≤47/100 ∧
          (((11/4:ℝ)≤p ∧ (w 2+w 3≤13/100 ∨ w 1+w 3≤13/100 ∨ w 2+w 1≤13/100)) ∨
           ((68/25:ℝ)≤p ∧ p≤11/4 ∧ (w 2+w 3≤21/200 ∨ w 1+w 3≤21/200 ∨ w 2+w 1≤21/200)))) →
        (((14/5:ℝ)≤p ∧ w 0≤49/100 ∧
          (w 2+w 3≤59/500 ∨ w 1+w 3≤59/500 ∨ w 2+w 1≤59/500)) ∨
         ((1357/500:ℝ)≤p ∧ p≤68/25 ∧ w 0≤47/100 ∧
          (w 2+w 3≤93/1000 ∨ w 1+w 3≤93/1000 ∨ w 2+w 1≤93/1000))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU320 w hw mass half hLight _ q K cap _ hCapW _ _ _ _ _ _ _ cut
  have hp₀ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp
  have hp₁ : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp₁])).2 (by linarith)
  have hK := one_le_cyclicConstant hp₁
  have hinv : 1/cyclicConstant p≤1 := (div_le_iff₀ (zero_lt_one.trans_le hK)).2
    (by simpa only [one_mul] using hK)
  have positive := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [half]) (sub_nonneg.mpr hinv))
  have limit := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0) half.le
  have cap_one : (1:ℝ)≤cap := (show (1:ℝ)≤1+(p/(p-1))*((1-2*w 0)*(1-1/cyclicConstant p)) by
    linarith only [positive]).trans limit
  have weights (i : Fin 4) : 0<w i := by linarith only [cap_one,hCapW i]
  rcases cut with ⟨hpL,hHead,pairs⟩ | ⟨hpL,hpU,hHead,pairs⟩
  · exact HlawkaDualTwoLightRatio118Head49V2GroupedVerified.scalar ⟨hpL,hpU320⟩ w weights mass hHead pairs
  · exact HlawkaDualTwoLightRatio093NearEndpointGroupedVerified.scalar ⟨hpL,hpU⟩ w weights mass hHead pairs

#print axioms solution
