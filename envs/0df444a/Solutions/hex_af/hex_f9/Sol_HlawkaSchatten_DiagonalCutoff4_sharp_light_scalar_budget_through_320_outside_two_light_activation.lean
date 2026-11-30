-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light_activation
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:42:42.020019+00:00
-- url     : https://prove2.me/submissions/1ad1bf56-cff7-49f7-8095-342a0b4c295d

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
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



end HlawkaDualInterpolation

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

theorem divergence_upper {p b h : ℝ} (hp : 2<p) :
    divergence p b h≤(p*(p-1)/2)*h^2*(|b|+|h|)^(p-2) := by
  let M := p*(p-1)*h^2*(|b|+|h|)^(p-2)
  have continuous : ContinuousOn (fun x : ℝ ↦ |b+h*x|^p) (Icc 0 1) :=
    fun _ _ ↦ (line_deriv hp).continuousAt.continuousWithinAt
  have bound (x : ℝ) (hx : x ∈ interior (Icc (0:ℝ) 1)) :
      p*(p-1)*h^2*|b+h*x|^(p-2)≤M := by
    have ht := interior_subset hx
    have ab : |b+h*x|≤ |b|+|h| := calc
      _ ≤ |b|+|h*x| := abs_add_le ..
      _ = |b| + |h| * x := by rw [abs_mul,abs_of_nonneg ht.1]
      _ ≤ _ := add_le_add (le_refl |b|) (mul_le_of_le_one_right (abs_nonneg h) ht.2)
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
    show p*(p-1)*h^2*(|b|+|h|)^(p-2)/2=(p*(p-1)/2)*h^2*(|b|+|h|)^(p-2) by ring]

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

open HlawkaTwoPlusTwo HlawkaDualTwoLight HlawkaDualTwoLightPower

namespace HlawkaDualTwoLightHeavy

set_option autoImplicit false

private theorem aligned_perspective {p X U m M : ℝ} (hp : 2<p) (hm : 0<m)
    (hmM : m≤M) (hM : 1≤M) (hAlign : 0≤X*U) :
    (1/M)^(p-1)*U^2*(|X|+|U|)^(p-2)≤perspective (divergence p X) m U := by
  have M₀ : 0<M := zero_lt_one.trans_le hM
  have e₀ : 0≤p-2 := by linarith
  have iM : 0≤1/M := by positivity
  have ir : 1/M≤1/m := one_div_le_one_div_of_le hm hmM
  have r₀ : 1/M≤1 := (div_le_iff₀ M₀).2 (by linarith)
  have shift : 0≤X*(U/m) := by rw [← mul_div_assoc]; exact div_nonneg hAlign hm.le
  have D := divergence_aligned_lower hp shift
  have uterm : (1/M)*(|X|+|U|)≤ |X|+|U/m| := by
    have x := mul_le_of_le_one_left (abs_nonneg X) r₀
    have u := mul_le_mul_of_nonneg_right ir (abs_nonneg U)
    rw [abs_div,abs_of_pos hm,show |U|/m=(1/m)*|U| by ring]
    nlinarith only [x,u]
  have powers := Real.rpow_le_rpow (mul_nonneg iM (add_nonneg (abs_nonneg X) (abs_nonneg U))) uterm e₀
  have c₀ : 0≤(1/M)*U^2 := mul_nonneg iM (sq_nonneg U)
  have cu : (1/M)*U^2≤m*(U/m)^2 := by
    have r := mul_le_mul_of_nonneg_right ir (sq_nonneg U)
    have eq : (1/m)*U^2=m*(U/m)^2 := by field_simp [hm.ne']
    rwa [eq] at r
  have norm : (1/M)^(p-1)=(1/M)*(1/M)^(p-2) := by
    rw [show p-1=(1:ℝ)+(p-2) by ring,Real.rpow_add (one_div_pos.mpr M₀),Real.rpow_one]
  have prod := mul_le_mul cu powers
    (Real.rpow_nonneg (mul_nonneg iM (add_nonneg (abs_nonneg X) (abs_nonneg U))) _)
    (mul_nonneg hm.le (sq_nonneg _))
  rw [Real.mul_rpow iM (add_nonneg (abs_nonneg X) (abs_nonneg U))] at prod
  have tail := mul_le_mul_of_nonneg_left D hm.le
  unfold perspective
  rw [norm]
  nlinarith only [prod,tail]

theorem heavy_aligned_lower {p X U δ M κ : ℝ} (hp : 2<p) (hδ : |δ|<1)
    (hM : 1≤M) (hMass : 1+|δ|≤M) (hκ : κ≤(1/M)^(p-1)) :
    (κ/2)*U^2*(|X|+|U|)^(p-2)≤heavy (divergence p X) δ U := by
  have m₁ : 0<1+δ := by linarith only [(abs_lt.mp hδ).1]
  have m₂ : 0<1-δ := by linarith only [(abs_lt.mp hδ).2]
  have hm₁ : 1+δ≤M := by linarith only [hMass,le_abs_self δ]
  have hm₂ : 1-δ≤M := by linarith only [hMass,neg_le_abs δ]
  have bound := mul_le_mul_of_nonneg_right hκ
    (mul_nonneg (sq_nonneg U) (Real.rpow_nonneg (add_nonneg (abs_nonneg X) (abs_nonneg U)) (p-2)))
  unfold heavy
  by_cases h : 0≤X*U
  · have first := aligned_perspective hp m₁ hm₁ hM h
    have second : 0≤perspective (divergence p X) (1-δ) (-U) :=
      mul_nonneg m₂.le (divergence_nonneg hp)
    nlinarith only [first,second,bound]
  · have second := aligned_perspective hp m₂ hm₂ hM (X := X) (U := -U)
      (by rw [mul_neg]; linarith only [lt_of_not_ge h])
    rw [neg_sq,abs_neg] at second
    have first : 0≤perspective (divergence p X) (1+δ) U :=
      mul_nonneg m₁.le (divergence_nonneg hp)
    nlinarith only [first,second,bound]

private theorem abs_signed_power {r t : ℝ} (hr : 0<r) : |signedPower r t|=|t|^r := by
  rcases le_or_gt 0 t with ht | ht
  · rw [signedPower,if_pos ht,abs_of_nonneg (Real.rpow_nonneg ht _),abs_of_nonneg ht]
  · rw [signedPower_of_nonpos hr ht.le,abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr ht.le) _),
      abs_of_neg ht]

theorem heavy_completes_square {p X U δ lam H : ℝ} (hp : 2<p) (hpU : p≤11/4)
    (hδ : |δ|≤1) (hlam : 0≤lam) (hlamU : lam≤3/25)
    (hH : (49/100)*U^2*(|X|+|U|)^(p-2)≤H) :
    lam*|δ*X+U|^p≤H+(lam*|δ|^p+(5/4)*lam^2*p^2*|δ|^(2*p-2))*|X|^p := by
  have pp : 0<p := by linarith
  have e : 0<p-2 := by linarith
  have r : 0<p-1 := by linarith
  have Curv : p*(p-1)/2≤77/32 := by
    have h := mul_le_mul hpU (show p-1≤7/4 by linarith) r.le (by norm_num : (0:ℝ)≤11/4)
    norm_num at h
    linarith only [h]
  have cPos : 0≤p*(p-1)/2 := div_nonneg (mul_nonneg pp.le r.le) (by norm_num)
  have y := mul_le_of_le_one_left (abs_nonneg X) hδ
  have bd : |δ*X|+|U|≤ |X|+|U| := by rw [abs_mul]; exact add_le_add y le_rfl
  have pow := Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _)) bd e.le
  have hD := divergence_upper (b := δ*X) (h := U) hp
  have hTop := mul_le_mul (mul_le_mul_of_nonneg_right Curv (sq_nonneg U)) pow
    (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (p-2))
    (mul_nonneg (by norm_num : (0:ℝ)≤77/32) (sq_nonneg U))
  have hUpper := mul_le_mul_of_nonneg_left (hD.trans hTop) hlam
  unfold divergence at hUpper
  rw [abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)] at hUpper
  have lin := le_abs_self (signedPower (p-1) (δ*X)*U)
  rw [abs_mul,abs_signed_power r,abs_mul,Real.mul_rpow (abs_nonneg δ) (abs_nonneg X)] at lin
  have hLin := mul_le_mul_of_nonneg_left lin (mul_nonneg hlam pp.le)
  have cH : lam*(77/32)+1/5≤49/100 := by linarith only [hlamU]
  have cu := mul_le_mul_of_nonneg_right cH
    (mul_nonneg (sq_nonneg U) (Real.rpow_nonneg (add_nonneg (abs_nonneg X) (abs_nonneg U)) (p-2)))
  have rH := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg X) (by linarith only [abs_nonneg U] : |X|≤ |X|+|U|) e.le)
    (mul_nonneg (by norm_num : (0:ℝ)≤1/5) (sq_nonneg U))
  let T := lam*p*|δ|^(p-1)
  have x1 : |X|^(p-2)*|X| = |X|^(p-1) := by
    nth_rw 2 [← Real.rpow_one |X|]
    rw [← Real.rpow_add_of_nonneg (abs_nonneg X) e.le zero_le_one,show p-2+(1:ℝ)=p-1 by ring]
  have x2 : |X|^(p-2)*|X|^2 = |X|^p := by
    rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg X) e.le (by norm_num),show p-2+(2:ℝ)=p by ring]
  have t2 : T^2=lam^2*p^2*|δ|^(2*p-2) := by
    dsimp [T]
    rw [mul_pow,mul_pow,← Real.rpow_two (|δ|^(p-1)),← Real.rpow_mul (abs_nonneg δ)]
    congr 2
    ring
  have comp : T*|X|^(p-1)*|U|≤(1/5)*U^2*|X|^(p-2)+(5/4)*T^2*|X|^p := by
    have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤1/5) (Real.rpow_nonneg (abs_nonneg X) (p-2)))
      (sq_nonneg (|U|-(5/2)*T*|X|))
    have h₁ := congrArg (fun z : ℝ ↦ T * |U| * z) x1
    have h₂ := congrArg (fun z : ℝ ↦ T^2*z) x2
    have h₃ := congrArg (fun z : ℝ ↦ (1/5)*|X|^(p-2)*z) (sq_abs U)
    nlinarith only [h,h₁,h₂,h₃]
  rw [t2] at comp
  dsimp [T] at comp
  nlinarith only [hUpper,hLin,cu,hH,rH,comp]


end HlawkaDualTwoLightHeavy

end

section

namespace HlawkaDualTwoLightActivationBounds

set_option autoImplicit false

private theorem upper_rpow (m n : ℕ) (hn : 0<n) {x y e : ℝ}
    (hx : 0≤x) (hy : 0≤y) (he : e*(n:ℝ)=(m:ℝ)) (h : x^m≤y^n) : x^e≤y := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (show 0<(n:ℝ) by exact_mod_cast hn)).1
  rw [← Real.rpow_mul hx,he,Real.rpow_natCast,Real.rpow_natCast]
  exact h

private theorem lower_rpow (m n : ℕ) (hn : 0<n) {x y e : ℝ}
    (hx : 0≤x) (hy : 0≤y) (he : e*(n:ℝ)=(m:ℝ)) (h : y^n≤x^m) : y≤x^e := by
  apply (Real.rpow_le_rpow_iff hy (Real.rpow_nonneg hx _) (show 0<(n:ℝ) by exact_mod_cast hn)).1
  rw [← Real.rpow_mul hx,he,Real.rpow_natCast,Real.rpow_natCast]
  exact h

theorem aligned_constant {p : ℝ} (hp : p≤11/4) : (49/50:ℝ)≤(99/100:ℝ)^(p-1) := by
  have h : (49/50:ℝ)≤(99/100:ℝ)^(7/4:ℝ) :=
    lower_rpow 7 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact h.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith))

theorem bregman_constants {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) :
    (59/200:ℝ)≤(2:ℝ)^(2-p)/2 ∧ (1/2:ℝ)≤p*(p-1)*(7/32)*(1/2:ℝ)^(p-2) := by
  have h : (59/100:ℝ)≤(1/2:ℝ)^(3/4:ℝ) :=
    lower_rpow 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/2)
    (by norm_num : (1/2:ℝ)≤1) (show p-2≤3/4 by linarith)
  have lo := h.trans e
  have hbase : (1/2:ℝ)^(p-2)=(2:ℝ)^(2-p) := by
    rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),← Real.rpow_neg (by norm_num),show -(p-2)=2-p by ring]
  have mul := mul_le_mul hp₀ (show (17/10:ℝ)≤p-1 by linarith) (by norm_num : (0:ℝ)≤17/10)
    (by linarith : 0≤p)
  have prod := mul_le_mul mul lo (by norm_num : (0:ℝ)≤59/100) (by linarith only [mul])
  constructor
  · rw [hbase] at lo
    linarith only [lo]
  · nlinarith only [prod]

theorem rho_controls {p ρ : ℝ} (hp : (27/10:ℝ)≤p) (hr : 0<ρ) (hρ : ρ≤1/99) :
    ρ^(p-1)≤1/500 ∧ ρ^(p-2)≤1/24 := by
  have hρ₁ : ρ≤1 := by linarith
  constructor
  · have a : (1/99:ℝ)^(17/10:ℝ)≤1/500 :=
      upper_rpow 17 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_ge hr hρ₁ (show 17/10≤p-1 by linarith)).trans
      ((Real.rpow_le_rpow hr.le hρ (by norm_num : (0:ℝ)≤17/10)).trans a)
  · have a : (1/99:ℝ)^(7/10:ℝ)≤1/24 :=
      upper_rpow 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (Real.rpow_le_rpow_of_exponent_ge hr hρ₁ (show 7/10≤p-2 by linarith)).trans
      ((Real.rpow_le_rpow hr.le hρ (by norm_num : (0:ℝ)≤7/10)).trans a)

theorem quadratic_light_absorbs {p ρ : ℝ} (hp : p≤11/4) (hρ₀ : 0<ρ) (hρ : ρ≤1/99) :
    (5/2:ℝ)≤(1/(8*ρ))*(1/4:ℝ)^(p-2) := by
  have a : (20/99:ℝ)≤(1/4:ℝ)^(3/4:ℝ) :=
    lower_rpow 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (1/4:ℝ)≤1) (show p-2≤3/4 by linarith)
  have c : (99/8:ℝ)≤1/(8*ρ) := by
    apply (le_div_iff₀ (by positivity : 0<8*ρ)).2
    nlinarith only [hρ]
  have h := mul_le_mul c (a.trans b) (by norm_num : (0:ℝ)≤20/99) (by positivity : 0≤1/(8*ρ))
  nlinarith only [h]

theorem light_loss_cap {p ρ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hr : 0<ρ) (hρ : ρ≤1/99) :
    (1-2/p)*(5/2)*(5/(p*((29/100)*ρ^(1-p))))^(2/(p-2))≤(11/520)*ρ^p := by
  have pp : 0<p := by linarith
  have pe : 0<p-2 := by linarith
  have hρ₁ : ρ≤1 := by linarith
  let e := 2/(p-2)
  let ν := 2*(p-1)/(p-2)
  have he : 0≤e := by dsimp [e]; positivity
  have hν : 23/12≤ν-p := by
    have x := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) pe (show p-2≤3/4 by linarith)
    have eq : ν=2+2/(p-2) := by dsimp [ν]; field_simp [pe.ne'] <;> ring
    rw [eq]
    norm_num at x
    linarith only [x,hp₁]
  have a : (1/99:ℝ)^(23/12:ℝ)≤1/6500 :=
    upper_rpow 23 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have rBound : ρ^(ν-p)≤1/6500 :=
    (Real.rpow_le_rpow_of_exponent_ge hr hρ₁ hν).trans
      ((Real.rpow_le_rpow hr.le hρ (by norm_num : (0:ℝ)≤23/12)).trans a)
  have rBound' : ρ^ν≤(1/6500)*ρ^p := by
    have h := mul_le_mul_of_nonneg_right rBound (Real.rpow_nonneg hr.le p)
    rw [← Real.rpow_add hr,show ν-p+p=ν by ring] at h
    exact h
  have c : (32/5:ℝ)^(20/7:ℝ)≤(275/2)/(15/22) :=
    upper_rpow 20 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have base : 5/(p*(29/100))≤32/5 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hp₀])
  have ex : e≤20/7 := (div_le_iff₀ pe).2 (by nlinarith only [hp₀])
  have u : (5/(p*(29/100)))^e≤(275/2)/(15/22) :=
    ((Real.rpow_le_rpow (by positivity) base he).trans
       (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤32/5) ex)).trans c
  have coeff : (1-2/p)*(5/2)≤15/22 := by
    have v := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) pp hp₁
    norm_num at v
    linarith only [v]
  have eq : 5/(p*((29/100)*ρ^(1-p)))=(5/(p*(29/100)))*ρ^(p-1) := by
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hr.le]
    field_simp [pp.ne',(Real.rpow_pos_of_pos hr (p-1)).ne']
  rw [eq,Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),← Real.rpow_mul hr.le]
  change (1-2/p)*(5/2)*((5/(p*(29/100)))^e*ρ^((p-1)*e))≤(11/520)*ρ^p
  rw [show (p-1)*e=ν by dsimp [e,ν]; ring]
  have C := mul_le_mul coeff u (Real.rpow_nonneg (by positivity : 0≤5/(p*(29/100))) e)
    (by norm_num : (0:ℝ)≤15/22)
  have D := mul_le_mul (show (1-2/p)*(5/2)*(5/(p*(29/100)))^e≤275/2 by nlinarith only [C])
    rBound' (Real.rpow_nonneg hr.le ν) (by norm_num : (0:ℝ)≤275/2)
  nlinarith only [D]


end HlawkaDualTwoLightActivationBounds

end

section

open HlawkaDualTwoLightHeavy HlawkaDualTwoLightActivationBounds

namespace HlawkaDualTwoLightActivationBalance

set_option autoImplicit false

private theorem delta_power {p ρ θ δ : ℝ} (hp : 2<p) (hρ : 0<ρ)
    (hθ₀ : 0≤θ) (hθ₁ : θ≤1) (hδ : |δ|=(1-θ)*ρ) : |δ|^p≤(1-θ)*ρ^p := by
  have a₀ : 0≤1-θ := sub_nonneg.mpr hθ₁
  have h : (1-θ)^p≤1-θ := by
    rcases a₀.eq_or_lt with h | h
    · rw [← h,Real.zero_rpow (by linarith : p≠0)]
    · have t := Real.rpow_le_rpow_of_exponent_ge h (by linarith) (show 1≤p by linarith)
      simpa only [Real.rpow_one] using t
  rw [hδ,Real.mul_rpow a₀ hρ.le]
  exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hρ.le p)

private theorem delta_cross {p ρ θ δ : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hρ₀ : 0<ρ) (hρ : ρ≤1/99) (hθ₀ : 0≤θ) (hδ : |δ|≤ρ) :
    let ell := (3/25:ℝ)*θ
    (5/4)*ell^2*p^2*|δ|^(2*p-2)≤(θ/20)*ell*ρ^p := by
  let ell := (3/25:ℝ)*θ
  have pp : 0<p := by linarith
  have h := Real.rpow_le_rpow (abs_nonneg δ) hδ (show 0≤2*p-2 by linarith)
  have r : ρ^(2*p-2)=ρ^p*ρ^(p-2) := by
    rw [← Real.rpow_add hρ₀,show p+(p-2)=2*p-2 by ring]
  rw [r] at h
  have p₂ : p^2≤(11/4:ℝ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hp₁) (show 0≤p+11/4 by linarith)]
  have hR := (rho_controls hp₀ hρ₀ hρ).2
  have cross := mul_le_mul p₂ hR (Real.rpow_nonneg hρ₀.le _) (by norm_num)
  have cmp : (5/4)*(3/25)*p^2*ρ^(p-2)≤1/20 := by nlinarith only [cross]
  have one := mul_le_mul_of_nonneg_left h (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤5/4)
    (sq_nonneg ell)) (sq_nonneg p))
  have ell₀ : 0≤ell := mul_nonneg (by norm_num) hθ₀
  have two := mul_le_mul_of_nonneg_right cmp
    (mul_nonneg (mul_nonneg hθ₀ ell₀) (Real.rpow_nonneg hρ₀.le p))
  change (5/4)*ell^2*p^2*|δ|^(2*p-2)≤_
  dsimp only [ell] at one two ⊢
  nlinarith only [one,two]

private theorem small_total_power {p ρ X G : ℝ} (hp : 2<p) (hρ : 0<ρ)
    (h : |G|≤ρ*|X|/4) : |G|^p≤(1/16)*ρ^p*|X|^p := by
  have first := Real.rpow_le_rpow (abs_nonneg G) h (show 0≤p by linarith)
  rw [show ρ*|X|/4=ρ * |X| * (1/4) by ring,Real.mul_rpow (by positivity) (by norm_num),
    Real.mul_rpow hρ.le (abs_nonneg X)] at first
  have c : (1/4:ℝ)^p≤1/16 := by
    have a := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<1/4)
      (by norm_num : (1/4:ℝ)≤1) hp.le
    rw [Real.rpow_two] at a
    norm_num at a
    exact a
  have b := mul_le_mul_of_nonneg_left c (mul_nonneg (Real.rpow_nonneg hρ.le p)
    (Real.rpow_nonneg (abs_nonneg X) p))
  nlinarith only [first,b]

theorem activation_balance {p ρ θ ε δ X G H P R reserve : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ₀ : 0<ρ) (hρ : ρ≤1/99)
    (hθ₀ : 0≤θ) (hθ₁ : θ≤1) (hε : 0≤ε) (hδ : |δ|=(1-θ)*ρ)
    (hH : (49/100)*(G-δ*X)^2*(|X|+|G-δ*X|)^(p-2)≤H)
    (hReserve : (1-θ/200)*((3/25)*ε*θ*ρ^p)≤reserve)
    (hP : P≤R+ε*(11/520)*ρ^p*|X|^p) (hPG : ρ*|X|/4≤ |G| → P≤R) :
    (3/25)*ε*θ*|G|^p+P≤ε*H+R+reserve*|X|^p := by
  let ell := (3/25:ℝ)*θ
  let lam := ε*ell
  let T := ρ^p*|X|^p
  let U := G-δ*X
  change (49/100)*U^2*(|X|+|U|)^(p-2)≤H at hH
  have hp : 2<p := by linarith
  have e₀ : 0≤p-2 := by linarith
  have hEll : 0≤ell := mul_nonneg (by norm_num) hθ₀
  have ellU : ell≤3/25 := by dsimp [ell]; linarith only [hθ₁]
  have hLam : 0≤lam := mul_nonneg hε hEll
  have hT : 0≤T := mul_nonneg (Real.rpow_nonneg hρ₀.le p) (Real.rpow_nonneg (abs_nonneg _) p)
  have hX : 0≤ |X|^p := Real.rpow_nonneg (abs_nonneg _) p
  have hρp : 0≤ρ^p := Real.rpow_nonneg hρ₀.le p
  have hδρ : |δ|≤ρ := by
    rw [hδ]
    exact mul_le_of_le_one_left hρ₀.le (by linarith only [hθ₀])
  have hδ₁ : |δ|≤1 := hδρ.trans (hρ.trans (by norm_num))
  have hReserve' : (1-θ/200)*(lam*ρ^p)≤reserve := by dsimp [lam,ell]; nlinarith only [hReserve]
  have reserve₀ : 0≤reserve := (mul_nonneg (by linarith only [hθ₁]) (mul_nonneg hLam hρp)).trans hReserve'
  have hW : 0≤H := (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤49/100) (sq_nonneg U))
    (Real.rpow_nonneg (add_nonneg (abs_nonneg X) (abs_nonneg U)) (p-2))).trans hH
  rw [show (3/25:ℝ)*ε*θ=lam by dsimp [lam,ell]; ring]
  by_cases hG : ρ*|X|/4≤ |G|
  · have hL := hPG hG
    have raw := heavy_completes_square (X := X) (U := U) (δ := δ) (H := H)
      hp hp₁ hδ₁ hEll ellU hH
    rw [show δ*X+U=G by dsimp [U]; ring] at raw
    have m := mul_le_mul_of_nonneg_left (delta_power hp hρ₀ hθ₀ hθ₁ hδ) hEll
    have n : (5/4)*ell^2*p^2*|δ|^(2*p-2)≤(θ/20)*ell*ρ^p :=
      delta_cross hp₀ hp₁ hρ₀ hρ hθ₀ hδρ
    have cost : ell*|δ|^p+(5/4)*ell^2*p^2*|δ|^(2*p-2)≤((1-θ)+θ/20)*(ell*ρ^p) := by
      nlinarith only [m,n]
    have c := mul_le_mul_of_nonneg_right cost hX
    have pay : ell*|G|^p≤H+((1-θ)+θ/20)*(ell*ρ^p)*|X|^p := by
      nlinarith only [raw,c]
    have t := mul_le_mul_of_nonneg_left pay hε
    have remain : ((1-θ)+θ/20)*(lam*ρ^p)≤reserve :=
      (mul_le_mul_of_nonneg_right (by linarith only [hθ₀]) (mul_nonneg hLam hρp)).trans hReserve'
    have rr := mul_le_mul_of_nonneg_right remain hX
    dsimp only [lam] at rr ⊢
    nlinarith only [hL,t,rr]
  have power := small_total_power hp hρ₀ (le_of_not_ge hG)
  have pay := mul_le_mul_of_nonneg_left power hLam
  by_cases hθ : (1/4:ℝ)≤θ
  · have lamL : (3/100)*ε≤lam := by
      dsimp [lam,ell]
      nlinarith only [mul_le_mul_of_nonneg_left hθ hε]
    have gain : (199/200)*(lam*ρ^p)≤reserve :=
      (mul_le_mul_of_nonneg_right (by linarith only [hθ₁]) (mul_nonneg hLam hρp)).trans hReserve'
    have first := mul_le_mul_of_nonneg_right gain hX
    have second := mul_le_mul_of_nonneg_right lamL hT
    have third := mul_nonneg hε hW
    have margin := mul_nonneg hε hT
    dsimp only [T] at second margin
    nlinarith only [first,second,third,margin,pay,hP]
  · have lamU : lam≤(3/100)*ε := by
      dsimp [lam,ell]
      nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hθ) hε]
    have t : ρ*|X|/2≤ |U| := by
      have htri := abs_add_le G (-U)
      rw [show G + -U=δ*X by dsimp [U]; ring,abs_neg,abs_mul,hδ] at htri
      have hTail := mul_le_mul_of_nonneg_right (le_of_not_ge hθ) (mul_nonneg hρ₀.le (abs_nonneg X))
      nlinarith only [htri,hTail,lt_of_not_ge hG]
    have U₂ : (ρ*|X|/2)^2≤U^2 := by
      have h := mul_le_mul t t (by positivity : 0≤ρ*|X|/2) (abs_nonneg U)
      nlinarith only [h,sq_abs U]
    have rpow₁ := Real.rpow_le_rpow (abs_nonneg X) (by linarith only [abs_nonneg U] : |X|≤|X|+|U|) e₀
    have part := mul_le_mul U₂ rpow₁ (Real.rpow_nonneg (abs_nonneg X) (p-2)) (sq_nonneg U)
    have xPow : |X|^2*|X|^(p-2)=|X|^p := by
      rw [← Real.rpow_two,← Real.rpow_add_of_nonneg (abs_nonneg X) (by norm_num) e₀,
        show (2:ℝ)+(p-2)=p by ring]
    have hH' : (49/400)*ρ^2*|X|^p≤H := by
      have q := congrArg (fun z : ℝ ↦ ρ^2*z) xPow
      nlinarith only [part,hH,q]
    have hρc : ρ^p≤ρ^2 := by
      have t := Real.rpow_le_rpow_of_exponent_ge hρ₀ (by linarith only [hρ] : ρ≤1) hp.le
      simpa only [Real.rpow_two] using t
    have hh₀ := mul_le_mul_of_nonneg_right hρc hX
    have hs : (49/400)*T≤H := by dsimp [T]; nlinarith only [hh₀,hH']
    have hk := mul_le_mul_of_nonneg_left hs hε
    have term := mul_le_mul_of_nonneg_right lamU hT
    have rr := mul_nonneg reserve₀ hX
    have pos := mul_nonneg hε hT
    dsimp only [T] at hk term pos
    nlinarith only [hk,term,rr,pos,pay,hP]


end HlawkaDualTwoLightActivationBalance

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

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightPositiveCap HlawkaDualTwoLightActivationBounds HlawkaDualTwoLightIntegral

namespace HlawkaDualTwoLightActivationLight

set_option autoImplicit false

private theorem light_quadratic {p g η V : ℝ} (hp : 2<p) (hη : |η|<1)
    (hC : (1/2:ℝ)≤p*(p-1)*(7/32)*(1/2:ℝ)^(p-2)) :
    let ε := 1-|η|
    (ε/4)*|g|^(p-2)*(V/ε)^2≤heavy (divergence p g) η V := by
  let ε := 1-|η|
  have hE : 0<ε := sub_pos.mpr hη
  change (ε/4)*|g|^(p-2)*(V/ε)^2≤_
  have piece (x : ℝ) : (ε/2)*|g|^(p-2)*(x/ε)^2≤perspective (divergence p g) ε x := by
    have h := mul_le_mul_of_nonneg_left (divergence_base_quadratic (b := g) (h := x/ε) hp hC) hE.le
    unfold perspective
    nlinarith only [h]
  unfold heavy
  rcases le_or_gt 0 η with h | h
  · have hd : 1-η=ε := by simp [ε,abs_of_nonneg h]
    rw [hd]
    have a : 0≤perspective (divergence p g) (1+η) V :=
      mul_nonneg (by linarith) (divergence_nonneg hp)
    have b := piece (-V)
    rw [neg_div,neg_sq] at b
    nlinarith only [a,b]
  · have hd : 1+η=ε := by simp [ε,abs_of_neg h]
    rw [hd]
    have a := piece V
    have b : 0≤perspective (divergence p g) (1-η) (-V) :=
      mul_nonneg (by linarith) (divergence_nonneg hp)
    nlinarith only [a,b]

theorem activation_light_cost {p ρ δ η X G V : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hρ₀ : 0<ρ) (hρ : ρ≤1/99) (hη : |η|<1) :
    let ε := 1-|η|
    let R := ρ^(1-p)*heavy (divergence p (-G)) η V
    let P := ε*paired (divergence p X) δ 0 (V/ε)
    P≤R+ε*(11/520)*ρ^p*|X|^p ∧ (ρ*|X|/4≤ |G| → P≤R) := by
  let ε := 1-|η|
  let v := V/ε
  let R := ρ^(1-p)*heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 v
  let A := (5/2:ℝ)
  let B := (29/100:ℝ)*ρ^(1-p)
  change P≤R+ε*(11/520)*ρ^p*|X|^p ∧ (ρ*|X|/4≤ |G| → P≤R)
  have hp : 2<p := by linarith
  have hE : 0<ε := sub_pos.mpr hη
  have hB : 0<B := mul_pos (by norm_num) (Real.rpow_pos_of_pos hρ₀ _)
  have e₀ : 0≤p-2 := by linarith
  have hP : P≤ε*(A*(|X|^(p-2)*v^2+|v|^p)) := by
    have hc : (2:ℝ)^(p-3)≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have hCurv : (p*(p-1)/2)*1≤A := by
      have h := mul_le_mul hp₁ (show p-1≤7/4 by linarith) (by linarith : 0≤p-1)
        (by norm_num : (0:ℝ)≤11/4)
      dsimp [A]
      nlinarith only [h]
    exact mul_le_mul_of_nonneg_left (paired_zero_upper hp le_rfl hc hCurv) hE.le
  obtain ⟨b₁,b₂⟩ := bregman_constants hp₀ hp₁
  obtain ⟨r₁,_⟩ := rho_controls hp₀ hρ₀ hρ
  have hLight := light_power_lower (g := -G) (v := V) hp hη b₁
  change (59/200)*ε^(1-p)*|V|^p≤_ at hLight
  have ev : ε^(1-p)*|V|^p=ε*|v|^p := by
    dsimp [v]
    rw [abs_div,abs_of_pos hE,Real.div_rpow (abs_nonneg _) hE.le,Real.rpow_sub hE,Real.rpow_one]
    ring
  have light := mul_le_mul_of_nonneg_left hLight (Real.rpow_nonneg hρ₀.le (1-p))
  have light' : (59/200)*ρ^(1-p)*ε*|v|^p≤R := by
    change ρ^(1-p)*((59/200)*ε^(1-p)*|V|^p)≤R at light
    rw [mul_assoc (59/200) _ _,ev] at light
    nlinarith only [light]
  have ρCancel : ρ^(p-1)*ρ^(1-p)=1 := by
    rw [← Real.rpow_add hρ₀,show (p-1)+(1-p)=0 by ring,Real.rpow_zero]
  have big : (500:ℝ)≤ρ^(1-p) := by
    have h := mul_le_mul_of_nonneg_right r₁ (Real.rpow_nonneg hρ₀.le (1-p))
    rw [ρCancel] at h
    linarith only [h]
  constructor
  · have hsum : A+B≤(59/200)*ρ^(1-p) := by dsimp [A,B]; linarith only [big]
    have h := mul_le_mul_of_nonneg_right hsum (mul_nonneg hE.le (Real.rpow_nonneg (abs_nonneg v) p))
    have max := scaled_quadratic_minus_power (X := X) (v := v) hp (show 0<A by norm_num [A]) hB
    have hCap := mul_le_mul_of_nonneg_right (light_loss_cap hp₀ hp₁ hρ₀ hρ)
      (Real.rpow_nonneg (abs_nonneg X) p)
    dsimp only [A,B] at max
    rw [show (2:ℝ)*(5/2)=5 by norm_num] at max
    have max' : (5/2)*(|X|^(p-2)*v^2)-(29/100)*ρ^(1-p)*|v|^p≤(11/520)*ρ^p*|X|^p := by
      nlinarith only [max,hCap]
    dsimp only [A,B] at h hP
    have scaled := mul_le_mul_of_nonneg_left max' hE.le
    nlinarith only [light',h,hP,scaled]
  · intro hG
    have hQ := light_quadratic (g := -G) (V := V) hp hη b₂
    change (ε/4)*|-G|^(p-2)*v^2≤_ at hQ
    rw [abs_neg] at hQ
    have hQ' := mul_le_mul_of_nonneg_left hQ (Real.rpow_nonneg hρ₀.le (1-p))
    change _≤R at hQ'
    have hPow := Real.rpow_le_rpow (by positivity : 0≤ρ*|X|/4) hG e₀
    have hFact : (ρ*|X|/4)^(p-2)=ρ^(p-2)*|X|^(p-2)*(1/4:ℝ)^(p-2) := by
      rw [show ρ*|X|/4=ρ * |X| * (1/4) by ring,Real.mul_rpow (by positivity) (by norm_num),
        Real.mul_rpow hρ₀.le (abs_nonneg _)]
    have hpGt := quadratic_light_absorbs hp₁ hρ₀ hρ
    have hGQuad : A*|X|^(p-2)≤(1/8)*ρ^(1-p)*|G|^(p-2) := by
      have h := mul_le_mul_of_nonneg_left hPow (mul_nonneg (by norm_num : (0:ℝ)≤1/8)
        (Real.rpow_nonneg hρ₀.le (1-p)))
      rw [hFact] at h
      have co : ρ^(1-p)*ρ^(p-2)=1/ρ := by
        rw [← Real.rpow_add hρ₀,show 1-p+(p-2)=(-1:ℝ) by ring,Real.rpow_neg_one,one_div]
      have arrange : ((1/8)*ρ^(1-p))*(ρ^(p-2)*|X|^(p-2)*(1/4:ℝ)^(p-2))=
          ((1/(8*ρ))*(1/4:ℝ)^(p-2))*|X|^(p-2) := by
        calc
          _ = ((1/8)*(ρ^(1-p)*ρ^(p-2)))*((1/4:ℝ)^(p-2)*|X|^(p-2)) := by ring
          _ = _ := by
            rw [co,show (1/8:ℝ)*(1/ρ)=1/(8*ρ) by field_simp [hρ₀.ne']]
            ring
      rw [arrange] at h
      exact (mul_le_mul_of_nonneg_right hpGt (Real.rpow_nonneg (abs_nonneg _) (p-2))).trans h
    have hQScale := mul_le_mul_of_nonneg_right hGQuad (mul_nonneg hE.le (sq_nonneg v))
    have hPScale := mul_le_mul_of_nonneg_right (show A≤(59/400)*ρ^(1-p) by dsimp [A]; linarith only [big])
      (mul_nonneg hE.le (Real.rpow_nonneg (abs_nonneg v) p))
    have cQ : A*|X|^(p-2)*(ε*v^2)≤R/2 := hQScale.trans (by
      convert div_le_div_of_nonneg_right hQ' (by norm_num : (0:ℝ)≤2) using 1 <;> ring)
    have cP : A*(ε*|v|^p)≤R/2 := hPScale.trans (by
      convert div_le_div_of_nonneg_right light' (by norm_num : (0:ℝ)≤2) using 1 <;> ring)
    calc
      _ ≤ ε*(A*(|X|^(p-2)*v^2+|v|^p)) := hP
      _ = A*|X|^(p-2)*(ε*v^2)+A*(ε*|v|^p) := by ring
      _ ≤ R/2+R/2 := add_le_add cQ cP
      _ = R := by ring


end HlawkaDualTwoLightActivationLight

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

theorem budget_reserve {r ρ ε θ : ℝ} (hr : 1≤r) (hρ : 0<ρ) (hρM : ρ≤1/99)
    (hε : 0≤ε) (hεM : ε≤1) (hθ : 0≤θ) (hθM : θ≤1) :
    let lam := (3/25:ℝ)*ε*θ
    let a := lam*ρ^r
    let y := ρ*(1-(1+a)^(-1/r))
    (1-θ/200)*(lam*ρ^(r+1))≤1-(1+y)^(-r) := by
  let lam := (3/25:ℝ)*ε*θ
  let a := lam*ρ^r
  let y := ρ*(1-(1+a)^(-1/r))
  change (1-θ/200)*(lam*ρ^(r+1))≤1-(1+y)^(-r)
  have hrp : 0<r := by linarith
  have invr : 0≤1/r := by positivity
  have invrM : 1/r≤1 := (div_le_iff₀ hrp).2 (by linarith)
  have lam₀ : 0≤lam := by dsimp [lam]; positivity
  have lamM : lam≤(3/25)*θ := by
    dsimp [lam]
    nlinarith only [mul_nonneg hθ (sub_nonneg.mpr hεM)]
  have a₀ : 0≤a := mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _)
  have ar : a≤lam*ρ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hρ (by linarith : ρ≤1) hr
    rw [Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left h lam₀
  have aM : a≤θ/800 := by
    have h := mul_le_mul lamM hρM hρ.le (by positivity : 0≤(3/25:ℝ)*θ)
    nlinarith only [ar,h,hθ]
  have y₀ : 0≤y := by
    dsimp [y]
    apply mul_nonneg hρ.le
    apply sub_nonneg.mpr
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1)
      (show (1:ℝ)≤1+a by linarith only [a₀])
      (show -(1:ℝ)/r≤0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hrp.le)
    simpa only [Real.one_rpow] using h
  have bracket := one_sub_negative_power_bracket invr a₀
  rw [show -(1/r)=-1/r by ring] at bracket
  have hRY : r*y≤ρ*a := by
    have h := mul_le_mul_of_nonneg_left bracket.2 (mul_nonneg hrp.le hρ.le)
    have e : (r*ρ)*(1/r*a)=ρ*a := by field_simp [hrp.ne'] <;> ring
    rw [e] at h
    dsimp [y]
    nlinarith only [h]
  have hRYbound : r*y≤θ/50000 := by
    have h := mul_le_mul hρM aM a₀ (by norm_num : (0:ℝ)≤1/99)
    nlinarith only [hRY,h,hθ]
  have hAfirst : (1/r)*a*(1-2*a)≤1-(1+a)^(-1/r) := by
    have hmul := mul_le_mul_of_nonneg_right (show 1/r+1≤2 by linarith only [invrM]) a₀
    have h := mul_le_mul_of_nonneg_left (show 1-2*a≤1-(1/r+1)*a by linarith only [hmul])
      (mul_nonneg invr a₀)
    exact h.trans bracket.1
  have bind : ρ*a=lam*ρ^(r+1) := by
    dsimp only [a]
    rw [Real.rpow_add hρ,Real.rpow_one]
    ring
  have hrYlower : lam*ρ^(r+1)*(1-2*a)≤r*y := by
    have h := mul_le_mul_of_nonneg_left hAfirst (mul_nonneg hrp.le hρ.le)
    have e : (r*ρ)*(1/r*a*(1-2*a))=(ρ*a)*(1-2*a) := by field_simp [hrp.ne'] <;> ring
    rw [e,bind] at h
    dsimp [y]
    nlinarith only [h]
  have bracketY := one_sub_negative_power_bracket hrp.le y₀
  have hRY₀ : 0≤r*y := mul_nonneg hrp.le y₀
  have coeff : 0≤1-2*(r*y) := by linarith only [hRYbound,hθM]
  have lowerY : r*y*(1-2*(r*y))≤1-(1+y)^(-r) := by
    have h := mul_le_mul_of_nonneg_right (show r+1≤2*r by linarith only [hr]) y₀
    exact (mul_le_mul_of_nonneg_left (by linarith only [h]) hRY₀).trans bracketY.1
  have handoff : 1-θ/200≤(1-2*a)*(1-2*(r*y)) := by
    nlinarith only [aM,hRYbound,hθ,mul_nonneg a₀ hRY₀]
  calc
    _ ≤ ((1-2*a)*(1-2*(r*y)))*(lam*ρ^(r+1)) :=
      mul_le_mul_of_nonneg_right handoff (mul_nonneg lam₀ (Real.rpow_nonneg hρ.le _))
    _ = (lam*ρ^(r+1))*((1-2*a)*(1-2*(r*y))) := by ring
    _ = (lam*ρ^(r+1)*(1-2*a))*(1-2*(r*y)) := by ring
    _ ≤ (r*y)*(1-2*(r*y)) := mul_le_mul_of_nonneg_right hrYlower coeff
    _ ≤ _ := lowerY


end HlawkaDualTwoLightReserve

end

section

open HlawkaDualTwoLight HlawkaDualTwoLightPower HlawkaDualTwoLightMoment
open HlawkaDualTwoLightHeavy HlawkaDualTwoLightActivationBounds
open HlawkaDualTwoLightActivationBalance HlawkaDualTwoLightActivationLight HlawkaDualTwoLightReserve

namespace HlawkaDualTwoLightActivation

set_option autoImplicit false

noncomputable def first_coefficient (p W s δ η : ℝ) : ℝ :=
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  s*(1+(3/25)*ε*θ*ρ^(p-1))^(-1/(p-1))

private theorem first_coefficient_bounds {p W s δ η : ℝ} (hp : 2<p) (hW : 0<W) (hs : 0<s)
    (hδ : |δ|≤s/W) (hη : |η|<1) :
    0<first_coefficient p W s δ η ∧ first_coefficient p W s δ η≤s := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let A := (3/25:ℝ)*ε*θ*ρ^(p-1)
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have hT : 0<1+A := by linarith
  have r : 0<p-1 := by linarith
  have exp : -(1:ℝ)/(p-1)≤0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) r.le
  change 0<s*(1+A)^(-1/(p-1)) ∧ s*(1+A)^(-1/(p-1))≤s
  exact ⟨mul_pos hs (Real.rpow_pos_of_pos hT _),
    mul_le_of_le_one_right hs.le (Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hA]) exp)⟩

private theorem activation_comparison {p W s δ η X G Y : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4) (hW : 0<W) (hs : 0<s) (hm : W+s=1)
    (hρM : s/W≤1/99) (hδ : |δ|≤s/W) (hη : |η|<1) :
    let a := first_coefficient p W s δ η
    a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X))≤
      W^(1-p)*(|X|^p+heavy (divergence p X) δ (G-δ*X))+
      s^(1-p)*(|G|^p+heavy (divergence p (-G)) η (Y+η*G)) := by
  let ρ := s/W
  let ε := 1-|η|
  let θ := 1-|δ|/ρ
  let lam := (3/25:ℝ)*ε*θ
  let A := lam*ρ^(p-1)
  let a := first_coefficient p W s δ η
  let L := (1-a)/W
  let U := G-δ*X
  let V := Y+η*G
  let T := paired (divergence p X) δ η (Y+η*δ*X)
  let H := heavy (divergence p X) δ U
  let R := heavy (divergence p (-G)) η V
  let P := ε*paired (divergence p X) δ 0 (V/ε)
  have hp : 2<p := by linarith
  have hr : 0<p-1 := by linarith
  have hρ : 0<ρ := div_pos hs hW
  have hE : 0<ε := sub_pos.mpr hη
  have hE₁ : ε≤1 := by dsimp [ε]; linarith only [abs_nonneg η]
  have hθ : 0≤θ := sub_nonneg.mpr ((div_le_iff₀ hρ).2 (by simpa using hδ))
  have hθ₁ : θ≤1 := by
    dsimp [θ]
    linarith only [div_nonneg (abs_nonneg δ) hρ.le]
  have hDecomp : |δ|=(1-θ)*ρ := by dsimp [θ]; field_simp [hρ.ne'] <;> ring
  have hA : 0≤A := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hE.le) hθ) (Real.rpow_nonneg hρ.le _)
  have Aa : a=s*(1+A)^(-1/(p-1)) := rfl
  obtain ⟨ha,haU⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hsA : 0<1-a := by linarith only [hm,hW,haU]
  have hL₁ : 1≤L := (le_div_iff₀ hW).2 (by linarith only [hm,haU])
  have hL : 0<L := zero_lt_one.trans_le hL₁
  have Lform : L=1+ρ*(1-(1+A)^(-1/(p-1))) := by
    dsimp only [L,ρ]
    rw [Aa]
    field_simp [hW.ne']
    nlinarith only [hm]
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρM.trans_lt (by norm_num))
  have hh := heavy_aligned_lower (X := X) (U := U) (δ := δ) (M := 100/99) (κ := 49/50)
    hp hδ₁ (by norm_num) (by linarith only [hδ,hρM])
    (by convert aligned_constant hp₁ using 1 <;> norm_num)
  have hHeavy : (49/100)*U^2*(|X|+|U|)^(p-2)≤H := by
    change (49/100)*U^2*(|X|+|U|)^(p-2)≤_
    nlinarith only [hh]
  have hLight := activation_light_cost (δ := δ) (η := η) (X := X) (G := G) (V := V) hp₀ hp₁ hρ hρM hη
  have hRes : (1-θ/200)*(lam*ρ^p)≤1-L^(1-p) := by
    have h := budget_reserve (r := p-1) (by linarith) hρ hρM hE.le hE₁ hθ hθ₁
    change (1-θ/200)*(lam*ρ^(p-1+1))≤1-(1+ρ*(1-(1+A)^(-1/(p-1))))^(-(p-1)) at h
    rw [show p-1+1=p by ring,show -(p-1)=1-p by ring,← Lform] at h
    exact h
  have paid : lam*|G|^p+P≤ε*H+ρ^(1-p)*R+(1-L^(1-p))*|X|^p :=
    activation_balance hp₀ hp₁ hρ hρM hθ hθ₁ hE.le hDecomp hHeavy hRes hLight.1 hLight.2
  have hPR := paired_perturb (δ := δ) (η := η) (u := U) (v := V)
    (divergence_convex (g := X) hp) hδ₁ hη
  rw [show V-η*U=Y+η*δ*X by dsimp [V,U]; ring] at hPR
  change T≤ |η| * H+P at hPR
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hT : 0≤T := heavy_nonneg hp hPair
  have c : L^(1-p)≤1 := Real.rpow_le_one_of_one_le_of_nonpos hL₁ (by linarith)
  have hScaled := mul_le_of_le_one_left hT c
  have hEH : ε*H+|η| * H=H := by dsimp [ε]; ring
  have normalized : lam*|G|^p+L^(1-p)*(|X|^p+T)≤|X|^p+H+ρ^(1-p)*R := by
    nlinarith only [hPR,hScaled,paid,hEH]
  have coefL : W^(1-p)*L^(1-p)=(1-a)^(1-p) := by
    rw [← Real.mul_rpow hW.le hL.le,show W*L=1-a by dsimp [L]; field_simp [hW.ne']]
  have coefR : W^(1-p)*ρ^(1-p)=s^(1-p) := by
    rw [← Real.mul_rpow hW.le hρ.le,show W*ρ=s by dsimp [ρ]; field_simp [hW.ne']]
  have coefA : a^(1-p)=s^(1-p)+lam*W^(1-p) := by
    have aBase : 0<1+A := by linarith
    rw [Aa,Real.mul_rpow hs.le (Real.rpow_nonneg aBase.le _),← Real.rpow_mul aBase.le,
      show (-1/(p-1))*(1-p)=1 by field_simp [hr.ne'] <;> ring,Real.rpow_one]
    have aρ : s^(1-p)*ρ^(p-1)=W^(1-p) := by
      dsimp [ρ]
      rw [Real.div_rpow hs.le hW.le,show 1-p=-(p-1) by ring,Real.rpow_neg hs.le,Real.rpow_neg hW.le]
      field_simp [(Real.rpow_pos_of_pos hs (p-1)).ne',(Real.rpow_pos_of_pos hW (p-1)).ne']
    have hAρ := congrArg (fun x : ℝ ↦ lam*x) aρ
    dsimp only [A]
    nlinarith only [hAρ]
  have h := mul_le_mul_of_nonneg_left normalized (Real.rpow_nonneg hW.le (1-p))
  change a^(1-p)*|G|^p+(1-a)^(1-p)*(|X|^p+T)≤W^(1-p)*(|X|^p+H)+s^(1-p)*(|G|^p+R)
  rw [coefA,← coefL,← coefR]
  nlinarith only [h]

theorem cap_one_moment_budget {p w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hHalf₀ : w₀≤1/2) (hHalf₁ : w₁≤1/2) (hWsum : w₀+w₁+w₂+w₃=1) (hS : w₂+w₃≤1/100) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1 ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let s := w₂+w₃
  let W := w₀+w₁
  let δ := (w₀-w₁)/W
  let η := (w₂-w₃)/s
  let a₁ := first_coefficient p W s δ η
  let a₂ := (1-a₁)*((1-η*δ)/2)
  let a₃ := (1-a₁)*((1+η*δ)/2)
  have hp : 2<p := by linarith
  have hs : 0<s := add_pos hw₂ hw₃
  have hW : 0<W := add_pos hw₀ hw₁
  have hsum : W+s=1 := by dsimp [W,s]; linarith only [hWsum]
  have hρ : s/W≤1/99 := (div_le_iff₀ hW).2 (by linarith only [hS,hsum])
  have hδ : |δ|≤s/W := by
    dsimp [δ]
    rw [abs_div,abs_of_pos hW]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [abs_le]
    dsimp [s]
    exact ⟨by linarith only [hHalf₁,hWsum],by linarith only [hHalf₀,hWsum]⟩
  have hδ₁ : |δ|<1 := hδ.trans_lt (hρ.trans_lt (by norm_num))
  have hη : |η|<1 := by
    dsimp [η]
    rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs,one_mul,abs_lt]
    dsimp [s]
    exact ⟨by linarith only [hw₂],by linarith only [hw₃]⟩
  obtain ⟨ha₁,ha₁U⟩ := first_coefficient_bounds hp hW hs hδ hη
  have hA : 0<1-a₁ := by linarith only [ha₁U,hsum,hW]
  have hPair : |-η*δ|<1 := by
    rw [abs_mul,abs_neg]
    calc
      |η| * |δ| ≤ 1*|δ| := mul_le_mul_of_nonneg_right hη.le (abs_nonneg _)
      _ < 1 := by simpa only [one_mul] using hδ₁
  have hA₂ : 0<a₂ := mul_pos hA (by
    have h := (abs_lt.mp hPair).1
    exact div_pos (show 0<1-η*δ by nlinarith only [h]) (by norm_num))
  have hA₃ : 0<a₃ := mul_pos hA (by
    have h := (abs_lt.mp hPair).2
    exact div_pos (show 0<1+η*δ by nlinarith only [h]) (by norm_num))
  have hSumA : a₁+a₂+a₃=1 := by dsimp only [a₂,a₃]; ring
  refine ⟨a₁,a₂,a₃,ha₁,hA₂,hA₃,hSumA,?_⟩
  intro f₀ f₁ f₂ f₃ hSum
  let X := f₀-f₁
  let G := f₀+f₁
  let Y := f₂-f₃
  have rows₀ := power_pair_identity (g := X) (d := G) (p := p) hW hδ₁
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
  have pairs := power_pair_identity (g := X) (d := Y) (p := p) hA hPair
  have pairEq : a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p=
      (1-a₁)^(1-p)*(|X|^p+paired (divergence p X) δ η (Y+η*δ*X)) := by
    rw [show (X+Y)/2=f₀+f₂ by dsimp [X,Y]; linarith only [hSum],
      show (X-Y)/2=f₀+f₃ by dsimp [X,Y]; linarith only [hSum],
      show Y-(-η*δ)*X=Y+η*δ*X by ring] at pairs
    simpa only [a₂,a₃,paired,neg_mul,← sub_eq_add_neg,sub_neg_eq_add] using pairs
  have h := activation_comparison (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp₀ hp₁ hW hs hsum hρ hδ hη
  change a₁^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]


end HlawkaDualTwoLightActivation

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

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open HlawkaDualTwoLightActivation HlawkaDualTwoLightScalar

namespace HlawkaDualTwoLightActivationScalar

set_option autoImplicit false

theorem activation_lower : (27/10:ℝ)≤Real.log 3/Real.log (3/2) := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^27 by positivity)
    (show (3/2:ℝ)^27<(3:ℝ)^10 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  linarith only [h]

theorem two_light_any_pair_activation {p : ℝ} (hp₀ : (27/10:ℝ)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : ∀ i,w i≤1/2)
    (hTail : w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hJ := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0).le (hHalf 0)
  have hInv : 1/cyclicConstant p≤1 := by
    exact (div_le_iff₀ (zero_lt_one.trans_le hK)).2 (by simpa only [one_mul] using hK)
  have nonneg := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w 0 by linarith only [hHalf 0]) (sub_nonneg.mpr hInv))
  have hCap : 1≤w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1)) :=
    (by linarith only [nonneg] : 1≤1+p/(p-1)*((1-2*w 0)*(1-1/cyclicConstant p))).trans hJ
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  apply scalar_budget_of_four hp w hw
  rcases hTail with h | h | h
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 1) (hw 2) (hw 3)
      (hHalf 0) (hHalf 1) hsum h
    exact ⟨a,b,c,ha,hb,hc,hA.le.trans hCap,hF⟩
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 2) (hw 1) (hw 3)
      (hHalf 0) (hHalf 2) (by linarith only [hsum]) h
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [h]
  · obtain ⟨a,b,c,ha,hb,hc,hA,hF⟩ := cap_one_moment_budget hp₀ hp₁ (hw 0) (hw 3) (hw 2) (hw 1)
      (hHalf 0) (hHalf 3) (by linarith only [hsum]) h
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hA,hCap],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [h]

theorem two_light_any_pair_from_threshold {p : ℝ} (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0)
    (hTail : w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hp₂ := activation_lower.trans hp₀
  have hp : 1<p := by linarith only [hp₂]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hFactor := Real.rpow_le_one_of_one_le_of_nonpos
    (show 1≤2*cyclicConstant p-1 by linarith only [hK]) (show 1-p/(p-1)≤0 by linarith only [hq])
  refine two_light_any_pair_activation hp₂ hp₁ w hw hMass (fun i ↦ ?_) hTail
  by_cases h : i=0
  · simpa only [h] using hHalf
  exact (hLight i h).trans ((mul_le_of_le_one_left (hw 0).le hFactor).trans hHalf)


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
        (p<(11/4:ℝ) ∧
          (w 2+w 3≤1/100 ∨ w 1+w 3≤1/100 ∨ w 2+w 1≤1/100)) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp _ w hw hsum hhalf hlight _ q K cap _ hcapw _ hCut
  have hp₀ := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp
  have hp₁ : 1<p := by linarith only [hp₀]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp₁] : 0<p-1)).2 (by linarith)
  have hK : 1≤cyclicConstant p := one_le_cyclicConstant hp₁
  have hinv : 1/cyclicConstant p≤1 := (div_le_iff₀ (by linarith : 0<cyclicConstant p)).2 (by linarith)
  have hn := mul_nonneg (zero_le_one.trans hq) (mul_nonneg (by linarith only [hhalf] : 0≤1-2*w 0)
    (sub_nonneg.mpr hinv))
  have lower := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0) hhalf.le
  have hCap : 1≤cap := (show 1≤1+(p/(p-1))*((1-2*w 0)*(1-1/cyclicConstant p)) by linarith only [hn]).trans lower
  have hwp (i : Fin 4) : 0<w i := by linarith only [hCap,hcapw i]
  change HlawkaSchatten.Threshold.ScalarBudget (p/(p-1)) w cap
  exact HlawkaDualTwoLightActivationScalar.two_light_any_pair_from_threshold hp hCut.1.le w hwp hsum hhalf.le
    hlight hCut.2

#print axioms solution
