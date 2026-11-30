-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_two_light
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:11:23.604073+00:00
-- url     : https://prove2.me/submissions/0591128b-dc06-4da2-8c3f-d9fc69954346

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.NormPow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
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

theorem positive_cap_comparison {p W s δ η γ A B l c X G Y : ℝ}
    (hp : 2<p) (hW : 0<W) (hs : 0<s) (hδ : |δ|<1) (hη : |η|<1)
    (hγ : 0≤γ) (hA : 0<A) (hB : 0<B) (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c)
    (hCurv : (p*(p-1)/2)*c≤A) (hl : l≤(2:ℝ)^(2-p)/2)
    (hLight : A+B≤l*(s/W)^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p)) :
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
  have hE₁ : ε≤1 := by dsimp [ε]; linarith only [abs_nonneg η]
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
    have h := light_power_lower (g := -G) (v := V) hp hη hl
    change l*ε^(1-p)*|V|^p≤R at h
    rw [mul_assoc,ePow] at h
    exact h
  have lightScaled := mul_le_mul_of_nonneg_left light (Real.rpow_nonneg hρ.le (1-p))
  have hN := mul_nonneg hE.le (Real.rpow_nonneg (abs_nonneg v) p)
  have pairScaled := mul_le_mul_of_nonneg_left (paired_zero_upper (δ := δ) (g := X) (v := v)
    hp hc hcPow hCurv) hE.le
  have loss := mul_le_mul_of_nonneg_left (scale_maximum (X := X) (v := v) hp hA hB) hE.le
  have reserve := mul_le_mul_of_nonneg_right hReserve (Real.rpow_nonneg (abs_nonneg X) p)
  have reserveScaled := mul_le_mul_of_nonneg_left reserve hE.le
  have room : ε*((1-L^(1-p))*|X|^p)≤(1-L^(1-p))*|X|^p :=
    mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr hC) (Real.rpow_nonneg (abs_nonneg X) p)) hE₁
  have hloss : ε*P≤ρ^(1-p)*R+(1-L^(1-p))*|X|^p := by
    have h := mul_le_mul_of_nonneg_right hLight hN
    change ε*P≤_
    change ε*P≤ε*(A*(|X|^(p-2)*v^2+|v|^p)) at pairScaled
    nlinarith only [h,lightScaled,pairScaled,loss,reserveScaled,room]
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

theorem positive_cap_budget {p w₀ w₁ w₂ w₃ γ A B l c : ℝ}
    (hp : 2<p) (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hγ : 0≤γ) (hA : 0<A) (hB : 0<B)
    (hc : 1≤c) (hcPow : (2:ℝ)^(p-3)≤c) (hCurv : (p*(p-1)/2)*c≤A)
    (hl : l≤(2:ℝ)^(2-p)/2) (hLight : A+B≤l*((w₂+w₃)/(w₀+w₁))^(1-p))
    (hReserve : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((w₀+w₁+γ)/(w₀+w₁))^(1-p)) :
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
  have h := positive_cap_comparison (δ := δ) (η := η) (X := X) (G := G) (Y := Y)
    hp hW hs hδ hη hγ hA hB hc hcPow hCurv hl hLight hReserve
  change s^(1-p)*|G|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤_
  nlinarith only [h,rows₀,rows₁,pairEq]


end HlawkaDualTwoLightPositiveCap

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

open HlawkaDualTwoLightPositiveCap HlawkaDualTwoLightReserve

namespace HlawkaDualTwoLightBand

set_option autoImplicit false

theorem from_band {p a b w₀ w₁ w₂ w₃ s₀ γ A B₀ l c : ℝ}
    (ha : 2<a) (hpa : a≤p) (hpb : p≤b)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hs : w₂+w₃≤s₀) (hs₀ : s₀<1/2)
    (hγ : 0≤γ) (hA : 0<A) (hB₀ : 0<B₀)
    (hc : 1≤c) (hcPow : (2:ℝ)^(b-3)≤c) (hCurv : (b*(b-1)/2)*c≤A)
    (hl : l≤(2:ℝ)^(2-b)/2) (hLight : A*(s₀/(1-s₀))^(a-1)+B₀≤l)
    (hBase : 1≤2*A/(a*B₀)) (hSafe : b*γ/(1-s₀)≤1)
    (hLoss : (1-2/b)*A*(2*A/(a*B₀))^(2/(a-2))*(s₀/(1-s₀))^(2*(b-1)/(b-2))
       ≤(a-1)*γ*(1-b*γ/(1-s₀))) :
    ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃=1+γ ∧
      ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
        a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
          w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p := by
  let W := w₀+w₁
  let s := w₂+w₃
  let ρ := s/W
  let ρ₀ := s₀/(1-s₀)
  let B := B₀*ρ^(1-p)
  let y := γ/W
  have hp : 2<p := ha.trans_le hpa
  have pa : 0<a := by linarith
  have pp : 0<p := by linarith
  have pb : 0<b := pp.trans_le hpb
  have hW : 0<W := add_pos hw₀ hw₁
  have hsPos : 0<s := add_pos hw₂ hw₃
  have hWsum : W+s=1 := by dsimp [W,s]; linarith only [hMass]
  have hWlo : 1-s₀≤W := by linarith only [hWsum,hs]
  have hWup : W≤1 := by linarith only [hWsum,hsPos]
  have hs₀pos : 0<s₀ := hsPos.trans_le hs
  have hs₀less : 0<1-s₀ := by linarith
  have hρ : 0<ρ := div_pos hsPos hW
  have hρ₀ : 0<ρ₀ := div_pos hs₀pos hs₀less
  have hρle : ρ≤ρ₀ := by
    apply (div_le_div_iff₀ hW hs₀less).2
    nlinarith only [congrArg (fun t : ℝ ↦ s₀*t) hWsum,hs]
  have hρ₀one : ρ₀≤1 := (div_le_iff₀ hs₀less).2 (by linarith)
  have hρone := hρle.trans hρ₀one
  have hB : 0<B := mul_pos hB₀ (Real.rpow_pos_of_pos hρ _)
  have rp : ρ^(p-1)≤ρ₀^(a-1) :=
    (Real.rpow_le_rpow_of_exponent_ge hρ hρone (show a-1≤p-1 by linarith)).trans
      (Real.rpow_le_rpow hρ.le hρle (by linarith : 0≤a-1))
  have prodOne : ρ^(1-p)*ρ^(p-1)=1 := by
    rw [← Real.rpow_add hρ,show 1-p+(p-1)=0 by ring,Real.rpow_zero]
  have hLight' : A+B≤l*ρ^(1-p) := by
    have h := mul_le_mul_of_nonneg_left rp hA.le
    have scaled := mul_le_mul_of_nonneg_left (show A*ρ^(p-1)+B₀≤l by linarith only [h,hLight])
      (Real.rpow_nonneg hρ.le (1-p))
    dsimp only [B]
    nlinarith only [scaled,congrArg (fun t : ℝ ↦ A*t) prodOne]
  have hC : (2:ℝ)^(p-3)≤c :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (show p-3≤b-3 by linarith)).trans hcPow
  have hC' : (p*(p-1)/2)*c≤A := by
    have h := mul_le_mul hpb (show p-1≤b-1 by linarith) (by linarith : 0≤p-1) pb.le
    have h' := mul_le_mul_of_nonneg_right h (show 0≤c/2 by linarith)
    nlinarith only [h',hCurv]
  have hL : l≤(2:ℝ)^(2-p)/2 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (show 2-b≤2-p by linarith)
    linarith only [h,hl]
  have hy : 0≤y := div_nonneg hγ hW.le
  have hyl : γ≤y := by
    apply (le_div_iff₀ hW).2
    nlinarith only [mul_le_mul_of_nonneg_left hWup hγ]
  have hyu : y≤γ/(1-s₀) := div_le_div_of_nonneg_left hγ hs₀less hWlo
  have H₁ : (a-1)*γ≤(p-1)*y :=
    mul_le_mul (by linarith only [hpa]) hyl hγ (by linarith)
  have H₂ : 1-b*γ/(1-s₀)≤1-p*y := by
    have h := mul_le_mul hpb hyu hy pb.le
    nlinarith only [h,show b*(γ/(1-s₀))=b*γ/(1-s₀) by ring]
  have lower := mul_le_mul H₁ H₂ (sub_nonneg.mpr hSafe) (mul_nonneg (by linarith) hy)
  have negPower := one_sub_negative_power_bracket (show 0≤p-1 by linarith) hy
  have form₁ : p-1+1=p := by ring
  have form₂ : -(p-1)=1-p := by ring
  rw [form₁,form₂] at negPower
  have reserve : (a-1)*γ*(1-b*γ/(1-s₀))≤1-((W+γ)/W)^(1-p) := by
    rw [add_div,div_self hW.ne']
    exact lower.trans negPower.1
  have pref : (1-2/p)*A≤(1-2/b)*A := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) pp hpb
    exact mul_le_mul_of_nonneg_right (by linarith only [h]) hA.le
  have prefPos : 0≤(1-2/p)*A := mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ pp).2 (by linarith))) hA.le
  have U : (2*A/(p*B₀))^(2/(p-2))≤(2*A/(a*B₀))^(2/(a-2)) := by
    have h := div_le_div_of_nonneg_left (by positivity : 0≤2*A) (mul_pos pa hB₀)
      (mul_le_mul_of_nonneg_right hpa hB₀.le)
    have ep : 0≤2/(p-2) := div_nonneg (by norm_num) (by linarith)
    have hExp := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (show 0<a-2 by linarith)
      (show a-2≤p-2 by linarith)
    exact (Real.rpow_le_rpow (by positivity) h ep).trans (Real.rpow_le_rpow_of_exponent_le hBase hExp)
  have V : ρ^(2*(p-1)/(p-2))≤ρ₀^(2*(b-1)/(b-2)) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (show 0<p-2 by linarith)
      (show p-2≤b-2 by linarith)
    have e (x : ℝ) (hx : 2<x) : 2*(x-1)/(x-2)=2+2/(x-2) := by
      field_simp [(show x-2≠0 by linarith)] <;> ring
    have he : 2*(b-1)/(b-2)≤2*(p-1)/(p-2) := by rw [e p hp,e b (hp.trans_le hpb)]; linarith
    exact (Real.rpow_le_rpow_of_exponent_ge hρ hρone he).trans
      (Real.rpow_le_rpow hρ.le hρle (div_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)))
  have split : (2*A/(p*B))^(2/(p-2))=(2*A/(p*B₀))^(2/(p-2))*ρ^(2*(p-1)/(p-2)) := by
    have e : 2*A/(p*B)=(2*A/(p*B₀))*ρ^(p-1) := by
      dsimp only [B]
      rw [show 1-p=-(p-1) by ring,Real.rpow_neg hρ.le]
      field_simp [pp.ne',hB₀.ne',(Real.rpow_pos_of_pos hρ (p-1)).ne']
    rw [e,Real.mul_rpow (by positivity) (Real.rpow_nonneg hρ.le _),← Real.rpow_mul hρ.le]
    congr 2
    ring
  have hMax : (1-2/p)*A*(2*A/(p*B))^(2/(p-2))≤1-((W+γ)/W)^(1-p) := by
    rw [split]
    have h₁ := mul_le_mul pref U (Real.rpow_nonneg (by positivity : 0≤2*A/(p*B₀)) _)
      (prefPos.trans pref)
    have h₂ := mul_le_mul h₁ V (Real.rpow_nonneg hρ.le _)
      (mul_nonneg (prefPos.trans pref) (Real.rpow_nonneg (by positivity : 0≤2*A/(a*B₀)) _))
    have h₃ := h₂.trans (hLoss.trans reserve)
    nlinarith only [h₃]
  exact positive_cap_budget hp hw₀ hw₁ hw₂ hw₃ hMass hγ hA hB hc hC hC' hL hLight' hMax


end HlawkaDualTwoLightBand

end

section

open HlawkaDualInterpolation

namespace HlawkaDualTwoLightCapBounds

set_option autoImplicit false

theorem trial_one_lower {p a k : ℝ} (ha : 0<a) (hp : a≤p) (hk : 1<k)
    (hroot : (3:ℝ)^(1/a)≤3*k/(3*k-1)) :
    k≤(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
  have hpp := ha.trans_le hp
  have hRootPos : 1<(3:ℝ)^(1/p) := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1)
      (by norm_num : (1:ℝ)<3) (one_div_pos.mpr hpp)
  have hExp : 1/p≤1/a := one_div_le_one_div_of_le ha hp
  have hUp := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hExp).trans hroot
  have hden₀ : 0<3*k-1 := by linarith
  have hden₁ : 0<3*((3:ℝ)^(1/p)-1) := by linarith
  have hU := (le_div_iff₀ hden₀).mp hUp
  exact (le_div_iff₀ hden₁).2 (by nlinarith only [hU])

private theorem centered_in_exponent {r q u v : ℝ} (hr : 1≤r) (hq : r≤q)
    (hu : 0≤u) (hv : 0≤v) (hm : u+v=2) :
    (u^r+v^r)/2≤(u^q+v^q)/2 := by
  have half₀ : (0:ℝ)≤1/2 := by norm_num
  have mass : (1/2:ℝ)+1/2=1 := by norm_num
  have avg₀ := (convexOn_rpow hr).2 hu hv half₀ half₀ mass
  simp only [smul_eq_mul] at avg₀
  rw [show (1/2:ℝ)*u+1/2*v=1 by linarith only [hm],Real.one_rpow] at avg₀
  have ave : 1≤(u^r+v^r)/2 := by linarith only [avg₀]
  have rpos : 0<r := zero_lt_one.trans_le hr
  have hqr : 1≤q/r := (le_div_iff₀ rpos).2 (by simpa using hq)
  have avg₁ := (convexOn_rpow hqr).2 (Real.rpow_nonneg hu r) (Real.rpow_nonneg hv r) half₀ half₀ mass
  simp only [smul_eq_mul] at avg₁
  rw [show (1/2:ℝ)*u^r+1/2*v^r=(u^r+v^r)/2 by ring,
    ← Real.rpow_mul hu,← Real.rpow_mul hv,show r*(q/r)=q by field_simp [rpos.ne']] at avg₁
  have mid := Real.rpow_le_rpow_of_exponent_le ave hqr
  rw [Real.rpow_one] at mid
  linarith only [mid,avg₁]

private theorem centered_in_distance {q d D : ℝ} (hq : 1≤q) (hd : 0≤d) (hDD : d≤D)
    (hD : D<1) (hDpos : 0<D) :
    ((1-d)^q+(1+d)^q)/2≤((1-D)^q+(1+D)^q)/2 := by
  let a := (D+d)/(2*D)
  let b := (D-d)/(2*D)
  have denom : 0<2*D := by positivity
  have a₀ : 0≤a := div_nonneg (by linarith) denom.le
  have b₀ : 0≤b := div_nonneg (by linarith) denom.le
  have mass : a+b=1 := by dsimp [a,b]; field_simp [hDpos.ne'] <;> ring
  have h1 := (convexOn_rpow hq).2 (show 0≤1-D by linarith) (show 0≤1+D by linarith) a₀ b₀ mass
  have h2 := (convexOn_rpow hq).2 (show 0≤1-D by linarith) (show 0≤1+D by linarith) b₀ a₀
    (by linarith only [mass])
  simp only [smul_eq_mul] at h1 h2
  rw [show a*(1-D)+b*(1+D)=1-d by dsimp [a,b]; field_simp [hDpos.ne'] <;> ring] at h1
  rw [show b*(1-D)+a*(1+D)=1+d by dsimp [a,b]; field_simp [hDpos.ne'] <;> ring] at h2
  have massL := congrArg (fun t : ℝ ↦ t*(1-D)^q) mass
  have massR := congrArg (fun t : ℝ ↦ t*(1+D)^q) mass
  nlinarith only [h1,h2,massL,massR]

theorem cap_at_constant_lower {q r K k w : ℝ} (hr : 1≤r) (hq : r≤q)
    (hk : 1<k) (hK : k≤K) (hw : w≤1/2) :
    ((1/k)^r+(2-1/k)^r)/2≤w*(1/K)^q+(1-w)*(2-1/K)^q := by
  have k₀ : 0<k := zero_lt_one.trans hk
  have K₀ := k₀.trans_le hK
  let d := 1-1/k
  let D := 1-1/K
  have dpos : 0<d := sub_pos.mpr ((div_lt_iff₀ k₀).2 (by linarith))
  have dD : d≤D := sub_le_sub_left (one_div_le_one_div_of_le k₀ hK) _
  have Dpos := dpos.trans_le dD
  have D_lt : D<1 := by dsimp [D]; have := one_div_pos.mpr K₀; linarith
  have exp := centered_in_exponent hr hq (show 0≤1-d by linarith only [dD,D_lt])
    (show 0≤1+d by linarith only [dpos]) (by ring : (1-d)+(1+d)=2)
  have mid := centered_in_distance (hr.trans hq) dpos.le dD D_lt Dpos
  have order := Real.rpow_le_rpow (show 0≤1-D by linarith only [D_lt])
    (show 1-D≤1+D by linarith only [Dpos]) (by linarith only [hr,hq] : 0≤q)
  have shift := mul_le_mul_of_nonneg_left order (by linarith only [hw] : 0≤1/2-w)
  have comp : ((1-D)^q+(1+D)^q)/2≤w*(1-D)^q+(1-w)*(1+D)^q := by
    nlinarith only [shift]
  have res := exp.trans (mid.trans comp)
  rw [show 1-d=1/k by dsimp [d]; ring,show 1+d=2-1/k by dsimp [d]; ring,
    show 1-D=1/K by dsimp [D]; ring,show 1+D=2-1/K by dsimp [D]; ring] at res
  exact res

theorem conjugate_antitone {p b : ℝ} (hp : 1<p) (hb : p≤b) :
    b/(b-1)≤p/(p-1) := by
  have a₀ := sub_pos.mpr hp
  have b₀ : 0<b-1 := by linarith
  have d := one_div_le_one_div_of_le a₀ (show p-1≤b-1 by linarith)
  have e (x : ℝ) (hn : 0<x-1) : x/(x-1)=1+1/(x-1) := by field_simp [hn.ne']; ring
  rw [e p a₀,e b b₀]
  linarith only [d]


end HlawkaDualTwoLightCapBounds

end

section

open HlawkaDualTwoLightBand HlawkaDualTwoLightCapBounds

namespace HlawkaDualTwoLightBands

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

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

private theorem lower_neg_power {x t e : ℝ} (hx : 0<x) (ht : 0<t)
    (h : x^e≤1/t) : t≤x^(-e) := by
  rw [Real.rpow_neg hx.le]
  have lower : t≤1/x^e := (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).2 (by
    have hm := (le_div_iff₀ ht).1 h
    nlinarith only [hm])
  simpa only [one_div] using lower

def FourMomentBudget (p C w₀ w₁ w₂ w₃ : ℝ) : Prop :=
  ∃ a₁ a₂ a₃ : ℝ, 0<a₁ ∧ 0<a₂ ∧ 0<a₃ ∧ a₁+a₂+a₃≤C ∧
    ∀ f₀ f₁ f₂ f₃ : ℝ, f₀+f₁+f₂+f₃=0 →
      a₁^(1-p)*|f₀+f₁|^p+a₂^(1-p)*|f₀+f₂|^p+a₃^(1-p)*|f₀+f₃|^p≤
        w₀^(1-p)*|f₀|^p+w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p

theorem band0 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (11/4:ℝ)≤p) (hp₁ : p≤(14/5:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/25:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(-1/5:ℝ)≤(1:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (-1/5:ℝ)≤0)
    simpa only [Real.rpow_zero] using h
  have low : (287/1000:ℝ)≤(2:ℝ)^(-4/5:ℝ)/2 := by
    have h : (2:ℝ)^(4/5:ℝ)≤(500/287:ℝ) := upper_rpow 4 5 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(500/287:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(4/5:ℝ)≤1/(287/500:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(287/500:ℝ)) hb
    have eq : -(4/5:ℝ)=(-4/5:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/24:ℝ)^(7/4:ℝ)≤(768529111/200000000000:ℝ) := upper_rpow 7 4 (by norm_num) (by norm_num : 0≤(1/24:ℝ)) (by norm_num : 0≤(768529111/200000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (63/25:ℝ)*(1/24:ℝ)^(7/4:ℝ)+(1386582666007/5000000000000:ℝ)≤(287/1000:ℝ) := by
    linarith only [rA]
  have rB : (14400000000000/2178915618011:ℝ)^(8/3:ℝ)≤(30762541296493/200000000000:ℝ) := upper_rpow 8 3 (by norm_num) (by norm_num : 0≤(14400000000000/2178915618011:ℝ)) (by norm_num : 0≤(30762541296493/200000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/24:ℝ)^(9/2:ℝ)≤(615247/1000000000000:ℝ) := upper_rpow 9 2 (by norm_num) (by norm_num : 0≤(1/24:ℝ)) (by norm_num : 0≤(615247/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (18/25:ℝ)*(14400000000000/2178915618011:ℝ)^(8/3:ℝ)*(1/24:ℝ)^(9/2:ℝ)
      ≤ (335951/3840000000:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/24:ℝ)) (9/2:ℝ))
      (by norm_num : 0≤(30762541296493/200000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(18/25:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (11/4:ℝ)) (b := (14/5:ℝ)) (s₀ := (1/25:ℝ)) (γ := (1/20000:ℝ))
    (A := (63/25:ℝ)) (B₀ := (1386582666007/5000000000000:ℝ)) (c := (1:ℝ)) (l := (287/1000:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(4/11:ℝ)≤(759/509:ℝ) := upper_rpow 4 11 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(759/509:ℝ)) (by norm_num) (by norm_num)
  have hK : (253/250:ℝ)≤K := (trial_one_lower (a := (11/4:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (49080776987/50000000000:ℝ)≤(250/253:ℝ)^(14/9:ℝ) := lower_rpow 14 9 (by norm_num) (by norm_num : 0≤(250/253:ℝ)) (by norm_num : 0≤(49080776987/50000000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (1018505971863/1000000000000:ℝ)≤(256/253:ℝ)^(14/9:ℝ) := lower_rpow 14 9 (by norm_num) (by norm_num : 0≤(256/253:ℝ)) (by norm_num : 0≤(1018505971863/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (14/9:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(14/9:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(1/20000:ℝ)≤((1/(253/250:ℝ))^(14/9:ℝ)+(2-1/(253/250:ℝ))^(14/9:ℝ))/2 := by
    have e₁ : 1/(253/250:ℝ)=(250/253:ℝ) := by norm_num
    have e₂ : 2-1/(253/250:ℝ)=(256/253:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band1 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (14/5:ℝ)≤p) (hp₁ : p≤(57/20:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(-3/20:ℝ)≤(1:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (-3/20:ℝ)≤0)
    simpa only [Real.rpow_zero] using h
  have low : (277/1000:ℝ)≤(2:ℝ)^(-17/20:ℝ)/2 := by
    have h : (2:ℝ)^(17/20:ℝ)≤(500/277:ℝ) := upper_rpow 17 20 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(500/277:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(17/20:ℝ)≤1/(277/500:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(277/500:ℝ)) hb
    have eq : -(17/20:ℝ)=(-17/20:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(9/5:ℝ)≤(1247910753/250000000000:ℝ) := upper_rpow 9 5 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(1247910753/250000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (2109/800:ℝ)*(1/19:ℝ)^(9/5:ℝ)+(52768156221923/200000000000000:ℝ)≤(277/1000:ℝ) := by
    linarith only [rA]
  have rB : (2636250000000000/369377093553461:ℝ)^(5/2:ℝ)≤(136079148341567/1000000000000:ℝ) := upper_rpow 5 2 (by norm_num) (by norm_num : 0≤(2636250000000000/369377093553461:ℝ)) (by norm_num : 0≤(136079148341567/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(74/17:ℝ)≤(2714319/1000000000000:ℝ) := upper_rpow 74 17 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(2714319/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (629/800:ℝ)*(2636250000000000/369377093553461:ℝ)^(5/2:ℝ)*(1/19:ℝ)^(74/17:ℝ)
      ≤ (35973/80000000:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (74/17:ℝ))
      (by norm_num : 0≤(136079148341567/1000000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(629/800:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (14/5:ℝ)) (b := (57/20:ℝ)) (s₀ := (1/20:ℝ)) (γ := (1/4000:ℝ))
    (A := (2109/800:ℝ)) (B₀ := (52768156221923/200000000000000:ℝ)) (c := (1:ℝ)) (l := (277/1000:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(5/14:ℝ)≤(3081/2081:ℝ) := upper_rpow 5 14 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(3081/2081:ℝ)) (by norm_num) (by norm_num)
  have hK : (1027/1000:ℝ)≤K := (trial_one_lower (a := (14/5:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (29993371327/31250000000:ℝ)≤(1000/1027:ℝ)^(57/37:ℝ) := lower_rpow 57 37 (by norm_num) (by norm_num : 0≤(1000/1027:ℝ)) (by norm_num : 0≤(29993371327/31250000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (1040787696377/1000000000000:ℝ)≤(1054/1027:ℝ)^(57/37:ℝ) := lower_rpow 57 37 (by norm_num) (by norm_num : 0≤(1054/1027:ℝ)) (by norm_num : 0≤(1040787696377/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (57/37:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(57/37:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(1/4000:ℝ)≤((1/(1027/1000:ℝ))^(57/37:ℝ)+(2-1/(1027/1000:ℝ))^(57/37:ℝ))/2 := by
    have e₁ : 1/(1027/1000:ℝ)=(1000/1027:ℝ) := by norm_num
    have e₂ : 2-1/(1027/1000:ℝ)=(1054/1027:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band2 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (57/20:ℝ)≤p) (hp₁ : p≤(29/10:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(-1/10:ℝ)≤(1:ℝ) := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (-1/10:ℝ)≤0)
    simpa only [Real.rpow_zero] using h
  have low : (267/1000:ℝ)≤(2:ℝ)^(-9/10:ℝ)/2 := by
    have h : (2:ℝ)^(9/10:ℝ)≤(500/267:ℝ) := upper_rpow 9 10 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(500/267:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(9/10:ℝ)≤1/(267/500:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(267/500:ℝ)) hb
    have eq : -(9/10:ℝ)=(-9/10:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(37/20:ℝ)≤(2154149511/500000000000:ℝ) := upper_rpow 37 20 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(2154149511/500000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (551/200:ℝ)*(1/19:ℝ)^(37/20:ℝ)+(25513063619439/100000000000000:ℝ)≤(267/1000:ℝ) := by
    linarith only [rA]
  have rB : (580000000000000/76539190858317:ℝ)^(40/17:ℝ)≤(7334923858037/62500000000:ℝ) := upper_rpow 40 17 (by norm_num) (by norm_num : 0≤(580000000000000/76539190858317:ℝ)) (by norm_num : 0≤(7334923858037/62500000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(38/9:ℝ)≤(3988579/1000000000000:ℝ) := upper_rpow 38 9 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(3988579/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (171/200:ℝ)*(580000000000000/76539190858317:ℝ)^(40/17:ℝ)*(1/19:ℝ)^(38/9:ℝ)
      ≤ (5262843/4750000000:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (38/9:ℝ))
      (by norm_num : 0≤(7334923858037/62500000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(171/200:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (57/20:ℝ)) (b := (29/10:ℝ)) (s₀ := (1/20:ℝ)) (γ := (3/5000:ℝ))
    (A := (551/200:ℝ)) (B₀ := (25513063619439/100000000000000:ℝ)) (c := (1:ℝ)) (l := (267/1000:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(20/57:ℝ)≤(1563/1063:ℝ) := upper_rpow 20 57 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(1563/1063:ℝ)) (by norm_num) (by norm_num)
  have hK : (521/500:ℝ)≤K := (trial_one_lower (a := (57/20:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (187827083099/200000000000:ℝ)≤(500/521:ℝ)^(29/19:ℝ) := lower_rpow 29 19 (by norm_num) (by norm_num : 0≤(500/521:ℝ)) (by norm_num : 0≤(187827083099/200000000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (132771229801/125000000000:ℝ)≤(542/521:ℝ)^(29/19:ℝ) := lower_rpow 29 19 (by norm_num) (by norm_num : 0≤(542/521:ℝ)) (by norm_num : 0≤(132771229801/125000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (29/19:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(29/19:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(3/5000:ℝ)≤((1/(521/500:ℝ))^(29/19:ℝ)+(2-1/(521/500:ℝ))^(29/19:ℝ))/2 := by
    have e₁ : 1/(521/500:ℝ)=(500/521:ℝ) := by norm_num
    have e₂ : 2-1/(521/500:ℝ)=(542/521:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band3 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (29/10:ℝ)≤p) (hp₁ : p≤(3:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(0:ℝ)≤(1:ℝ) := upper_rpow 0 1 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(1:ℝ)) (by norm_num) (by norm_num)
  have low : (1/4:ℝ)≤(2:ℝ)^(-1:ℝ)/2 := by
    have h : (2:ℝ)^(1:ℝ)≤(2:ℝ) := upper_rpow 1 1 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(2:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(1:ℝ)≤1/(1/2:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(1/2:ℝ)) hb
    have eq : -(1:ℝ)=(-1:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(19/10:ℝ)≤(3718503189/1000000000000:ℝ) := upper_rpow 19 10 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(3718503189/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (3:ℝ)*(1/19:ℝ)^(19/10:ℝ)+(238844490433/1000000000000:ℝ)≤(1/4:ℝ) := by
    linarith only [rA]
  have rB : (60000000000000/6926490222557:ℝ)^(20/9:ℝ)≤(121238360636497/1000000000000:ℝ) := upper_rpow 20 9 (by norm_num) (by norm_num : 0≤(60000000000000/6926490222557:ℝ)) (by norm_num : 0≤(121238360636497/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(4:ℝ)≤(7673361/1000000000000:ℝ) := upper_rpow 4 1 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(7673361/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (1:ℝ)*(60000000000000/6926490222557:ℝ)^(20/9:ℝ)*(1/19:ℝ)^(4:ℝ)
      ≤ (947/500000:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (4:ℝ))
      (by norm_num : 0≤(121238360636497/1000000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(1:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (29/10:ℝ)) (b := (3:ℝ)) (s₀ := (1/20:ℝ)) (γ := (1/1000:ℝ))
    (A := (3:ℝ)) (B₀ := (238844490433/1000000000000:ℝ)) (c := (1:ℝ)) (l := (1/4:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(10/29:ℝ)≤(3171/2171:ℝ) := upper_rpow 10 29 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(3171/2171:ℝ)) (by norm_num) (by norm_num)
  have hK : (1057/1000:ℝ)≤K := (trial_one_lower (a := (29/10:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (460105604479/500000000000:ℝ)≤(1000/1057:ℝ)^(3/2:ℝ) := lower_rpow 3 2 (by norm_num) (by norm_num : 0≤(1000/1057:ℝ)) (by norm_num : 0≤(460105604479/500000000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (540985107287/500000000000:ℝ)≤(1114/1057:ℝ)^(3/2:ℝ) := lower_rpow 3 2 (by norm_num) (by norm_num : 0≤(1114/1057:ℝ)) (by norm_num : 0≤(540985107287/500000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (3/2:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(3/2:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(1/1000:ℝ)≤((1/(1057/1000:ℝ))^(3/2:ℝ)+(2-1/(1057/1000:ℝ))^(3/2:ℝ))/2 := by
    have e₁ : 1/(1057/1000:ℝ)=(1000/1057:ℝ) := by norm_num
    have e₂ : 2-1/(1057/1000:ℝ)=(1114/1057:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band4 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (3:ℝ)≤p) (hp₁ : p≤(31/10:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(1/10:ℝ)≤(11/10:ℝ) := upper_rpow 1 10 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(11/10:ℝ)) (by norm_num) (by norm_num)
  have low : (233/1000:ℝ)≤(2:ℝ)^(-11/10:ℝ)/2 := by
    have h : (2:ℝ)^(11/10:ℝ)≤(500/233:ℝ) := upper_rpow 11 10 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(500/233:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(11/10:ℝ)≤1/(233/500:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(233/500:ℝ)) hb
    have eq : -(11/10:ℝ)=(-11/10:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(2:ℝ)≤(2770083103/1000000000000:ℝ) := upper_rpow 2 1 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(2770083103/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (7161/2000:ℝ)*(1/19:ℝ)^(2:ℝ)+(446163434899417/2000000000000000:ℝ)≤(233/1000:ℝ) := by
    linarith only [rA]
  have rB : (4774000000000000/446163434899417:ℝ)^(2:ℝ)≤(57246229014451/500000000000:ℝ) := upper_rpow 2 1 (by norm_num) (by norm_num : 0≤(4774000000000000/446163434899417:ℝ)) (by norm_num : 0≤(57246229014451/500000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(42/11:ℝ)≤(6553243/500000000000:ℝ) := upper_rpow 42 11 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(6553243/500000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (2541/2000:ℝ)*(4774000000000000/446163434899417:ℝ)^(2:ℝ)*(1/19:ℝ)^(42/11:ℝ)
      ≤ (4719/1187500:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (42/11:ℝ))
      (by norm_num : 0≤(57246229014451/500000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(2541/2000:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (3:ℝ)) (b := (31/10:ℝ)) (s₀ := (1/20:ℝ)) (γ := (1/500:ℝ))
    (A := (7161/2000:ℝ)) (B₀ := (446163434899417/2000000000000000:ℝ)) (c := (11/10:ℝ)) (l := (233/1000:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(1/3:ℝ)≤(3261/2261:ℝ) := upper_rpow 1 3 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(3261/2261:ℝ)) (by norm_num) (by norm_num)
  have hK : (1087/1000:ℝ)≤K := (trial_one_lower (a := (3:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (884134407301/1000000000000:ℝ)≤(1000/1087:ℝ)^(31/21:ℝ) := lower_rpow 31 21 (by norm_num) (by norm_num : 0≤(1000/1087:ℝ)) (by norm_num : 0≤(884134407301/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (560185260499/500000000000:ℝ)≤(1174/1087:ℝ)^(31/21:ℝ) := lower_rpow 31 21 (by norm_num) (by norm_num : 0≤(1174/1087:ℝ)) (by norm_num : 0≤(560185260499/500000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (31/21:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(31/21:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(1/500:ℝ)≤((1/(1087/1000:ℝ))^(31/21:ℝ)+(2-1/(1087/1000:ℝ))^(31/21:ℝ))/2 := by
    have e₁ : 1/(1087/1000:ℝ)=(1000/1087:ℝ) := by norm_num
    have e₂ : 2-1/(1087/1000:ℝ)=(1174/1087:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band5 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (31/10:ℝ)≤p) (hp₁ : p≤(16/5:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(1/5:ℝ)≤(23/20:ℝ) := upper_rpow 1 5 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(23/20:ℝ)) (by norm_num) (by norm_num)
  have low : (217/1000:ℝ)≤(2:ℝ)^(-6/5:ℝ)/2 := by
    have h : (2:ℝ)^(6/5:ℝ)≤(500/217:ℝ) := upper_rpow 6 5 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(500/217:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(6/5:ℝ)≤1/(217/500:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(217/500:ℝ)) hb
    have eq : -(6/5:ℝ)=(-6/5:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(21/10:ℝ)≤(1031780801/500000000000:ℝ) := upper_rpow 21 10 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(1031780801/500000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (506/125:ℝ)*(1/19:ℝ)^(21/10:ℝ)+(6520209457347/31250000000000:ℝ)≤(217/1000:ℝ) := by
    linarith only [rA]
  have rB : (2530000000000000/202126493177757:ℝ)^(20/11:ℝ)≤(98957701637071/1000000000000:ℝ) := upper_rpow 20 11 (by norm_num) (by norm_num : 0≤(2530000000000000/202126493177757:ℝ)) (by norm_num : 0≤(98957701637071/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(11/3:ℝ)≤(2559451/125000000000:ℝ) := upper_rpow 11 3 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(2559451/125000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (759/500:ℝ)*(2530000000000000/202126493177757:ℝ)^(20/11:ℝ)*(1/19:ℝ)^(11/3:ℝ)
      ≤ (148113/23750000:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (11/3:ℝ))
      (by norm_num : 0≤(98957701637071/1000000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(759/500:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (31/10:ℝ)) (b := (16/5:ℝ)) (s₀ := (1/20:ℝ)) (γ := (3/1000:ℝ))
    (A := (506/125:ℝ)) (B₀ := (6520209457347/31250000000000:ℝ)) (c := (23/20:ℝ)) (l := (217/1000:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(10/31:ℝ)≤(3351/2351:ℝ) := upper_rpow 10 31 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(3351/2351:ℝ)) (by norm_num) (by norm_num)
  have hK : (1117/1000:ℝ)≤K := (trial_one_lower (a := (31/10:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (85134281571/100000000000:ℝ)≤(1000/1117:ℝ)^(16/11:ℝ) := lower_rpow 16 11 (by norm_num) (by norm_num : 0≤(1000/1117:ℝ)) (by norm_num : 0≤(85134281571/100000000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (57795833367/50000000000:ℝ)≤(1234/1117:ℝ)^(16/11:ℝ) := lower_rpow 16 11 (by norm_num) (by norm_num : 0≤(1234/1117:ℝ)) (by norm_num : 0≤(57795833367/50000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (16/11:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(16/11:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(3/1000:ℝ)≤((1/(1117/1000:ℝ))^(16/11:ℝ)+(2-1/(1117/1000:ℝ))^(16/11:ℝ))/2 := by
    have e₁ : 1/(1117/1000:ℝ)=(1000/1117:ℝ) := by norm_num
    have e₂ : 2-1/(1117/1000:ℝ)=(1234/1117:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


theorem band6 {p K w₀ w₁ w₂ w₃ : ℝ}
    (hp₀ : (16/5:ℝ)≤p) (hp₁ : p≤(33/10:ℝ))
    (hTrial : (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤K)
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2) (hTail : w₂+w₃≤(1/20:ℝ)) :
    FourMomentBudget p (w₀*(1/K)^(p/(p-1))+(1-w₀)*(2-1/K)^(p/(p-1))) w₀ w₁ w₂ w₃ := by
  have hCo : (2:ℝ)^(3/10:ℝ)≤(5/4:ℝ) := upper_rpow 3 10 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(5/4:ℝ)) (by norm_num) (by norm_num)
  have low : (1/5:ℝ)≤(2:ℝ)^(-13/10:ℝ)/2 := by
    have h : (2:ℝ)^(13/10:ℝ)≤(5/2:ℝ) := upper_rpow 13 10 (by norm_num) (by norm_num : 0≤(2:ℝ)) (by norm_num : 0≤(5/2:ℝ)) (by norm_num) (by norm_num)
    have hb : (2:ℝ)^(13/10:ℝ)≤1/(2/5:ℝ) := by convert h using 1 <;> norm_num
    have leN := lower_neg_power (by norm_num : (0:ℝ)<2) (by norm_num : 0<(2/5:ℝ)) hb
    have eq : -(13/10:ℝ)=(-13/10:ℝ) := by norm_num
    rw [eq] at leN
    linarith only [leN]
  have rA : (1/19:ℝ)^(11/5:ℝ)≤(1537241421/1000000000000:ℝ) := upper_rpow 11 5 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(1537241421/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLight : (759/160:ℝ)*(1/19:ℝ)^(11/5:ℝ)+(30833233761461/160000000000000:ℝ)≤(1/5:ℝ) := by
    linarith only [rA]
  have rB : (474375000000000/30833233761461:ℝ)^(5/3:ℝ)≤(11896372175359/125000000000:ℝ) := upper_rpow 5 3 (by norm_num) (by norm_num : 0≤(474375000000000/30833233761461:ℝ)) (by norm_num : 0≤(11896372175359/125000000000:ℝ)) (by norm_num) (by norm_num)
  have rC : (1/19:ℝ)^(46/13:ℝ)≤(29866173/1000000000000:ℝ) := upper_rpow 46 13 (by norm_num) (by norm_num : 0≤(1/19:ℝ)) (by norm_num : 0≤(29866173/1000000000000:ℝ)) (by norm_num) (by norm_num)
  have hLoss : (299/160:ℝ)*(474375000000000/30833233761461:ℝ)^(5/3:ℝ)*(1/19:ℝ)^(46/13:ℝ)
      ≤ (12881/1484375:ℝ) := by
    have h := mul_le_mul rB rC (Real.rpow_nonneg (by norm_num : 0≤(1/19:ℝ)) (46/13:ℝ))
      (by norm_num : 0≤(11896372175359/125000000000:ℝ))
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : 0≤(299/160:ℝ))
    linarith only [h']
  obtain ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,huMass,hu⟩ := from_band
    (a := (16/5:ℝ)) (b := (33/10:ℝ)) (s₀ := (1/20:ℝ)) (γ := (1/250:ℝ))
    (A := (759/160:ℝ)) (B₀ := (30833233761461/160000000000000:ℝ)) (c := (5/4:ℝ)) (l := (1/5:ℝ))
    (by norm_num) hp₀ hp₁ hw₀ hw₁ hw₂ hw₃ hMass hTail (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by convert hCo using 1 <;> norm_num) (by norm_num)
    (by convert low using 1 <;> norm_num) (by convert hLight using 1 <;> norm_num)
    (by norm_num) (by norm_num) (by convert hLoss using 1 <;> norm_num)
  have root : (3:ℝ)^(5/16:ℝ)≤(3441/2441:ℝ) := upper_rpow 5 16 (by norm_num) (by norm_num : 0≤(3:ℝ)) (by norm_num : 0≤(3441/2441:ℝ)) (by norm_num) (by norm_num)
  have hK : (1147/1000:ℝ)≤K := (trial_one_lower (a := (16/5:ℝ)) (by norm_num) hp₀ (by norm_num)
    (by convert root using 1 <;> norm_num)).trans hTrial
  have aCap : (657096919/800000000:ℝ)≤(1000/1147:ℝ)^(33/23:ℝ) := lower_rpow 33 23 (by norm_num) (by norm_num : 0≤(1000/1147:ℝ)) (by norm_num : 0≤(657096919/800000000:ℝ)) (by norm_num) (by norm_num)
  have bCap : (297221899629/250000000000:ℝ)≤(1294/1147:ℝ)^(33/23:ℝ) := lower_rpow 33 23 (by norm_num) (by norm_num : 0≤(1294/1147:ℝ)) (by norm_num : 0≤(297221899629/250000000000:ℝ)) (by norm_num) (by norm_num)
  have hq : (33/23:ℝ)≤p/(p-1) := by
    have h := conjugate_antitone (show 1<p by linarith only [hp₀]) hp₁
    convert h using 1 <;> norm_num
  have hCap := cap_at_constant_lower (show 1≤(33/23:ℝ) by norm_num) hq (by norm_num) hK hHalf
  refine ⟨u₁,u₂,u₃,hu₁,hu₂,hu₃,?_,hu⟩
  rw [huMass]
  have h : 1+(1/250:ℝ)≤((1/(1147/1000:ℝ))^(33/23:ℝ)+(2-1/(1147/1000:ℝ))^(33/23:ℝ))/2 := by
    have e₁ : 1/(1147/1000:ℝ)=(1000/1147:ℝ) := by norm_num
    have e₂ : 2-1/(1147/1000:ℝ)=(1294/1147:ℝ) := by norm_num
    rw [e₂,e₁]
    linarith only [aCap,bCap]
  exact h.trans hCap


end HlawkaDualTwoLightBands

end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaDualTwoLightBands

namespace HlawkaDualTwoLightScalar

set_option autoImplicit false

private theorem trial_at_one {p : ℝ} (hp : 1<p) :
    (3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1))≤cyclicConstant p := by
  have hp₀ : 0<p := zero_lt_one.trans hp
  have hC : 1<(3:ℝ)^(1/p) := by
    have h := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (1:ℝ)<3)
      (one_div_pos.mpr hp₀)
    simpa only [Real.one_rpow] using h
  have hB : cyclicB p 1=2 := by
    unfold cyclicB
    simp only [sub_self,abs_zero,Real.zero_rpow hp₀.ne',mul_zero,zero_add,
      ← Real.rpow_mul (by norm_num : 0≤(2:ℝ)),mul_one_div_cancel hp₀.ne',Real.rpow_one]
  have hA : cyclicA p 1=(3:ℝ)^(1/p) := by norm_num [cyclicA,Real.one_rpow]
  have base : cyclicRatio p 1=(3:ℝ)^(1/p)/(3*((3:ℝ)^(1/p)-1)) := by
    unfold cyclicRatio
    rw [hA,hB]
    norm_num only [sub_self,abs_one,show 2-(1:ℝ)=1 by norm_num,mul_one,abs_one]
    field_simp [show (3:ℝ)^(1/p)-1≠0 by linarith only [hC]] <;> ring
  rw [← base]
  exact cyclicRatio_le_constant hp (by norm_num)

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

private theorem four_275330 {p w₀ w₁ w₂ w₃ : ℝ} (hp₀ : (11/4:ℝ)≤p) (hp₁ : p≤(33/10:ℝ))
    (hw₀ : 0<w₀) (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) (hHalf : w₀≤1/2)
    (hTail : w₂+w₃≤1/25 ∨ ((14/5:ℝ)≤p ∧ w₂+w₃≤1/20)) :
    FourMomentBudget p (w₀*(1/cyclicConstant p)^(p/(p-1))+(1-w₀)*(2-1/cyclicConstant p)^(p/(p-1)))
      w₀ w₁ w₂ w₃ := by
  have hpos : 1<p := by linarith
  have hTrial := trial_at_one hpos
  have hTail₅ : w₂+w₃≤1/20 := by
    rcases hTail with h | ⟨_,h⟩
    · linarith only [h]
    · exact h
  by_cases h₀ : p<(14/5:ℝ)
  · have hTail₄ : w₂+w₃≤1/25 := by
      rcases hTail with h | ⟨h,_⟩
      · exact h
      · linarith only [h,h₀]
    exact band0 hp₀ h₀.le hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₄
  by_cases h₁ : p≤(57/20:ℝ)
  · exact band1 (le_of_not_gt h₀) h₁ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅
  by_cases h₂ : p≤(29/10:ℝ)
  · exact band2 (le_of_not_ge h₁) h₂ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅
  by_cases h₃ : p≤3
  · exact band3 (le_of_not_ge h₂) h₃ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅
  by_cases h₄ : p≤(31/10:ℝ)
  · exact band4 (le_of_not_ge h₃) h₄ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅
  by_cases h₅ : p≤(16/5:ℝ)
  · exact band5 (le_of_not_ge h₄) h₅ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅
  exact band6 (le_of_not_ge h₅) hp₁ hTrial hw₀ hw₁ hw₂ hw₃ hMass hHalf hTail₅

theorem two_light_275330 {p : ℝ} (hp₀ : (11/4:ℝ)≤p) (hp₁ : p≤(33/10:ℝ))
    (w : Fin 4 → ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hTail : w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  exact scalar_budget_of_four (by linarith) w hw
    (four_275330 hp₀ hp₁ (hw 0) (hw 1) (hw 2) (hw 3) hsum hHalf hTail)

theorem two_light_any_pair_275330 {p : ℝ} (hp₀ : (11/4:ℝ)≤p) (hp₁ : p≤(33/10:ℝ))
    (w : Fin 4 → ℝ) (hw : ∀ i,0<w i) (hMass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hTail : (w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
      (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
      (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20))) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hsum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using hMass
  rcases hTail with h | h | h
  · exact two_light_275330 hp₀ hp₁ w hw hMass hHalf h
  · obtain ⟨a,b,c,ha,hb,hc,hB,hF⟩ := four_275330 hp₀ hp₁ (hw 0) (hw 2) (hw 1) (hw 3)
      (by linarith only [hsum]) hHalf h
    apply scalar_budget_of_four (by linarith) w hw
    refine ⟨b,a,c,hb,ha,hc,by linarith only [hB],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₂ f₁ f₃ (by linarith only [hf])
    linarith only [h]
  · obtain ⟨a,b,c,ha,hb,hc,hB,hF⟩ := four_275330 hp₀ hp₁ (hw 0) (hw 3) (hw 2) (hw 1)
      (by linarith only [hsum]) hHalf h
    apply scalar_budget_of_four (by linarith) w hw
    refine ⟨c,b,a,hc,hb,ha,by linarith only [hB],?_⟩
    intro f₀ f₁ f₂ f₃ hf
    have h := hF f₀ f₃ f₂ f₁ (by linarith only [hf])
    linarith only [h]


end HlawkaDualTwoLightScalar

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
        ((11/4:ℝ)≤p ∧
          ((w 2+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 3≤1/20)) ∨
          (w 1+w 3≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 1+w 3≤1/20)) ∨
          (w 2+w 1≤1/25 ∨ ((14/5:ℝ)≤p ∧ w 2+w 1≤1/20)))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p _ hpU w hw hsum hhalf _ _ q K cap _ hcapw hCut
  have hp : 1<p := by linarith only [hCut.1]
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp] : 0<p-1)).2 (by linarith)
  have hK : 1≤cyclicConstant p := one_le_cyclicConstant hp
  have hinv : 1/cyclicConstant p≤1 := (div_le_iff₀ (by linarith : 0<cyclicConstant p)).2 (by linarith)
  have hn := mul_nonneg (zero_le_one.trans hq) (mul_nonneg (by linarith only [hhalf] : 0≤1-2*w 0)
    (sub_nonneg.mpr hinv))
  have lower := HlawkaDualInterpolation.light_cap_lower hq hK (hw 0) hhalf.le
  have hCap : 1≤cap := (show 1≤1+(p/(p-1))*((1-2*w 0)*(1-1/cyclicConstant p)) by linarith only [hn]).trans lower
  have hwp (i : Fin 4) : 0<w i := by linarith only [hCap,hcapw i]
  change HlawkaSchatten.Threshold.ScalarBudget (p/(p-1)) w cap
  exact HlawkaDualTwoLightScalar.two_light_any_pair_275330 hCut.1 (by linarith only [hpU])
    w hwp hsum hhalf.le hCut.2

#print axioms solution
