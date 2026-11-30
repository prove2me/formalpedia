-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_light_scalar_budget_through_320_outside_two_light_outside_activation_outside_activation_corners_055_balanced_half
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T19:03:05.777848+00:00
-- url     : https://prove2.me/submissions/067048be-17dc-4c43-869f-c5da7b3fe284

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Theorems.hex_cf.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_balanced_half_relative_estimates
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Set.Basic

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
section
open Set Real
open scoped BigOperators
namespace HlawkaDualHalfFar
noncomputable def perspective (p m f : ℝ) : ℝ := m*|f/m|^p

private theorem convex_abs_power {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ univ (fun f : ℝ ↦ |f|^p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  have hTriangle : |a*x+b*y| ≤ a*|x|+b*|y| := by
    simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
  apply (Real.rpow_le_rpow (abs_nonneg _) hTriangle (zero_le_one.trans hp)).trans
  simpa only [smul_eq_mul] using (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem perspective_jensen {ι : Type*} [Fintype ι] {p M : ℝ} {l m f : ι → ℝ}
    (hp : 1 ≤ p) (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, 0 < m i)
    (hM : 0 < M) (hMass : M = ∑ i, l i*m i) :
    perspective p M (∑ i, l i*f i) ≤ ∑ i, l i*perspective p (m i) (f i) := by
  let u i := l i*m i/M
  have hu i : 0 ≤ u i := div_nonneg (mul_nonneg (hl i) (hm i).le) hM.le
  have hu₁ : ∑ i, u i = 1 := by
    simp only [u, ← Finset.sum_div, ← hMass, div_self hM.ne']
  have eq_mean : (∑ i, u i*(f i/m i)) = (∑ i, l i*f i)/M := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [(hm i).ne', hM.ne']
  have j := (convex_abs_power hp).map_sum_le (t := Finset.univ) (w := u) (p := fun i ↦ f i/m i)
    (fun i _ ↦ hu i) hu₁ (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, eq_mean] at j
  have b := mul_le_mul_of_nonneg_left j hM.le
  unfold perspective
  rw [Finset.mul_sum] at b
  have same : ∑ i, M*(u i*|f i/m i|^p) = ∑ i, l i*(m i*|f i/m i|^p) := by
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [u]; field_simp [hM.ne']
  rwa [same] at b
def lightMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  ![e+(1-3*e)*u 0,e+(1-3*e)*(1-u 0)*u 1,e+(1-3*e)*(1-u 0)*(1-u 1)]

def ray {R : Type*} [Ring R] (u : Fin 4 → R) : Fin 3 → R := ![u 2, u 2+(1-u 2)*u 3, 1]

def lightValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) (i : Fin 3) : R :=
  lightMass e u i * ray u i

def positiveProfile {R : Type*} (m : Fin 3 → R) (mean : R) : Fin 4 → R :=
  ![m 0,m 1,m 2,mean]

def pairedProfile {R : Type*} [Add R] (m : Fin 3 → R) : Fin 3 → R :=
  ![m 0+m 1,m 0+m 2,m 1+m 2]

def cubePositiveMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightMass e u) 1

def cubePositiveValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 4 → R :=
  positiveProfile (lightValue e u) (∑ i, lightValue e u i)

def cubePairMass {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightMass e u)

def cubePairValue {R : Type*} [Ring R] (e : R) (u : Fin 4 → R) : Fin 3 → R :=
  pairedProfile (lightValue e u)

def relativeCoeff {R : Type*} [Ring R] (c : R) : Fin 4 → R := ![1-c,1-c,1-c,1+c]

noncomputable def cubeGap (p e c : ℝ) (u : Fin 4 → ℝ) : ℝ :=
  (∑ i, relativeCoeff c i*perspective p (cubePositiveMass e u i) (cubePositiveValue e u i)) -
    ∑ j, perspective p (cubePairMass e u j) (cubePairValue e u j)

def CoveredBox (e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc (27/10:ℝ) (11/4), ∀ u : Fin 4 → ℝ,
    (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

end HlawkaDualHalfFar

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

open MeasureTheory Set HlawkaDualHalfHinge
open scoped BigOperators Interval

namespace HlawkaDualHalfNearEqual

set_option autoImplicit false

private noncomputable def bandWeight (p t : ℝ) : ℝ := p*(p-1)*t^(p-2)

private theorem bandWeight_continuous {p : ℝ} (hp : 2≤p) : Continuous (bandWeight p) := by
  have pow : Continuous (fun t : ℝ ↦ t^(p-2)) := continuous_id.rpow_const (fun _ ↦ Or.inr (by linarith))
  exact continuous_const.mul pow

private theorem hinge_contrast_continuous (v k : Fin 7 → ℝ) :
    Continuous (fun t ↦ ∑ i, k i * hinge (v i-t)) := by
  apply continuous_finsetSum
  intro i _
  unfold hinge
  fun_prop

private theorem hinge_contrast_integral {p : ℝ} (hp : 2≤p) (v k : Fin 7 → ℝ)
    (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..1, (∑ i, k i*hinge (v i-t))*bandWeight p t) = ∑ i, k i*(v i)^p := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · congr 1
    ext i
    rw [intervalIntegral.integral_const_mul]
    unfold bandWeight
    rw [integral_hinge hp (hv i).1 (hv i).2]
  · intro i _
    have hHinge : Continuous (fun t ↦ hinge (v i-t)) := by unfold hinge; fun_prop
    exact (continuous_const.mul (hHinge.mul (bandWeight_continuous hp))).intervalIntegrable ..

private theorem hinge_contrast_band {p l : ℝ} (hp : 2≤p) (hl : 0≤l)
    (v k : Fin 7 → ℝ) (hv : ∀ i, v i ∈ Icc l 1)
    (hzero : ∀ t, t≤l → (∑ i, k i*hinge (v i-t))=0)
    (hpos : ∀ t, 0≤∑ i, k i*hinge (v i-t)) :
    (p*(p-1)/2)*l^(p-2)*(∑ i, k i*(v i)^2) ≤ (∑ i, k i*(v i)^p) ∧
      (∑ i, k i*(v i)^p) ≤ (p*(p-1)/2)*(∑ i, k i*(v i)^2) := by
  let G : ℝ→ℝ := fun t ↦ ∑ i, k i*hinge (v i-t)
  let lo := p*(p-1)/2*l^(p-2)
  let hi := p*(p-1)/2
  have hc := hinge_contrast_continuous v k
  have hv₀ (i : Fin 7) : v i ∈ Icc (0:ℝ) 1 := ⟨hl.trans (hv i).1, (hv i).2⟩
  have realBand (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      lo*(G t*2) ≤ G t*bandWeight p t ∧ G t*bandWeight p t ≤ hi*(G t*2) := by
    by_cases h : t≤l
    · have hg : G t=0 := hzero t h
      simp [hg]
    have hlow := Real.rpow_le_rpow hl (le_of_not_ge h) (show 0≤p-2 by linarith)
    have hhigh := Real.rpow_le_rpow ht.1 ht.2 (show 0≤p-2 by linarith)
    rw [Real.one_rpow] at hhigh
    have scale : 0≤G t*(p*(p-1)) := mul_nonneg (hpos t) (mul_nonneg (by linarith) (by linarith))
    have hlo := mul_le_mul_of_nonneg_left hlow scale
    have hhi := mul_le_mul_of_nonneg_left hhigh scale
    dsimp only [lo, hi, bandWeight]
    constructor <;> nlinarith only [hlo,hhi]
  have int2 : (∫ t in (0:ℝ)..1, G t*2)=∑ i, k i*(v i)^2 := by
    have h := hinge_contrast_integral (by norm_num : (2:ℝ)≤2) v k hv₀
    simpa only [bandWeight, sub_self, Real.rpow_zero,
      show (2:ℝ)*(2-1)*1=2 by norm_num, Real.rpow_two] using h
  have gi : IntervalIntegrable (fun t ↦ G t*bandWeight p t) volume 0 1 :=
    (hc.mul (bandWeight_continuous hp)).intervalIntegrable ..
  have g2 : Continuous (fun t ↦ G t*2) := hc.mul continuous_const
  have gl : IntervalIntegrable (fun t ↦ lo*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have gu : IntervalIntegrable (fun t ↦ hi*(G t*2)) volume 0 1 :=
    (continuous_const.mul g2).intervalIntegrable ..
  have lower := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1)
    gl gi (fun t ht ↦ (realBand t ht).1)
  have upper := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) gi gu
    (fun t ht ↦ (realBand t ht).2)
  dsimp only [G] at int2 lower upper
  rw [intervalIntegral.integral_const_mul, int2, hinge_contrast_integral hp v k hv₀] at lower upper
  exact ⟨lower, upper⟩

private theorem hinge_smul {a x : ℝ} (ha : 0≤a) : hinge (a*x)=a*hinge x := by
  unfold hinge
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right h,max_eq_right (mul_nonneg ha h)]
  · rw [max_eq_left h.le,max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha h.le),mul_zero]

private theorem pair_mean_in {a b x y l : ℝ} (ha : 0<a) (hb : 0<b)
    (hx : x ∈ Icc l 1) (hy : y ∈ Icc l 1) : (a*x+b*y)/(a+b) ∈ Icc l 1 := by
  refine ⟨(le_div_iff₀ (add_pos ha hb)).2 ?_, (div_le_iff₀ (add_pos ha hb)).2 ?_⟩
  · have hl := add_le_add (mul_le_mul_of_nonneg_left hx.1 ha.le) (mul_le_mul_of_nonneg_left hy.1 hb.le)
    linarith only [hl]
  · have hu := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha.le) (mul_le_mul_of_nonneg_left hy.2 hb.le)
    linarith only [hu]

private theorem pair_sq {a b x y : ℝ} (h : 0<a+b) :
    a*x^2+b*y^2-(a+b)*((a*x+b*y)/(a+b))^2=(a*b/(a+b))*(x-y)^2 := by
  field_simp [h.ne']
  ring

theorem relative_gap {p η a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P := by
  let M := a*x+b*y+c*z
  let X := (a*x+b*y)/(a+b)
  let Y := (a*x+c*z)/(a+c)
  let Z := (b*y+c*z)/(b+c)
  let V : Fin 7 → ℝ := ![x,y,z,M,X,Y,Z]
  let K₁ : Fin 7 → ℝ := ![a,b,c,-1,0,0,0]
  let K₂ : Fin 7 → ℝ := ![a,b,c,1,-(a+b),-(a+c),-(b+c)]
  have hA : 0<a := hη.trans_le ha
  have hB : 0<b := hη.trans_le hb
  have hC : 0<c := hη.trans_le hc
  have hη₁ : 0<1-η := by linarith only [ha,hB,hC,hMass]
  have mI : M∈Icc (1/2:ℝ) 1 := by
    dsimp only [M]
    have low := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.1 hA.le)
      (mul_le_mul_of_nonneg_left hy.1 hB.le)) (mul_le_mul_of_nonneg_left hz.1 hC.le)
    have high := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx.2 hA.le)
      (mul_le_mul_of_nonneg_left hy.2 hB.le)) (mul_le_mul_of_nonneg_left hz.2 hC.le)
    exact ⟨by linarith only [low,hMass],by linarith only [high,hMass]⟩
  have X_I : X∈Icc (1/2:ℝ) 1 := pair_mean_in hA hB hx hy
  have Y_I : Y∈Icc (1/2:ℝ) 1 := pair_mean_in hA hC hx hz
  have Z_I : Z∈Icc (1/2:ℝ) 1 := pair_mean_in hB hC hy hz
  have hV (i : Fin 7) : V i∈Icc (1/2:ℝ) 1 := by
    fin_cases i
    exacts [hx,hy,hz,mI,X_I,Y_I,Z_I]
  have prodX : (a+b)*X=a*x+b*y := by dsimp only [X]; field_simp [show a+b≠0 by positivity]
  have prodY : (a+c)*Y=a*x+c*z := by dsimp only [Y]; field_simp [show a+c≠0 by positivity]
  have prodZ : (b+c)*Z=b*y+c*z := by dsimp only [Z]; field_simp [show b+c≠0 by positivity]
  have subMean (t : ℝ) : a*(x-t)+b*(y-t)+c*(z-t)=M-t := by
    dsimp only [M]
    nlinarith only [congrArg (fun u : ℝ ↦ t*u) hMass]
  have hinge₂ {a' X' r : ℝ} (ha' : 0≤a') : hinge (a'*(X'-r))=a'*hinge (X'-r) := hinge_smul ha'
  have pos₁ (t : ℝ) : 0≤∑ i, K₁ i*hinge (V i-t) := by
    have hxₕ := le_max_right 0 (x-t)
    have hyₕ := le_max_right 0 (y-t)
    have hzₕ := le_max_right 0 (z-t)
    have n := add_nonneg (add_nonneg (mul_nonneg hA.le (le_max_left 0 (x-t)))
      (mul_nonneg hB.le (le_max_left 0 (y-t)))) (mul_nonneg hC.le (le_max_left 0 (z-t)))
    have l := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxₕ hA.le)
      (mul_le_mul_of_nonneg_left hyₕ hB.le)) (mul_le_mul_of_nonneg_left hzₕ hC.le)
    rw [subMean t] at l
    have j := max_le n l
    simp [Fin.sum_univ_succ,V,K₁,hinge]
    linarith only [j]
  have pos₂ (t : ℝ) : 0≤∑ i, K₂ i*hinge (V i-t) := by
    have h := hinge_hlawka (a*(x-t)) (b*(y-t)) (c*(z-t))
    rw [subMean t,
      show a*(x-t)+b*(y-t)=(a+b)*(X-t) by nlinarith only [prodX],
      show a*(x-t)+c*(z-t)=(a+c)*(Y-t) by nlinarith only [prodY],
      show b*(y-t)+c*(z-t)=(b+c)*(Z-t) by nlinarith only [prodZ],
      hinge₂ (add_nonneg hA.le hB.le),hinge₂ (add_nonneg hA.le hC.le),hinge₂ (add_nonneg hB.le hC.le),
      hinge₂ hA.le,hinge₂ hB.le,hinge₂ hC.le] at h
    simp [Fin.sum_univ_succ,V,K₂]
    linarith only [h]
  have hBelow {v t : ℝ} (hv : v∈Icc (1/2:ℝ) 1) (ht : t≤1/2) : hinge (v-t)=v-t :=
    max_eq_right (sub_nonneg.mpr (ht.trans hv.1))
  have zero₁ (t : ℝ) (ht : t≤1/2) : (∑ i, K₁ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₁,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht]
    linarith only [subMean t]
  have zero₂ (t : ℝ) (ht : t≤1/2) : (∑ i, K₂ i*hinge (V i-t))=0 := by
    simp [Fin.sum_univ_succ,V,K₂,hBelow hx ht,hBelow hy ht,hBelow hz ht,hBelow mI ht,
      hBelow X_I ht,hBelow Y_I ht,hBelow Z_I ht]
    dsimp only [M]
    nlinarith only [prodX,prodY,prodZ,congrArg (fun u : ℝ ↦ t*u) hMass]
  have vPower := (hinge_contrast_band hp (by norm_num) V K₁ hV zero₁ pos₁).2
  have jPower := (hinge_contrast_band hp (by norm_num) V K₂ hV zero₂ pos₂).1
  simp [Fin.sum_univ_succ, V, K₁, K₂] at vPower jPower
  rw [show (2:ℝ)⁻¹=1/2 by norm_num] at jPower
  have var : a*x^2+b*y^2+c*z^2-M^2=a*b*(x-y)^2+a*c*(x-z)^2+b*c*(y-z)^2 := by
    have fact := congrArg (fun u : ℝ ↦ u*(a*x^2+b*y^2+c*z^2)) hMass
    dsimp only [M]
    nlinarith only [fact]
  have stronger {a' b' c' : ℝ} (ha' : 0<a') (hb' : 0<b') (hc' : η≤c') (hM' : a'+b'+c'=1) :
      η/(1-η)*(a'*b')≤a'*b'/(a'+b')-a'*b' := by
    have sum := add_pos ha' hb'
    have heq : a'*b'/(a'+b')-a'*b'=a'*b'*(c'/(a'+b')) := calc
      _ = a'*b'*((1-(a'+b'))/(a'+b')) := by field_simp [sum.ne'] <;> ring
      _ = _ := by rw [show 1-(a'+b')=c' by linarith only [hM'] ]
    have hu : a'+b'≤1-η := by linarith only [hc',hM']
    rw [heq,mul_comm (η/(1-η))]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ (hη.le.trans hc') hc' sum hu) (mul_nonneg ha'.le hb'.le)
  have sX := mul_le_mul_of_nonneg_right (stronger hA hB hc hMass) (sq_nonneg (x-y))
  have sY := mul_le_mul_of_nonneg_right (stronger hA hC hb (by linarith only [hMass])) (sq_nonneg (x-z))
  have sZ := mul_le_mul_of_nonneg_right (stronger hB hC ha (by linarith only [hMass])) (sq_nonneg (y-z))
  have jLower : η/(1-η)*(a*x^2+b*y^2+c*z^2-M^2)≤
      a*x^2+b*y^2+c*z^2+M^2-((a+b)*X^2+(a+c)*Y^2+(b+c)*Z^2) := by
    have pX := pair_sq (x:=x) (y:=y) (add_pos hA hB)
    have pY := pair_sq (x:=x) (y:=z) (add_pos hA hC)
    have pZ := pair_sq (x:=y) (y:=z) (add_pos hB hC)
    change a*x^2+b*y^2-(a+b)*X^2=(a*b/(a+b))*(x-y)^2 at pX
    change a*x^2+c*z^2-(a+c)*Y^2=(a*c/(a+c))*(x-z)^2 at pY
    change b*y^2+c*z^2-(b+c)*Z^2=(b*c/(b+c))*(y-z)^2 at pZ
    rw [var]
    nlinarith only [pX,pY,pZ,var,sX,sY,sZ]
  have t₁ := mul_le_mul_of_nonneg_left vPower (mul_nonneg (div_nonneg hη.le hη₁.le)
    (Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) (p-2)))
  have coeff : 0≤p*(p-1)/2*(1/2:ℝ)^(p-2) := mul_nonneg
    (div_nonneg (mul_nonneg (by linarith only [hp]) (by linarith only [hp])) (by norm_num))
    (Real.rpow_nonneg (by norm_num) _)
  have t₂ := mul_le_mul_of_nonneg_left jLower coeff
  change η/(1-η)*(1/2:ℝ)^(p-2)*(a*x^p+b*y^p+c*z^p-M^p)≤
      a*x^p+b*y^p+c*z^p+M^p-((a+b)*X^p+(a+c)*Y^p+(b+c)*Z^p)
  nlinarith only [t₁,t₂,jPower]


theorem gap_bound {p η reserve a b c x y z : ℝ} (hp : 2≤p) (hη : 0<η)
    (ha : η≤a) (hb : η≤b) (hc : η≤c) (hMass : a+b+c=1)
    (hx : x ∈ Icc (1/2:ℝ) 1) (hy : y ∈ Icc (1/2:ℝ) 1) (hz : z ∈ Icc (1/2:ℝ) 1)
    (hReserve : reserve≤(η/(1-η))*(1/2:ℝ)^(p-2)) :
    let M := a*x+b*y+c*z
    let A := a*x^p+b*y^p+c*z^p
    let B := M^p
    let P := (a+b)*((a*x+b*y)/(a+b))^p+(a+c)*((a*x+c*z)/(a+c))^p+
      (b+c)*((b*y+c*z)/(b+c))^p
    B≤A ∧ P≤(1-reserve)*A+(1+reserve)*B := by
  intro M A B P
  have hA := hη.le.trans ha
  have hB := hη.le.trans hb
  have hC := hη.le.trans hc
  have hAB : 0<a+b := add_pos (hη.trans_le ha) (hη.trans_le hb)
  have eq₁ : a+b+c=1 := hMass
  have eq₂ : a/(a+b)+b/(a+b)=1 := by field_simp [hAB.ne']
  have hx₀ : x∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hx.1
  have hy₀ : y∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hy.1
  have hz₀ : z∈Ici (0:ℝ) := by exact (by norm_num : (0:ℝ)≤1/2).trans hz.1
  have hab₀ : (a*x+b*y)/(a+b)∈Ici (0:ℝ) := div_nonneg
    (add_nonneg (mul_nonneg hA hx₀) (mul_nonneg hB hy₀)) hAB.le
  have power := convexOn_rpow (show 1≤p by linarith only [hp])
  have ab := power.2 hx₀ hy₀ (div_nonneg hA hAB.le) (div_nonneg hB hAB.le) eq₂
  have abc := power.2 hab₀ hz₀ hAB.le hC eq₁
  simp only [smul_eq_mul] at ab abc
  rw [show a/(a+b)*x+b/(a+b)*y=(a*x+b*y)/(a+b) by ring] at ab
  have multiply := mul_le_mul_of_nonneg_left ab hAB.le
  have abx : (a+b)*((a*x+b*y)/(a+b))=a*x+b*y := by field_simp [hAB.ne']
  have abp : (a+b)*(a/(a+b)*x^p+b/(a+b)*y^p)=a*x^p+b*y^p := by
    field_simp [hAB.ne'] <;> ring
  rw [abp] at multiply
  rw [abx] at abc
  have avg : B≤A := by dsimp only [A,B,M]; linarith only [multiply,abc]
  have g := relative_gap hp hη ha hb hc hMass hx hy hz
  change (η/(1-η))*(1/2:ℝ)^(p-2)*(A-B)≤A+B-P at g
  have step := mul_le_mul_of_nonneg_right hReserve (sub_nonneg.mpr avg)
  exact ⟨avg,by nlinarith only [g,step]⟩


end HlawkaDualHalfNearEqual

end

section

open Set HlawkaDualHalfFar
open scoped BigOperators

namespace HlawkaDualHalfAllRays

set_option autoImplicit false

noncomputable def rows (p a b d x y z : ℝ) : ℝ := a*|x|^p+b*|y|^p+d*|z|^p

noncomputable def meanPower (p a b d x y z : ℝ) : ℝ := |a*x+b*y+d*z|^p

noncomputable def pairs (p a b d x y z : ℝ) : ℝ :=
  perspective p (a+b) (a*x+b*y)+perspective p (a+d) (a*x+d*z)+perspective p (b+d) (b*y+d*z)

def RelativeBound (p reserve a b d x y z : ℝ) : Prop :=
  pairs p a b d x y z≤(1-reserve)*rows p a b d x y z+(1+reserve)*meanPower p a b d x y z

def FarAt (p η reserve : ℝ) : Prop :=
  ∀ u : Fin 4 → ℝ, (∀ i, u i∈Icc (![0,0,-1,0] i) (![1,1,1/2,1] i)) → 0≤cubeGap p η reserve u

private theorem swap_first {p reserve a b d x y z : ℝ} :
    RelativeBound p reserve b a d y x z ↔ RelativeBound p reserve a b d x y z := by
  unfold RelativeBound rows meanPower pairs
  rw [show b+a=a+b by ring,show b*y+a*x=a*x+b*y by ring]
  apply Eq.to_iff
  ac_rfl

private theorem swap_last {p reserve a b d x y z : ℝ} :
    RelativeBound p reserve a d b x z y ↔ RelativeBound p reserve a b d x y z := by
  unfold RelativeBound rows meanPower pairs
  rw [show d+b=b+d by ring,show d*z+b*y=b*y+d*z by ring,
    show a*x+d*z+b*y=a*x+b*y+d*z by ring]
  apply Eq.to_iff
  ac_rfl

private theorem masses_in_chart {η a b d : ℝ} (hη : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1) :
    ∃ r s : ℝ, r∈Icc 0 1 ∧ s∈Icc 0 1 ∧
      (η+(1-3*η)*r=a) ∧ (η+(1-3*η)*(1-r)*s=b) ∧
      (η+(1-3*η)*(1-r)*(1-s)=d) := by
  let r := (a-η)/(1-3*η)
  let rem := b+d-2*η
  have den : 0<1-3*η := by linarith only [hη]
  have rem₀ : 0≤rem := by dsimp only [rem]; linarith only [hb,hd]
  have hr : r∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr ha) den.le,
    (div_le_one den).2 (by linarith only [mass,hb,hd])⟩
  have rEq : (1-3*η)*r=a-η := by dsimp only [r]; field_simp [den.ne']
  have remEq : (1-3*η)*(1-r)=rem := by dsimp only [rem]; nlinarith only [rEq,mass]
  by_cases h : rem=0
  · have bb : b=η := by dsimp only [rem] at h; linarith only [h,hb,hd]
    have dd : d=η := by dsimp only [rem] at h; linarith only [h,hb,hd]
    refine ⟨r,0,hr,by norm_num,by linarith only [rEq],?_,?_⟩
    · simp [bb]
    · rw [remEq,h,dd]; ring
  · have remP : 0<rem := lt_of_le_of_ne rem₀ (Ne.symm h)
    let s := (b-η)/rem
    have hs : s∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hb) rem₀,
      (div_le_one remP).2 (by dsimp only [rem]; linarith only [hd])⟩
    have bEq : rem*s=b-η := by dsimp only [s]; field_simp [h]
    refine ⟨r,s,hr,hs,by linarith only [rEq],?_,?_⟩
    · rw [remEq,bEq]; ring
    · rw [remEq]; dsimp only [rem] at *; nlinarith only [bEq]

private theorem half_far {p η reserve a b d x y : ℝ}
    (hη : η<1/3)
    (ha : 0<a) (hb : 0<b) (hd : 0<d) (ma : η≤a) (mb : η≤b) (md : η≤d)
    (mass : a+b+d=1) (hx : -1≤x) (hxy : x≤y) (hy : y≤1) (hFar : x≤1/2)
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y 1 := by
  obtain ⟨r,s,hr,hs,ra,rb,rd⟩ := masses_in_chart hη ma mb md mass
  let t := (y-x)/(1-x)
  have den : 0<1-x := by linarith only [hFar]
  have ht : t∈Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hxy) den.le,
    (div_le_one den).2 (by linarith only [hy])⟩
  have ray_eq : x+(1-x)*t=y := by dsimp only [t]; field_simp [den.ne']; ring
  let u : Fin 4→ℝ := ![r,s,x,t]
  have hU (i : Fin 4) : u i∈Icc (![0,0,-1,0] i) (![1,1,1/2,1] i) := by
    fin_cases i
    exacts [hr,hs,⟨hx,hFar⟩,ht]
  have m0 : lightMass η u 0=a := ra
  have m1 : lightMass η u 1=b := rb
  have m2 : lightMass η u 2=d := rd
  have x0 : ray u 0=x := rfl
  have x1 : ray u 1=y := ray_eq
  have x2 : ray u 2=1 := rfl
  have v0 : lightValue η u 0=a*x := by simp only [lightValue,m0,x0]
  have v1 : lightValue η u 1=b*y := by simp only [lightValue,m1,x1]
  have v2 : lightValue η u 2=d*1 := by simp only [lightValue,m2,x2]
  have gate := covered u hU
  have g : cubeGap p η reserve u =
      (1-reserve)*rows p a b d x y 1+(1+reserve)*meanPower p a b d x y 1-pairs p a b d x y 1 := by
    unfold cubeGap cubePositiveMass cubePositiveValue cubePairMass cubePairValue
    simp [Fin.sum_univ_three, Fin.sum_univ_four, relativeCoeff, positiveProfile, pairedProfile,
      m0,m1,m2,v0,v1,v2,rows,meanPower,pairs]
    have k0 : perspective p a (a*x)=a*|x|^p := by
      unfold perspective
      rw [show a*x/a=x by field_simp [ha.ne'] ]
    have k1 : perspective p b (b*y)=b*|y|^p := by
      unfold perspective
      rw [show b*y/b=y by field_simp [hb.ne'] ]
    have k2 : perspective p d d=d := by
      unfold perspective
      rw [div_self hd.ne',abs_one,Real.one_rpow,mul_one]
    rw [k0,k1,k2]
    unfold perspective
    simp only [div_one,one_mul]
    ring
  rw [g] at gate
  exact sub_nonneg.mp gate

private theorem normalized_ordered {p η reserve a b d x y : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hx : -1≤x) (hxy : x≤y) (hy : y≤1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y 1 := by
  have a₀ := hη.trans_le ha
  have b₀ := hη.trans_le hb
  have d₀ := hη.trans_le hd
  by_cases h : x≤1/2
  · exact half_far hη₁ a₀ b₀ d₀ ha hb hd mass hx hxy hy h covered
  have hx' : x∈Icc (1/2:ℝ) 1 := ⟨(lt_of_not_ge h).le,hxy.trans hy⟩
  have hy' : y∈Icc (1/2:ℝ) 1 := ⟨hx'.1.trans hxy,hy⟩
  have hNear := (HlawkaDualHalfNearEqual.gap_bound hp hη ha hb hd mass
    hx' hy' (by norm_num : (1:ℝ)∈Icc (1/2) 1) hReserve).2
  have x₀ : 0≤x := by linarith only [hx'.1]
  have y₀ : 0≤y := by linarith only [hy'.1]
  have m₀ : 0≤a*x+b*y+d*1 := by positivity
  have n01 : 0≤(a*x+b*y)/(a+b) := by positivity
  have n02 : 0≤(a*x+d*1)/(a+d) := by positivity
  have n12 : 0≤(b*y+d*1)/(b+d) := by positivity
  simpa only [RelativeBound, rows, meanPower, pairs, perspective, abs_of_nonneg x₀,
      abs_of_nonneg y₀, abs_of_nonneg m₀, abs_of_nonneg n01, abs_of_nonneg n02,
      abs_of_nonneg n12, abs_one] using hNear

private theorem perspective_scale_value (p m f s : ℝ) :
    perspective p m (s*f)=|s|^p*perspective p m f := by
  unfold perspective
  rw [show (s*f)/m=s*(f/m) by ring,abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  ring

private theorem scale_relative {p reserve a b d x y z s : ℝ}
    (h : RelativeBound p reserve a b d x y z) : RelativeBound p reserve a b d (s*x) (s*y) (s*z) := by
  have A : rows p a b d (s*x) (s*y) (s*z)=|s|^p*rows p a b d x y z := by
    unfold rows
    simp only [abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg _)]
    ring
  have B : meanPower p a b d (s*x) (s*y) (s*z)=|s|^p*meanPower p a b d x y z := by
    unfold meanPower
    rw [show a*(s*x)+b*(s*y)+d*(s*z)=s*(a*x+b*y+d*z) by ring,
      abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  have C : pairs p a b d (s*x) (s*y) (s*z)=|s|^p*pairs p a b d x y z := by
    unfold pairs
    rw [show a*(s*x)+b*(s*y)=s*(a*x+b*y) by ring,
      show a*(s*x)+d*(s*z)=s*(a*x+d*z) by ring,
      show b*(s*y)+d*(s*z)=s*(b*y+d*z) by ring]
    simp only [perspective_scale_value]
    ring
  unfold RelativeBound at h ⊢
  rw [A,B,C]
  have positive := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (abs_nonneg s) p)
  nlinarith only [positive]

private theorem at_max_last {p η reserve a b d x y z : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hx : |x|≤ |z|) (hy : |y|≤ |z|)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    RelativeBound p reserve a b d x y z := by
  by_cases hz : z=0
  · rw [hz,abs_zero] at hx hy
    have xz := abs_eq_zero.mp (hx.antisymm (abs_nonneg _))
    have yz := abs_eq_zero.mp (hy.antisymm (abs_nonneg _))
    subst x; subst y; subst z
    have hp₀ : p≠0 := by linarith only [hp]
    simp [RelativeBound,rows,meanPower,pairs,perspective,Real.zero_rpow hp₀]
  have nX : (x/z)∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hz)).2 hx
  have nY : (y/z)∈Icc (-1:ℝ) 1 := by
    apply abs_le.mp
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hz)).2 hy
  have bound : RelativeBound p reserve a b d (x/z) (y/z) 1 := by
    rcases le_total (x/z) (y/z) with le | le
    · exact normalized_ordered hp hη hη₁ ha hb hd mass nX.1 le nY.2 hReserve covered
    · exact swap_first.mp (normalized_ordered hp hη hη₁ hb ha hd (by linarith only [mass])
        nY.1 le nX.2 hReserve covered)
  have h := scale_relative (s:=z) bound
  simpa only [mul_one,show z*(x/z)=x by field_simp [hz],show z*(y/z)=y by field_simp [hz] ] using h

theorem relative_gap_all_rays_at {p η reserve a b d x y z : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    meanPower p a b d x y z≤rows p a b d x y z ∧ RelativeBound p reserve a b d x y z := by
  have ap := hη.trans_le ha
  have bp := hη.trans_le hb
  have dp := hη.trans_le hd
  constructor
  · let m : Fin 3→ℝ := ![a,b,d]
    let f : Fin 3→ℝ := ![a*x,b*y,d*z]
    have hm (i : Fin 3) : 0<m i := by fin_cases i; exacts [ap,bp,dp]
    have ht : (1:ℝ)=∑ i, (fun _ : Fin 3 ↦ (1:ℝ)) i*m i := by
      simpa [Fin.sum_univ_three,m] using mass.symm
    have h := perspective_jensen (l:=fun _ : Fin 3 ↦ (1:ℝ)) (m:=m) (f:=f)
      (by linarith only [hp] : 1≤p) (fun _ ↦ zero_le_one) hm zero_lt_one ht
    simpa [Fin.sum_univ_three,perspective,m,f,rows,meanPower,ap.ne',bp.ne',dp.ne',mul_div_cancel_left₀] using h
  rcases le_total |x| |z| with hx | hx
  · rcases le_total |y| |z| with hy | hy
    · exact at_max_last hp hη hη₁ ha hb hd mass hx hy hReserve covered
    · exact swap_last.mp (at_max_last hp hη hη₁ ha hd hb (by linarith only [mass])
        (hx.trans hy) hy hReserve covered)
  · rcases le_total |y| |x| with hy | hy
    · have h := at_max_last (x:=y) (y:=z) (z:=x) hp hη hη₁ hb hd ha
        (by linarith only [mass]) hy hx hReserve covered
      exact swap_first.mp (swap_last.mp h)
    · exact swap_last.mp (at_max_last hp hη hη₁ ha hd hb (by linarith only [mass]) hy
        (hx.trans hy) hReserve covered)

theorem relative_gap_all_rays {p η reserve a b d x y z : ℝ}
    (hp : p∈Icc (27/10:ℝ) (11/4)) (hη : 0<η) (hη₁ : η<1/3)
    (ha : η≤a) (hb : η≤b) (hd : η≤d) (mass : a+b+d=1)
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : CoveredBox η reserve ![0,0,-1,0] ![1,1,1/2,1]) :
    meanPower p a b d x y z≤rows p a b d x y z ∧ RelativeBound p reserve a b d x y z :=
  relative_gap_all_rays_at (by linarith only [hp.1]) hη hη₁ ha hb hd mass hReserve (covered p hp)


theorem reserve_le_near_equal {p η reserve : ℝ} (hp : p≤3) (hη : 0<η) (hη₁ : η<1)
    (h : reserve≤(η/(1-η))/2) : reserve≤η/(1-η)*(1/2:ℝ)^(p-2) := by
  have hPower : (1/2:ℝ)≤(1/2:ℝ)^(p-2) :=
    Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by linarith only [hp])
  have hScale := mul_le_mul_of_nonneg_left hPower (div_nonneg hη.le (sub_pos.mpr hη₁).le)
  nlinarith only [h,hScale]

private theorem perspective_value (p m f : ℝ) (hm : 0<m) :
    perspective p m f=m^(1-p)*|f|^p := by
  unfold perspective
  rw [abs_div,abs_of_pos hm,Real.div_rpow (abs_nonneg _) hm.le,Real.rpow_sub hm,Real.rpow_one]
  ring

private theorem perspective_mass_scale (p m f u : ℝ) (hu : 0<u) (hm : 0<m) :
    perspective p (u*m) (u*f)=u*perspective p m f := by
  unfold perspective
  rw [show (u*f)/(u*m)=f/m by field_simp [hu.ne',hm.ne'] ]
  ring

theorem relative_gap_raw_at {p η reserve w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ}
    (hp : 2≤p) (hη : 0<η) (hη₁ : η<1/3)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hSum : f₀+f₁+f₂+f₃=0)
    (ha₁ : η≤w₁/(w₁+w₂+w₃)) (ha₂ : η≤w₂/(w₁+w₂+w₃)) (ha₃ : η≤w₃/(w₁+w₂+w₃))
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : FarAt p η reserve) :
    let U := w₁+w₂+w₃
    let A := w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p
    let B := U^(1-p)*|f₀|^p
    B≤A ∧
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
        (1-reserve)*A+(1+reserve)*B := by
  intro U A B
  let a := w₁/U
  let b := w₂/U
  let d := w₃/U
  let x := f₁/w₁
  let y := f₂/w₂
  let z := f₃/w₃
  have hU : 0<U := by dsimp only [U]; positivity
  have hMass : a+b+d=1 := by
    dsimp only [a,b,d]
    rw [← add_div,← add_div,show w₁+w₂+w₃=U from rfl,div_self hU.ne']
  obtain ⟨hJ,hP⟩ := relative_gap_all_rays_at
    (a:=a) (b:=b) (d:=d) (x:=x) (y:=y) (z:=z) hp hη hη₁ ha₁ ha₂ ha₃ hMass hReserve covered
  have wa : U*a=w₁ := by dsimp only [a]; field_simp [hU.ne']
  have wb : U*b=w₂ := by dsimp only [b]; field_simp [hU.ne']
  have wd : U*d=w₃ := by dsimp only [d]; field_simp [hU.ne']
  have fx : U*(a*x)=f₁ := by rw [← mul_assoc,wa]; dsimp only [x]; field_simp [hw₁.ne']
  have fy : U*(b*y)=f₂ := by rw [← mul_assoc,wb]; dsimp only [y]; field_simp [hw₂.ne']
  have fz : U*(d*z)=f₃ := by rw [← mul_assoc,wd]; dsimp only [z]; field_simp [hw₃.ne']
  have rowEq : U*rows p a b d x y z=A := by
    have s₁ : U*(a*|x|^p)=w₁^(1-p)*|f₁|^p := by
      rw [← mul_assoc,wa]; exact perspective_value p w₁ f₁ hw₁
    have s₂ : U*(b*|y|^p)=w₂^(1-p)*|f₂|^p := by
      rw [← mul_assoc,wb]; exact perspective_value p w₂ f₂ hw₂
    have s₃ : U*(d*|z|^p)=w₃^(1-p)*|f₃|^p := by
      rw [← mul_assoc,wd]; exact perspective_value p w₃ f₃ hw₃
    unfold rows
    rw [mul_add,mul_add,s₁,s₂,s₃]
  have meanEq : U*meanPower p a b d x y z=B := by
    have equal : U*(a*x+b*y+d*z)=-f₀ := by rw [mul_add,mul_add,fx,fy,fz]; linarith only [hSum]
    have eq : a*x+b*y+d*z=(-f₀)/U := (eq_div_iff hU.ne').2 (by nlinarith only [equal])
    unfold meanPower
    rw [eq,abs_div,abs_neg,← abs_div]
    exact perspective_value p U f₀ hU
  have pairEq : U*pairs p a b d x y z=
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p := by
    have ab : 0<a+b := add_pos (hη.trans_le ha₁) (hη.trans_le ha₂)
    have ad : 0<a+d := add_pos (hη.trans_le ha₁) (hη.trans_le ha₃)
    have bd : 0<b+d := add_pos (hη.trans_le ha₂) (hη.trans_le ha₃)
    unfold pairs
    rw [mul_add,mul_add,← perspective_mass_scale _ _ _ _ hU ab,← perspective_mass_scale _ _ _ _ hU ad,
      ← perspective_mass_scale _ _ _ _ hU bd]
    simp only [mul_add,wa,wb,wd,fx,fy,fz]
    rw [perspective_value p (w₁+w₂) (f₁+f₂) (add_pos hw₁ hw₂),
      perspective_value p (w₁+w₃) (f₁+f₃) (add_pos hw₁ hw₃),
      perspective_value p (w₂+w₃) (f₂+f₃) (add_pos hw₂ hw₃),
      show f₁+f₂=-(f₀+f₃) by linarith only [hSum],
      show f₁+f₃=-(f₀+f₂) by linarith only [hSum],
      show f₂+f₃=-(f₀+f₁) by linarith only [hSum] ]
    simp only [abs_neg]
    ring
  have jensen := mul_le_mul_of_nonneg_left hJ hU.le
  rw [meanEq,rowEq] at jensen
  refine ⟨jensen,?_⟩
  unfold RelativeBound at hP
  have shift := mul_le_mul_of_nonneg_left hP hU.le
  rw [pairEq,mul_add,show U*((1-reserve)*rows p a b d x y z)=(1-reserve)*(U*rows p a b d x y z) by ring,
    show U*((1+reserve)*meanPower p a b d x y z)=(1+reserve)*(U*meanPower p a b d x y z) by ring,
    rowEq,meanEq] at shift
  exact shift

theorem relative_gap_raw {p η reserve w₁ w₂ w₃ f₀ f₁ f₂ f₃ : ℝ}
    (hp : p∈Icc (27/10:ℝ) (11/4)) (hη : 0<η) (hη₁ : η<1/3)
    (hw₁ : 0<w₁) (hw₂ : 0<w₂) (hw₃ : 0<w₃) (hSum : f₀+f₁+f₂+f₃=0)
    (ha₁ : η≤w₁/(w₁+w₂+w₃)) (ha₂ : η≤w₂/(w₁+w₂+w₃)) (ha₃ : η≤w₃/(w₁+w₂+w₃))
    (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (covered : CoveredBox η reserve ![0,0,-1,0] ![1,1,1/2,1]) :
    let U := w₁+w₂+w₃
    let A := w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p
    let B := U^(1-p)*|f₀|^p
    B≤A ∧
      (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
        (1-reserve)*A+(1+reserve)*B :=
  relative_gap_raw_at (by linarith only [hp.1]) hη hη₁ hw₁ hw₂ hw₃ hSum ha₁ ha₂ ha₃ hReserve (covered p hp)


end HlawkaDualHalfAllRays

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

namespace HlawkaDualHalfContinuation

open HlawkaDualHalfHinge HlawkaDualInterpolation

theorem relative_gap_continuation {A B P L M c : ℝ} (hA : B≤A) (hB : 0≤B) (hL : 0≤L)
    (gap : P≤(1-c)*A+(1+c)*B) (scale : (1-c)*L≤1) (sym : 2*L≤1+M) :
    L*P≤A+M*B := by
  have first := mul_le_mul_of_nonneg_left gap hL
  have second := mul_le_mul_of_nonneg_right scale (sub_nonneg.mpr hA)
  have third := mul_le_mul_of_nonneg_right sym hB
  nlinarith only [first,second,third]

theorem relative_gap_center {p U w : ℝ} (hp : 1≤p) (hU : 0<U) (hw : 0<w) (hSum : U+w=1) :
    2*(2*U)^(p-1)≤1+(U/w)^(p-1) := by
  have hU₂ : 0<2*U := by positivity
  have hw₂ : 0<2*w := by positivity
  have u := negative_power_tangent (r := 1-p) (by linarith) hU₂ (zero_lt_one : (0:ℝ)<1)
  have v := negative_power_tangent (r := 1-p) (by linarith) hw₂ (zero_lt_one : (0:ℝ)<1)
  simp only [Real.one_rpow,mul_one] at u v
  have total : 2≤(2*U)^(1-p)+(2*w)^(1-p) := by
    nlinarith only [u,v,congrArg (fun a : ℝ ↦ (1-p)*a) hSum]
  have combined := mul_le_mul_of_nonneg_left total (Real.rpow_nonneg hU₂.le (p-1))
  rw [mul_add,← Real.rpow_add hU₂,show p-1+(1-p)=0 by ring,Real.rpow_zero] at combined
  have ratio : (2*U)^(p-1)*(2*w)^(1-p)=(U/w)^(p-1) := by
    rw [show 1-p=-(p-1) by ring,Real.rpow_neg hw₂.le,← div_eq_mul_inv,← Real.div_rpow hU₂.le hw₂.le]
    congr 1
    field_simp [hw.ne']
  rw [ratio] at combined
  linarith only [combined]


theorem relative_gap_unit_pair_moment {p w₀ w₁ w₂ w₃ f₀ f₁ f₂ f₃ c : ℝ} (hp : 1≤p)
    (h₀ : 0<w₀) (h₁ : 0<w₁) (h₂ : 0<w₂) (h₃ : 0<w₃)
    (hMass : w₀+w₁+w₂+w₃=1) :
    let U := w₁+w₂+w₃
    let A := w₁^(1-p)*|f₁|^p+w₂^(1-p)*|f₂|^p+w₃^(1-p)*|f₃|^p
    let B := U^(1-p)*|f₀|^p
    B≤A →
    (w₂+w₃)^(1-p)*|f₀+f₁|^p+(w₁+w₃)^(1-p)*|f₀+f₂|^p+(w₁+w₂)^(1-p)*|f₀+f₃|^p≤
      (1-c)*A+(1+c)*B →
    (1-c)*(2*U)^(p-1)≤1 →
    ((w₂+w₃)/(2*U))^(1-p)*|f₀+f₁|^p+((w₁+w₃)/(2*U))^(1-p)*|f₀+f₂|^p
      +((w₁+w₂)/(2*U))^(1-p)*|f₀+f₃|^p≤w₀^(1-p)*|f₀|^p+A := by
  intro U A B hAverage hRelative hScale
  have hU : 0<U := by dsimp only [U]; positivity
  have hU₂ : 0<2*U := by positivity
  have hU₀ : U+w₀=1 := by dsimp only [U]; linarith only [hMass]
  have hB : 0≤B := by dsimp only [B]; positivity
  have hSym := relative_gap_center hp hU h₀ hU₀
  have inequality := relative_gap_continuation hAverage hB (Real.rpow_nonneg hU₂.le (p-1))
    hRelative hScale hSym
  have denominator {a : ℝ} (ha : 0≤a) :
      (a/(2*U))^(1-p)=(2*U)^(p-1)*a^(1-p) := by
    rw [Real.div_rpow ha hU₂.le,show 1-p=-(p-1) by ring,Real.rpow_neg hU₂.le,div_inv_eq_mul,mul_comm]
  rw [denominator (by positivity : 0≤w₂+w₃),denominator (by positivity : 0≤w₁+w₃),
    denominator (by positivity : 0≤w₁+w₂)]
  have middle : (U/w₀)^(p-1)*B=w₀^(1-p)*|f₀|^p := by
    dsimp only [B]
    rw [← mul_assoc,Real.div_rpow hU.le h₀.le]
    rw [show U^(p-1)/w₀^(p-1)*U^(1-p)=U^(p-1)*U^(1-p)/w₀^(p-1) by ring]
    rw [← Real.rpow_add hU,show p-1+(1-p)=0 by ring, Real.rpow_zero,
      show 1-p=-(p-1) by ring,Real.rpow_neg h₀.le,one_div]
  rw [middle] at inequality
  nlinarith only [inequality]


end HlawkaDualHalfContinuation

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
namespace HlawkaDualTwoLightActivationScalar
theorem activation_lower : (27/10:ℝ)≤Real.log 3/Real.log (3/2) := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<3/2))).2
  have h := Real.log_lt_log (show 0<(3/2:ℝ)^27 by positivity)
    (show (3/2:ℝ)^27<(3:ℝ)^10 by norm_num)
  rw [Real.log_pow,Real.log_pow] at h
  linarith only [h]

end HlawkaDualTwoLightActivationScalar

end

section

open Set HlawkaDualHalfFar HlawkaDualHalfAllRays HlawkaDualHalfContinuation
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualHalfActivationBalancedScalar

set_option autoImplicit false

private theorem cap_ge_one {p : ℝ} (hp : 1<p) {w : ℝ} (hw₀ : 0≤w) (hw₁ : w≤1/2) :
    (1:ℝ)≤w*(1/cyclicConstant p)^(p/(p-1))+(1-w)*(2-1/cyclicConstant p)^(p/(p-1)) := by
  have hq : 1≤p/(p-1) := (le_div_iff₀ (by linarith only [hp])).2 (by ring_nf; linarith only)
  have hK := one_le_cyclicConstant hp
  have hinv : 1/cyclicConstant p≤1 :=
    (div_le_iff₀ (zero_lt_one.trans_le hK)).2 (by simpa only [one_mul] using hK)
  have pos := mul_nonneg (zero_le_one.trans hq)
    (mul_nonneg (show 0≤1-2*w by linarith only [hw₁]) (sub_nonneg.mpr hinv))
  exact (by linarith only [pos] : (1:ℝ)≤1+p/(p-1)*((1-2*w)*(1-1/cyclicConstant p))).trans
    (HlawkaDualInterpolation.light_cap_lower hq hK hw₀ hw₁)

theorem near_half_budget_at {p η reserve : ℝ}
    (hp₂ : 2≤p)
    (hη : 0<η) (hη₁ : η<1/3) (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (w : Fin 4→ℝ) (hw : ∀ i,0≤w i) (mass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → η≤w i/(1-w 0))
    (hCap : ∀ i, w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))<1+2*w i)
    (hScale : (1-reserve)*(2*(1-w 0))^(p-1)≤1)
    (covered : FarAt p η reserve) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  let U := w 1+w 2+w 3
  let α : Fin 3→ℝ := ![(w 2+w 3)/(2*U),(w 1+w 3)/(2*U),(w 1+w 2)/(2*U)]
  have hp : 1<p := by linarith only [hp₂]
  have hMass : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using mass
  have uEq : U=1-w 0 := by dsimp only [U]; linarith only [hMass]
  have hU : 0<U := by rw [uEq]; linarith only [hHalf]
  have hUnit := cap_ge_one hp (hw 0) hHalf
  have hwP (i : Fin 4) : 0<w i := by linarith only [hUnit,hCap i]
  have den : 0<2*U := mul_pos (by norm_num) hU
  have hα (j : Fin 3) : 0<α j := by
    fin_cases j
    · exact div_pos (add_pos (hwP 2) (hwP 3)) den
    · exact div_pos (add_pos (hwP 1) (hwP 3)) den
    · exact div_pos (add_pos (hwP 1) (hwP 2)) den
  have alpha_sum : ∑ j,α j=1 := by
    rw [Fin.sum_univ_three]
    change (w 2+w 3)/(2*U)+(w 1+w 3)/(2*U)+(w 1+w 2)/(2*U)=1
    field_simp [hU.ne']
    dsimp only [U]
    ring
  have hpq : p.HolderConjugate (p/(p-1)) := (Real.holderConjugate_iff_eq_conjExponent hp).2 rfl
  refine scalar_budget_of_primal_moment hpq w α hwP hα (alpha_sum.le.trans hUnit) ?_
  intro f hSum
  have light (i : Fin 4) (hi : i≠0) : η≤w i/U := by rw [uEq]; exact hLight i hi
  have raw := relative_gap_raw_at hp₂ hη hη₁ (hwP 1) (hwP 2) (hwP 3) hSum
    (light 1 (by decide)) (light 2 (by decide)) (light 3 (by decide)) hReserve covered
  rw [← uEq] at hScale
  have h := relative_gap_unit_pair_moment hp.le (hwP 0) (hwP 1) (hwP 2) (hwP 3) hMass
    raw.1 raw.2 hScale
  simpa only [Fin.sum_univ_three,Fin.sum_univ_four,α,U,moment,add_assoc,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons] using h

theorem near_half_activation_of_scale {p η reserve : ℝ}
    (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (hη : 0<η) (hη₁ : η<1/3) (hReserve : reserve≤η/(1-η)*(1/2:ℝ)^(p-2))
    (w : Fin 4→ℝ) (hw : ∀ i,0≤w i) (mass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → η≤w i/(1-w 0))
    (hCap : ∀ i, w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))<1+2*w i)
    (hScale : (1-reserve)*(2*(1-w 0))^(p-1)≤1)
    (covered : CoveredBox η reserve ![0,0,-1,0] ![1,1,1/2,1]) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hpL := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp₀
  exact near_half_budget_at (by linarith only [hpL]) hη hη₁ hReserve w hw mass hHalf hLight hCap hScale
    (covered p ⟨hpL,hp₁⟩)

private theorem unit_scale {p U : ℝ} (hp₀ : 1≤p) (hp₁ : p≤11/4) (hU : 0<U) (hu : U≤261/500) :
    (1-(37/500:ℝ))*(2*U)^(p-1)≤1 := by
  have power : (261/250:ℝ)^(7/4:ℝ)≤500/463 := by
    apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg (by norm_num) _) (by norm_num) (by norm_num : (0:ℝ)<4)).1
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤261/250),show (7/4:ℝ)*4=(7:ℝ) by norm_num]
    norm_num only [show (7:ℝ)=(7:ℕ) by norm_num,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
  have base := Real.rpow_le_rpow (by positivity : (0:ℝ)≤2*U)
    (show 2*U≤(261/250:ℝ) by linarith only [hu]) (sub_nonneg.mpr hp₀)
  have exponent := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤261/250)
    (show p-1≤(7/4:ℝ) by linarith only [hp₁])
  have h := mul_le_mul_of_nonneg_left (base.trans (exponent.trans power)) (by norm_num : (0:ℝ)≤1-37/500)
  norm_num at h ⊢
  linarith only [h]

theorem near_half_activation_balanced_budget {p : ℝ} (hp₀ : Real.log 3/Real.log (3/2)≤p) (hp₁ : p≤11/4)
    (w : Fin 4→ℝ) (hw : ∀ i,0≤w i) (mass : ∑ i,w i=1) (hLow : (239/500:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → (19/100:ℝ)≤w i/(1-w 0))
    (hCap : ∀ i, w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))<1+2*w i)
    (covered : CoveredBox (19/100) (37/500) ![0,0,-1,0] ![1,1,1/2,1]) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hpL := HlawkaDualTwoLightActivationScalar.activation_lower.trans hp₀
  have hη : 0<(19/100:ℝ) := by norm_num
  have hη₁ : (19/100:ℝ)<1/3 := by norm_num
  have reserve : (37/500:ℝ)≤((19/100)/(1-19/100))*(1/2:ℝ)^(p-2) :=
    reserve_le_near_equal (by linarith only [hp₁] : p≤3) hη (by norm_num) (by norm_num)
  have scale : (1-(37/500:ℝ))*(2*(1-w 0))^(p-1)≤1 :=
    unit_scale (by linarith only [hpL]) hp₁ (by linarith only [hHalf]) (by linarith only [hLow])
  exact near_half_activation_of_scale hp₀ hp₁ hη hη₁ reserve w hw mass hHalf hLight hCap scale covered


end HlawkaDualHalfActivationBalancedScalar

end

section

open HlawkaDualHalfAllRays HlawkaDualHalfActivationBalancedScalar
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold
open scoped BigOperators

namespace HlawkaDualHalfHigherBudget

private theorem rpow_le_of_pow {a b : ℝ} {n d : ℕ} (ha : 0≤a) (hb : 0≤b) (hd : 0<d)
    (checked : a^n≤b^d) : a^((n:ℝ)/d)≤b := by
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg ha _) hb hd').1
  rw [← Real.rpow_mul ha,div_mul_cancel₀ _ hd'.ne',Real.rpow_natCast,Real.rpow_natCast]
  exact checked

private theorem half_power_lower {p : ℝ} (hp : p≤16/5) : (2/5:ℝ)≤(1/2:ℝ)^(p-2) := by
  have step : (2/5:ℝ)≤(1/2:ℝ)^(6/5:ℝ) := by
    apply (Real.rpow_le_rpow_iff (by norm_num : 0≤(2/5:ℝ)) (Real.rpow_nonneg (by norm_num) _) (by norm_num : 0<(5:ℝ))).1
    rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤1/2),show (6/5:ℝ)*5=6 by norm_num]
    norm_num only [show (5:ℝ)=(5:ℕ) by norm_num,show (6:ℝ)=(6:ℕ) by norm_num,Real.rpow_natCast]
  exact step.trans (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith only [hp]))

theorem near_half_budget_from_endpoint {p endpoint η reserve base : ℝ}
    (hp : 2≤p) (hp₁ : p≤endpoint) (hp₂ : p≤16/5) (hη : 0<η) (hη₁ : η<1/3)
    (hNear : reserve≤η/(1-η)*(2/5)) (hReserve : reserve<1) (hBase : 1≤base)
    (power : base^(endpoint-1)≤1/(1-reserve))
    (w : Fin 4→ℝ) (hw : ∀ i,0≤w i) (mass : ∑ i,w i=1) (hHalf : w 0≤1/2)
    (hMax : 2*(1-w 0)≤base) (hLight : ∀ i,i≠0 → η≤w i/(1-w 0))
    (hCap : ∀ i, w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))<1+2*w i)
    (covered : FarAt p η reserve) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have hDen : 0<1-η := by linarith only [hη₁]
  have factor : 0≤η/(1-η) := div_nonneg hη.le hDen.le
  have near := hNear.trans (mul_le_mul_of_nonneg_left (half_power_lower hp₂) factor)
  have positive : 0≤2*(1-w 0) := by linarith only [hHalf]
  have comparison := (Real.rpow_le_rpow positive hMax (by linarith only [hp] : 0≤p-1)).trans
    ((Real.rpow_le_rpow_of_exponent_le hBase (sub_le_sub_right hp₁ 1)).trans power)
  have reserve_pos := sub_pos.mpr hReserve
  have scale : (1-reserve)*(2*(1-w 0))^(p-1)≤1 := by
    simpa only [mul_one_div,div_self reserve_pos.ne'] using mul_le_mul_of_nonneg_left comparison reserve_pos.le
  exact near_half_budget_at hp hη hη₁ near w hw mass hHalf hLight hCap scale covered

theorem near_half_budget_eta30_through_320 {p : ℝ} (hp₀ : (11/4:ℝ)≤p) (hp₁ : p≤16/5)
    (w : Fin 4→ℝ) (hw : ∀ i,0≤w i) (mass : ∑ i,w i=1) (hLow : (467/1000:ℝ)≤w 0) (hHalf : w 0≤1/2)
    (hLight : ∀ i,i≠0 → (3/10:ℝ)≤w i/(1-w 0))
    (hCap : ∀ i, w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))<1+2*w i)
    (covered : FarAt p (3/10) (27/200)) :
    ScalarBudget (p/(p-1)) w
      (w 0*(1/cyclicConstant p)^(p/(p-1))+(1-w 0)*(2-1/cyclicConstant p)^(p/(p-1))) := by
  have power : (533/500:ℝ)^((16/5:ℝ)-1)≤1/(1-(27/200:ℝ)) := by
    have bound := rpow_le_of_pow (a := (533/500:ℝ)) (b := 1/(1-(27/200:ℝ)))
      (n := 11) (d := 5) (by norm_num) (by norm_num) (by decide) (by norm_num)
    norm_num at bound ⊢
    exact bound
  exact near_half_budget_from_endpoint (by linarith only [hp₀]) hp₁ hp₁ (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) power w hw mass hHalf
    (by linarith only [hLow]) hLight hCap covered


end HlawkaDualHalfHigherBudget

end

section
open Set HlawkaDualHalfFar
namespace HlawkaDualHalfClosedTree
def CoveredRange (p₀ p₁ e c : ℝ) (lo hi : Fin 4 → ℝ) : Prop :=
  ∀ p ∈ Icc p₀ p₁, ∀ u : Fin 4 → ℝ, (∀ i, u i ∈ Icc (lo i) (hi i)) → 0≤cubeGap p e c u

end HlawkaDualHalfClosedTree

end

section


open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

theorem Hlawka320ScalarBalancedHalf055.conditional
    (activation : HlawkaDualHalfFar.CoveredBox (19/100) (37/500) ![0,0,-1,0] ![1,1,1/2,1])
    (higher : HlawkaDualHalfClosedTree.CoveredRange (11/4) (16/5) (3/10) (27/200) ![0,0,-1,0] ![1,1,1/2,1]) :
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
        ((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hpU w hw hsum hhalf _ _ q K cap _ hcapw _ _ _ cut
  change HlawkaSchatten.Threshold.ScalarBudget (p/(p-1)) w cap
  rcases cut with ⟨hpL,low,lights⟩ | ⟨hpL,low,lights⟩
  · exact HlawkaDualHalfActivationBalancedScalar.near_half_activation_balanced_budget hp hpL w hw hsum low
      hhalf.le lights hcapw activation
  · exact HlawkaDualHalfHigherBudget.near_half_budget_eta30_through_320 hpL hpU w hw hsum low
      hhalf.le lights hcapw (higher p ⟨hpL,hpU⟩)


end


open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

open HlawkaDualHalfFar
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
        ((p≤(11/4:ℝ) ∧ (239/500:ℝ)≤w 0 ∧
          (∀ i : Fin 4, i≠0 → (19/100:ℝ)≤w i/(1-w 0))) ∨
        ((11/4:ℝ)≤p ∧ (467/1000:ℝ)≤w 0 ∧
          ∀ i : Fin 4, i≠0 → (3/10:ℝ)≤w i/(1-w 0))) →
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  have low : HlawkaDualHalfFar.CoveredBox (19/100) (37/500) ![0,0,-1,0] ![1,1,1/2,1] := by
    simpa only [HlawkaDualHalfFar.CoveredBox,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates.1
  have high : HlawkaDualHalfClosedTree.CoveredRange (11/4) (16/5) (3/10) (27/200) ![0,0,-1,0] ![1,1,1/2,1] := by
    simpa only [HlawkaDualHalfClosedTree.CoveredRange,cubeGap,lightMass,ray,lightValue,cubePositiveMass,cubePositiveValue,cubePairMass,cubePairValue,positiveProfile,pairedProfile,relativeCoeff,perspective] using HlawkaSchatten.DiagonalCutoff4.balanced_half_relative_estimates.2
  exact Hlawka320ScalarBalancedHalf055.conditional low high

#print axioms solution
