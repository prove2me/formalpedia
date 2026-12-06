-- Prove2me | solution 1 for Hlawka290.stationary_planar_determinant_margin
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T18:29:40.007915+00:00
-- url     : https://prove2.me/submissions/72f766fb-07ac-4700-8dde-33549b94d5c6

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MiddlePrimal
open HlawkaSchatten


section
open Set MeasureTheory

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem localReplay2_positive_part_hlawka (x y z : ℝ) :
    max 0 (x+y)+max 0 (x+z)+max 0 (y+z) ≤ max 0 x+max 0 y+max 0 z+max 0 (x+y+z) := by
  simp only [max_def]
  split_ifs <;> linarith

theorem taylor_positive_part (f g h : ℝ→ℝ)
    (first : ∀ t, HasDerivAt f (g t) t) (second : ∀ t, HasDerivAt g (h t) t)
    (continuous : Continuous h) {l r x : ℝ} (lo : l≤x) (hi : x≤r) :
    f x=f l+(x-l)*g l+(∫ t in l..r, h t*max 0 (x-t)) := by
  let kernel (t : ℝ) := h t*max 0 (x-t)
  have cont : Continuous kernel := continuous.mul (continuous_const.max (continuous_const.sub continuous_id))
  have split := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (cont.intervalIntegrable l x) (cont.intervalIntegrable x r)
  have none : (∫ t in x..r, kernel t)=0 := by
    calc
      _ = ∫ t in x..r, (0:ℝ) := intervalIntegral.integral_congr (fun t ht => by
        rw [uIcc_of_le hi] at ht
        dsimp [kernel]
        rw [max_eq_left (sub_nonpos.mpr ht.1),mul_zero])
      _ = _ := by simp
  have left : (∫ t in l..x, kernel t)=∫ t in l..x, (x-t)*h t :=
    intervalIntegral.integral_congr (fun t ht => by
      rw [uIcc_of_le lo] at ht
      dsimp [kernel]
      rw [max_eq_right (sub_nonneg.mpr ht.2),mul_comm])
  have derivative (t : ℝ) : HasDerivAt (fun s => (x-s)*g s+f s) ((x-t)*h t) t := by
    have rate := (((hasDerivAt_id t).const_sub x).mul (second t)).add (first t)
    exact rate.congr_deriv (by simp only [id_eq]; ring)
  have inc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => derivative t)
    (((continuous_const.sub continuous_id).mul continuous).intervalIntegrable l x)
  rw [left,none,add_zero] at split
  change f x=f l+(x-l)*g l+(∫ t in l..r, kernel t)
  rw [← split,inc]
  ring

/-- Hlawka's inequality for the absolute value of a real scalar. -/
theorem absolute_hlawka_real (x y z : ℝ) :
    |x+y|+|x+z|+|y+z|≤|x|+|y|+|z|+|x+y+z| := by
  have absolute (v : ℝ) : max 0 v+max 0 (-v)=|v| := by
    rcases le_total 0 v with h | h
    · simp [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h]
    · simp [max_eq_left h,max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h]
  have forward := localReplay2_positive_part_hlawka x y z
  have backward := localReplay2_positive_part_hlawka (-x) (-y) (-z)
  simp only [← neg_add] at backward
  linarith only [forward,backward,absolute x,absolute y,absolute z,absolute (x+y+z),
    absolute (x+y),absolute (x+z),absolute (y+z)]

end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

theorem scalar_profile_truncated_absolute (f g h : ℝ→ℝ)
    (first : ∀ t, HasDerivAt f (g t) t) (second : ∀ t, HasDerivAt g (h t) t)
    (continuous : Continuous h) {r x : ℝ} (domain : x∈Icc (-r) r) :
    f x=(f (-r)+(x+r)*g (-r)+f r+(x-r)*g r)/2+
      (1/2)*(∫ t in -r..r, h t*|x-t|) := by
  let positive (t : ℝ) := h t*max 0 (x-t)
  let negative (t : ℝ) := h t*max 0 (t-x)
  let reflected (t : ℝ) := h (-t)*max 0 (-x-t)
  have pcont : Continuous positive := continuous.mul (continuous_const.max (continuous_const.sub continuous_id))
  have ncont : Continuous negative := continuous.mul (continuous_const.max (continuous_id.sub continuous_const))
  have reflected_formula : (fun t => reflected (-t))=negative := by
    funext t
    dsimp only [reflected,negative]
    rw [neg_neg,show -x-(-t)=t-x by ring]
  have reflect_int := intervalIntegral.integral_comp_neg (f:=reflected) (a:= -r) (b:=r)
  rw [reflected_formula,neg_neg] at reflect_int
  have formula₁ := taylor_positive_part f g h first second continuous domain.1 domain.2
  have first' (t : ℝ) : HasDerivAt (fun t => f (-t)) (-g (-t)) t := by
    simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using (first (-t)).comp t (hasDerivAt_id t).neg
  have second' (t : ℝ) : HasDerivAt (fun t => -g (-t)) (h (-t)) t := by
    have H : HasDerivAt (fun t => g (-t)) (-h (-t)) t := by
      simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using (second (-t)).comp t (hasDerivAt_id t).neg
    change HasDerivAt (-(fun t => g (-t))) (h (-t)) t
    simpa only [neg_neg] using H.neg
  have formula₂ := taylor_positive_part _ _ _ first' second' (continuous.comp continuous_neg)
    (neg_le_neg domain.2) (neg_le.mp domain.1)
  change f x=f (-r)+(x-(-r))*g (-r)+(∫ t in -r..r,positive t) at formula₁
  change f (-(-x))=f (-(-r))+(-x-(-r))*(-g (-(-r)))+(∫ t in -r..r,reflected t) at formula₂
  rw [neg_neg,neg_neg,←reflect_int] at formula₂
  have kernels : (fun t => h t*|x-t|)=(fun t => positive t+negative t) := by
    funext t
    dsimp only [positive,negative]
    rw [←mul_add]
    rcases le_total t x with ht | ht
    · rw [abs_of_nonneg (sub_nonneg.mpr ht),max_eq_right (sub_nonneg.mpr ht),
        max_eq_left (sub_nonpos.mpr ht),add_zero]
    · rw [abs_of_nonpos (sub_nonpos.mpr ht),max_eq_left (sub_nonpos.mpr ht),
        max_eq_right (sub_nonneg.mpr ht),zero_add,neg_sub]
  rw [kernels,intervalIntegral.integral_add (pcont.intervalIntegrable _ _) (ncont.intervalIntegrable _ _)]
  linarith only [formula₁,formula₂]

private theorem localReplay4_normLine_lipschitz {p : ℝ} (hp : 1≤p) (u v : Fin 3→ℝ) :
    LipschitzWith ⟨lpNorm p v,lpNorm_nonneg p v⟩ (fun t : ℝ => lpNorm p (u+t•v)) := by
  have hp₀ := zero_lt_one.trans_le hp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  change |lpNorm p (u+x•v)-lpNorm p (u+y•v)|≤lpNorm p v*|x-y|
  have bound (a b : ℝ) : lpNorm p (u+a•v)≤lpNorm p (u+b•v)+|a-b| * lpNorm p v := by
    have eq : u+a•v=(u+b•v)+(a-b)•v := by
      rw [sub_smul]
      abel
    rw [eq]
    exact (lpNorm_add hp _ _).trans_eq (by rw [lpNorm_smul hp₀])
  refine abs_le.mpr ⟨?_,?_⟩
  · have h := bound y x
    rw [abs_sub_comm y x] at h
    linarith only [h]
  · linarith only [bound x y]

theorem planarHessian_continuous {p : ℝ} (hp : 2<p) (u v : Fin 3→ℝ)
    (nonzero : ∀ t : ℝ, u+t•v≠0) :
    Continuous (fun t : ℝ => normHessian p (u+t•v) v) := by
  have hp₀ : 0<p := by linarith only [hp]
  have coordinate (i : Fin 3) : Continuous (fun t : ℝ => (u+t•v) i) := by
    change Continuous (fun t : ℝ => u i+t*v i)
    fun_prop
  have weights (i : Fin 3) : Continuous (fun t : ℝ => |(u+t•v) i|^(p-2)) :=
    (coordinate i).abs.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))
  have term (i j : Fin 3) : Continuous (fun t : ℝ => crossSquare p (u+t•v) v i j) := by
    unfold crossSquare
    exact ((weights i).mul (weights j)).mul
      ((((coordinate i).mul continuous_const).sub ((coordinate j).mul continuous_const)).pow 2)
  have numerator : Continuous (fun t : ℝ => crossSum p (u+t•v) v) :=
    ((term 0 1).add (term 0 2)).add (term 1 2)
  have powerSumC : Continuous (fun t : ℝ => powerSum p (u+t•v)) := by
    unfold powerSum
    exact continuous_finsetSum _ (fun i _ => (coordinate i).abs.rpow_const (fun _ => Or.inr hp₀.le))
  have powerPos (t : ℝ) : 0<powerSum p (u+t•v) := powerSum_pos hp₀ (nonzero t)
  have denominator : Continuous (fun t : ℝ => (powerSum p (u+t•v))^(2-1/p)) :=
    powerSumC.rpow_const (fun t => Or.inl (powerPos t).ne')
  simp_rw [normHessian_cross hp _ _ (nonzero _)]
  exact continuous_const.mul (numerator.div denominator (fun t => (Real.rpow_pos_of_pos (powerPos t) _).ne'))

/-- The norm in any two-dimensional slice is a sum of two nonnegative
absolute endpoint forms and a nonnegative integral of absolute forms. -/
theorem lpNorm_planar_absolute_kernel {p r a b : ℝ} (hp : 2<p) (hr : 0<r)
    (u v : Fin 3→ℝ) (nonzero : ∀ t : ℝ, u+t•v≠0)
    (ha : a≠0) (domain : b/a∈Icc (-r) r) :
    let cL := (lpNorm p (u+(-r)•v)+lpNorm p (u+r•v)-2*r*normSlope p (u+r•v) v)/(4*r)
    let cR := (lpNorm p (u+(-r)•v)+lpNorm p (u+r•v)+2*r*normSlope p (u+(-r)•v) v)/(4*r)
    0≤cL ∧ 0≤cR ∧ lpNorm p (a•u+b•v)=
      cL*|r*a-b|+cR*|b+r*a|+
        (1/2)*(∫ t in -r..r, normHessian p (u+t•v) v*|b-t*a|) := by
  let f (t : ℝ) := lpNorm p (u+t•v)
  let g (t : ℝ) := normSlope p (u+t•v) v
  let h (t : ℝ) := normHessian p (u+t•v) v
  let cL := (f (-r)+f r-2*r*g r)/(4*r)
  let cR := (f (-r)+f r+2*r*g (-r))/(4*r)
  have hp₁ : 1<p := by linarith only [hp]
  have hp₀ := zero_lt_one.trans hp₁
  have first (t : ℝ) : HasDerivAt f (g t) t := hasDerivAt_lpNorm_line hp₁ u v t (nonzero t)
  have second (t : ℝ) : HasDerivAt g (h t) t := hasDerivAt_normSlope_line hp u v t (nonzero t)
  have hc : Continuous h := planarHessian_continuous hp u v nonzero
  have slope (t : ℝ) : |g t|≤lpNorm p v := by
    have bound := (first t).le_of_lipschitz (localReplay4_normLine_lipschitz hp₁.le u v)
    exact bound
  have diff : (u+r•v)+(-(u+(-r)•v))=(2*r)•v := by
    funext j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.neg_apply]
    ring
  have span : 2*r*lpNorm p v≤f (-r)+f r := by
    have triangle := lpNorm_add hp₁.le (u+r•v) (-(u+(-r)•v))
    rw [diff,lpNorm_smul hp₀,abs_of_pos (by positivity : 0<2*r),lpNorm_neg] at triangle
    linarith only [triangle]
  have hl : 0≤cL := by
    dsimp only [cL]
    have upper := mul_le_mul_of_nonneg_left (abs_le.mp (slope r)).2 (show 0≤2*r by positivity)
    exact div_nonneg (by linarith only [span,upper]) (by positivity)
  have hx : 0≤cR := by
    dsimp only [cR]
    have lower := mul_le_mul_of_nonneg_left (abs_le.mp (slope (-r))).1 (show 0≤2*r by positivity)
    exact div_nonneg (by linarith only [span,lower]) (by positivity)
  refine ⟨hl,hx,?_⟩
  have ray : lpNorm p (a•u+b•v)=|a| * f (b/a) := by
    have eq : a•u+b•v=a•(u+(b/a)•v) := by
      rw [smul_add,smul_smul,show a*(b/a)=b by field_simp [ha]]
    rw [eq,lpNorm_smul hp₀]
  have kernel (t : ℝ) : |a| * |b/a-t|=|b-t*a| := by
    rw [←abs_mul]
    congr 1
    field_simp [ha] <;> ring
  have left : |a| * (r-b/a)=|r*a-b| := by
    rw [←abs_of_nonneg (sub_nonneg.mpr domain.2),abs_sub_comm r (b/a),kernel]
    exact abs_sub_comm _ _
  have right : |a| * (b/a+r)=|b+r*a| := by
    have pos : 0≤b/a+r := by linarith only [domain.1]
    rw [←abs_of_nonneg pos,←sub_neg_eq_add,kernel,neg_mul,sub_neg_eq_add]
  have integral : |a| * (∫ t in -r..r,h t*|b/a-t|)=∫ t in -r..r,h t*|b-t*a| := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [←kernel]
    ring
  have affine : (f (-r)+(b/a+r)*g (-r)+f r+(b/a-r)*g r)/2=cL*(r-b/a)+cR*(b/a+r) := by
    dsimp only [cL,cR]
    field_simp [hr.ne'] <;> ring
  change lpNorm p (a•u+b•v)=cL*|r*a-b|+cR*|b+r*a|+(1/2)*(∫ t in -r..r,h t*|b-t*a|)
  rw [ray,scalar_profile_truncated_absolute f g h first second hc domain,affine,←left,←right,←integral]
  ring

end HlawkaSchatten.MiddlePrimal
end

section
open Set MeasureTheory HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

def scalarAbsoluteDeficit (x y z : ℝ) : ℝ :=
  |x|+|y|+|z|+|x+y+z|-(|x+y|+|x+z|+|y+z|)

theorem scalarAbsoluteDeficit_nonnegative (x y z : ℝ) : 0≤scalarAbsoluteDeficit x y z :=
  sub_nonneg.mpr (absolute_hlawka_real x y z)

def planarRowsAndSums (x y z : ℝ×ℝ) : Fin 7→ℝ×ℝ :=
  ![x,y,z,x+y,x+z,y+z,x+y+z]

def planarCombination (u v : Fin 3→ℝ) (x : ℝ×ℝ) : Fin 3→ℝ := x.1•u+x.2•v

theorem planarCombination_add (u v : Fin 3→ℝ) (x y : ℝ×ℝ) :
    planarCombination u v (x+y)=planarCombination u v x+planarCombination u v y := by
  change (x.1+y.1)•u+(x.2+y.2)•v=(x.1•u+x.2•v)+(y.1•u+y.2•v)
  rw [add_smul,add_smul]
  abel

def planarProjection (t : ℝ) (x : ℝ×ℝ) : ℝ := x.2-t*x.1

theorem planarProjection_add (t : ℝ) (x y : ℝ×ℝ) :
    planarProjection t (x+y)=planarProjection t x+planarProjection t y := by
  change x.2+y.2-t*(x.1+y.1)=(x.2-t*x.1)+(y.2-t*y.1)
  ring

/-- A strictly positive scalar projection, in a portion of the plane with
positive norm curvature, gives a strictly positive ordinary deficit. -/
theorem ordinary_planar_deficit_pos_of_projection {p : ℝ} (hp : 2<p)
    (u v : Fin 3→ℝ) (nonzero : ∀ s : ℝ, u+s•v≠0) (x y z : ℝ×ℝ)
    (regular : ∀ j : Fin 7, (planarRowsAndSums x y z j).1≠0 ∨ planarRowsAndSums x y z j=0)
    (t : ℝ) (curvature : 0<normHessian p (u+t•v) v)
    (strict : 0<scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z)) :
    0<hlawkaDeficit p 1 (planarCombination u v x) (planarCombination u v y) (planarCombination u v z) := by
  let Q := planarRowsAndSums x y z
  let r := 1+|t|+∑ j, |(Q j).2/(Q j).1|
  have hr : 0<r := by
    have sumPos : 0≤∑ j, |(Q j).2/(Q j).1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [r]
    linarith only [sumPos,abs_nonneg t]
  have tAbs : |t|<r := by
    have sumPos : 0≤∑ j, |(Q j).2/(Q j).1| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp only [r]
    linarith only [sumPos]
  have slopeWithin (j : Fin 7) : (Q j).2/(Q j).1∈Icc (-r) r := by
    apply abs_le.mp
    have h := Finset.single_le_sum (f:=fun i : Fin 7 => |(Q i).2/(Q i).1|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    dsimp only [r]
    linarith only [h,abs_nonneg t]
  let f (s : ℝ) := lpNorm p (u+s•v)
  let g (s : ℝ) := normSlope p (u+s•v) v
  let h (s : ℝ) := normHessian p (u+s•v) v
  let cL := (f (-r)+f r-2*r*g r)/(4*r)
  let cR := (f (-r)+f r+2*r*g (-r))/(4*r)
  let kernel (d : ℝ×ℝ) (s : ℝ) := h s*|planarProjection s d|
  let J (d : ℝ×ℝ) := ∫ s in -r..r,kernel d s
  let N (d : ℝ×ℝ) := cL*|planarProjection r d|+cR*|planarProjection (-r) d|+(1/2)*J d
  have anyRegular : ∃ j, (Q j).1≠0 := by
    by_contra! zero
    have hx : x=0 := (regular 0).resolve_left (fun h => h (zero 0))
    have hy : y=0 := (regular 1).resolve_left (fun h => h (zero 1))
    have hz : z=0 := (regular 2).resolve_left (fun h => h (zero 2))
    rw [hx,hy,hz] at strict
    simp [scalarAbsoluteDeficit,planarProjection] at strict
  obtain ⟨i,hi⟩ := anyRegular
  have signs := lpNorm_planar_absolute_kernel hp hr u v nonzero hi (slopeWithin i)
  have cl : 0≤cL := signs.1
  have cr : 0≤cR := signs.2.1
  have hp₀ : 0<p := by linarith only [hp]
  have eq (i : Fin 7) : lpNorm p (planarCombination u v (Q i))=N (Q i) := by
    rcases regular i with nz | zero
    · have repr := (lpNorm_planar_absolute_kernel hp hr u v nonzero nz (slopeWithin i)).2.2
      change lpNorm p (planarCombination u v (Q i))=
        cL*|r*(Q i).1-(Q i).2|+cR*|(Q i).2+r*(Q i).1|+(1/2)*(∫ s in -r..r,kernel (Q i) s) at repr
      rw [abs_sub_comm (r*(Q i).1) (Q i).2] at repr
      simpa only [N,planarProjection,neg_mul,sub_neg_eq_add] using repr
    · change Q i=0 at zero
      rw [zero]
      simp [planarCombination,N,J,kernel,planarProjection,lpNorm_zero hp₀]
  let D (s : ℝ) := scalarAbsoluteDeficit (planarProjection s x) (planarProjection s y) (planarProjection s z)
  have hD (s : ℝ) : 0≤D s := scalarAbsoluteDeficit_nonnegative _ _ _
  have hC : Continuous h := planarHessian_continuous hp u v nonzero
  have Dcont : Continuous D := by
    unfold D scalarAbsoluteDeficit planarProjection
    fun_prop
  have hp₁ : 1≤p := by linarith only [hp]
  have density : ∀ s, 0≤h s := fun s => normHessian_nonneg hp₁ _ _
  have range : -r<r := by linarith only [hr]
  have tWithin : t∈Icc (-r) r := abs_le.mp tAbs.le
  have integralStrict : 0<∫ s in -r..r,h s*D s :=
    intervalIntegral.integral_pos range (hC.mul Dcont).continuousOn
      (fun s _ => mul_nonneg (density s) (hD s)) ⟨t,tWithin,mul_pos curvature strict⟩
  have kernelC (d : ℝ×ℝ) : Continuous (kernel d) := by
    unfold kernel planarProjection
    exact hC.mul (continuous_const.sub (continuous_id.mul continuous_const)).abs
  have integrals : ∫ s in -r..r,h s*D s=J x+J y+J z+J (x+y+z)-(J (x+y)+J (x+z)+J (y+z)) := by
    have eqFn : (fun s => h s*D s)=(fun s => kernel x s+kernel y s+kernel z s+kernel (x+y+z) s-
        (kernel (x+y) s+kernel (x+z) s+kernel (y+z) s)) := by
      funext s
      simp only [D,scalarAbsoluteDeficit,kernel,planarProjection_add]
      ring
    rw [eqFn]
    have ix := (kernelC x).intervalIntegrable (μ:=volume) (-r) r
    have iy := (kernelC y).intervalIntegrable (μ:=volume) (-r) r
    have iz := (kernelC z).intervalIntegrable (μ:=volume) (-r) r
    have it := (kernelC (x+y+z)).intervalIntegrable (μ:=volume) (-r) r
    have ixy := (kernelC (x+y)).intervalIntegrable (μ:=volume) (-r) r
    have ixz := (kernelC (x+z)).intervalIntegrable (μ:=volume) (-r) r
    have iyz := (kernelC (y+z)).intervalIntegrable (μ:=volume) (-r) r
    rw [intervalIntegral.integral_sub (((ix.add iy).add iz).add it) ((ixy.add ixz).add iyz),
      intervalIntegral.integral_add ((ix.add iy).add iz) it,intervalIntegral.integral_add (ix.add iy) iz,
      intervalIntegral.integral_add ix iy,intervalIntegral.integral_add (ixy.add ixz) iyz,
      intervalIntegral.integral_add ixy ixz]
  have dL := mul_nonneg cl (hD r)
  have dR := mul_nonneg cr (hD (-r))
  rw [integrals] at integralStrict
  simp only [hlawkaDeficit,←planarCombination_add,show (2:ℝ)*1-1=1 by norm_num,one_mul]
  have xEq : lpNorm p (planarCombination u v x)=N x := eq 0
  have yEq : lpNorm p (planarCombination u v y)=N y := eq 1
  have zEq : lpNorm p (planarCombination u v z)=N z := eq 2
  have xyEq : lpNorm p (planarCombination u v (x+y))=N (x+y) := eq 3
  have xzEq : lpNorm p (planarCombination u v (x+z))=N (x+z) := eq 4
  have yzEq : lpNorm p (planarCombination u v (y+z))=N (y+z) := eq 5
  have tEq : lpNorm p (planarCombination u v (x+y+z))=N (x+y+z) := eq 6
  rw [xEq,yEq,zEq,xyEq,xzEq,yzEq,tEq]
  simp only [N,planarProjection_add]
  simp only [D,scalarAbsoluteDeficit] at dL dR
  nlinarith only [dL,dR,integralStrict]

end HlawkaSchatten.MiddlePrimal
end

section
open Filter Set
open scoped Topology

namespace HlawkaSchatten.MiddlePrimal

private theorem localReplay6_scalarAbsoluteDeficit_rotate (x y z : ℝ) :
    scalarAbsoluteDeficit y z x=scalarAbsoluteDeficit x y z := by
  simp only [scalarAbsoluteDeficit,add_assoc,add_comm,add_left_comm]

private theorem localReplay6_scalarAbsoluteDeficit_swap (x y z : ℝ) :
    scalarAbsoluteDeficit x z y=scalarAbsoluteDeficit x y z := by
  simp only [scalarAbsoluteDeficit,add_assoc,add_comm,add_left_comm]

private theorem localReplay6_scalarAbsoluteDeficit_neg (x y z : ℝ) :
    scalarAbsoluteDeficit (-x) (-y) (-z)=scalarAbsoluteDeficit x y z := by
  simp only [scalarAbsoluteDeficit,←neg_add,abs_neg]

private theorem localReplay6_scalar_strict_two_pos {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : c<0)
    (total : 0<a+b+c) : 0<scalarAbsoluteDeficit a b c := by
  simp only [scalarAbsoluteDeficit,abs_of_pos ha,abs_of_pos hb,abs_of_neg hc,
    abs_of_pos total,abs_of_pos (add_pos ha hb)]
  rcases le_total (a+c) 0 with ac | ac <;> rcases le_total (b+c) 0 with bc | bc
  · rw [abs_of_nonpos ac,abs_of_nonpos bc]
    linarith only [total]
  · rw [abs_of_nonpos ac,abs_of_nonneg bc]
    linarith only [ha]
  · rw [abs_of_nonneg ac,abs_of_nonpos bc]
    linarith only [hb]
  · rw [abs_of_nonneg ac,abs_of_nonneg bc]
    linarith only [hc]

private theorem localReplay6_scalar_strict_two_neg {a b c : ℝ} (ha : a<0) (hb : b<0) (hc : 0<c)
    (total : a+b+c<0) : 0<scalarAbsoluteDeficit a b c := by
  rw [←localReplay6_scalarAbsoluteDeficit_neg]
  apply localReplay6_scalar_strict_two_pos (neg_pos.mpr ha) (neg_pos.mpr hb) (neg_lt_zero.mpr hc)
  linarith only [total]

private theorem localReplay6_continuous_planarProjection (x : ℝ×ℝ) : Continuous (fun t => planarProjection t x) := by
  unfold planarProjection
  fun_prop

/-- When the direction of the first row is isolated, scalar Hlawka is strict
on an open set of projections unless the total is parallel for a reason also
other than exact cancellation of the last two rows. -/
theorem exists_strict_planar_projection_of_isolated (x y z : ℝ×ℝ) (hx : x.1≠0)
    (hy : planarProjection (x.2/x.1) y≠0) (hz : planarProjection (x.2/x.1) z≠0)
    (hT : planarProjection (x.2/x.1) (x+y+z)≠0 ∨ y+z=0) :
    ∃ t, 0<scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z) := by
  let t₀ := x.2/x.1
  let s (e : ℝ) := t₀-e*x.1
  let A (e : ℝ) := planarProjection (s e) x
  let B (e : ℝ) := planarProjection (s e) y
  let C (e : ℝ) := planarProjection (s e) z
  let T (e : ℝ) := planarProjection (s e) (x+y+z)
  have cS : Continuous s := by unfold s; fun_prop
  have cB : Continuous B := (localReplay6_continuous_planarProjection y).comp cS
  have cC : Continuous C := (localReplay6_continuous_planarProjection z).comp cS
  have cT : Continuous T := (localReplay6_continuous_planarProjection (x+y+z)).comp cS
  have Aeq (e : ℝ) : A e=e*x.1^2 := by
    dsimp only [A,s,t₀,planarProjection]
    field_simp
    <;> ring
  have Apos {e : ℝ} (h : 0<e) : 0<A e := Aeq e ▸ mul_pos h (sq_pos_of_ne_zero hx)
  have Aneg {e : ℝ} (h : e<0) : A e<0 := Aeq e ▸ mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hx)
  have Teq (e : ℝ) : T e=A e+B e+C e := by simp only [T,A,B,C,planarProjection_add]
  have zeroS : s 0=t₀ := by simp [s]
  have B0 : B 0≠0 := by simpa only [B,zeroS] using hy
  have C0 : C 0≠0 := by simpa only [C,zeroS] using hz
  have posNear {f : ℝ→ℝ} (cont : Continuous f) (h : 0<f 0) : ∀ᶠ e in 𝓝 0, 0<f e :=
    cont.continuousAt (Ioi_mem_nhds h)
  have negNear {f : ℝ→ℝ} (cont : Continuous f) (h : f 0<0) : ∀ᶠ e in 𝓝 0, f e<0 :=
    cont.continuousAt.eventually_lt_const h
  have choosePos (P : ℝ→Prop) (h : ∀ᶠ e in 𝓝 0,P e) : ∃ e, 0<e ∧ P e := by
    have side : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
    have q : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e ∧ P e := side.and (h.filter_mono nhdsWithin_le_nhds)
    exact q.exists
  have chooseNeg (P : ℝ→Prop) (h : ∀ᶠ e in 𝓝 0,P e) : ∃ e, e<0 ∧ P e := by
    have side : ∀ᶠ e : ℝ in 𝓝[<] 0, e<0 := self_mem_nhdsWithin
    have q : ∀ᶠ e : ℝ in 𝓝[<] 0, e<0 ∧ P e := side.and (h.filter_mono nhdsWithin_le_nhds)
    exact q.exists
  rcases lt_or_gt_of_ne B0 with b | b <;> rcases lt_or_gt_of_ne C0 with c | c
  · have t : T 0<0 := by rw [Teq,Aeq]; linarith only [b,c]
    obtain ⟨e,he,hb,hc,ht⟩ := choosePos _ ((negNear cB b).and ((negNear cC c).and (negNear cT t)))
    refine ⟨s e,?_⟩
    change 0<scalarAbsoluteDeficit (A e) (B e) (C e)
    rw [←localReplay6_scalarAbsoluteDeficit_rotate]
    exact localReplay6_scalar_strict_two_neg hb hc (Apos he) (by linarith only [Teq e,ht])
  · rcases hT with t | cancel
    · have t' : T 0≠0 := by simpa only [T,zeroS] using t
      rcases lt_or_gt_of_ne t' with t' | t'
      · obtain ⟨e,he,hb,hc,ht⟩ := chooseNeg _ ((negNear cB b).and ((posNear cC c).and (negNear cT t')))
        exact ⟨s e,localReplay6_scalar_strict_two_neg (Aneg he) hb hc (by linarith only [Teq e,ht])⟩
      · obtain ⟨e,he,hb,hc,ht⟩ := choosePos _ ((negNear cB b).and ((posNear cC c).and (posNear cT t')))
        refine ⟨s e,?_⟩
        change 0<scalarAbsoluteDeficit (A e) (B e) (C e)
        rw [←localReplay6_scalarAbsoluteDeficit_swap]
        exact localReplay6_scalar_strict_two_pos (Apos he) hc hb (by linarith only [Teq e,ht])
    · obtain ⟨e,he,hb,hc⟩ := chooseNeg _ ((negNear cB b).and (posNear cC c))
      have hcancel : B e+C e=0 := by
        change planarProjection (s e) y+planarProjection (s e) z=0
        rw [←planarProjection_add,cancel]
        simp [planarProjection]
      exact ⟨s e,localReplay6_scalar_strict_two_neg (Aneg he) hb hc (by linarith only [Aneg he,hcancel])⟩
  · rcases hT with t | cancel
    · have t' : T 0≠0 := by simpa only [T,zeroS] using t
      rcases lt_or_gt_of_ne t' with t' | t'
      · obtain ⟨e,he,hb,hc,ht⟩ := chooseNeg _ ((posNear cB b).and ((negNear cC c).and (negNear cT t')))
        refine ⟨s e,?_⟩
        change 0<scalarAbsoluteDeficit (A e) (B e) (C e)
        rw [←localReplay6_scalarAbsoluteDeficit_swap]
        exact localReplay6_scalar_strict_two_neg (Aneg he) hc hb (by linarith only [Teq e,ht])
      · obtain ⟨e,he,hb,hc,ht⟩ := choosePos _ ((posNear cB b).and ((negNear cC c).and (posNear cT t')))
        exact ⟨s e,localReplay6_scalar_strict_two_pos (Apos he) hb hc (by linarith only [Teq e,ht])⟩
    · obtain ⟨e,he,hb,hc⟩ := choosePos _ ((posNear cB b).and (negNear cC c))
      have hcancel : B e+C e=0 := by
        change planarProjection (s e) y+planarProjection (s e) z=0
        rw [←planarProjection_add,cancel]
        simp [planarProjection]
      exact ⟨s e,localReplay6_scalar_strict_two_pos (Apos he) hb hc (by linarith only [Apos he,hcancel])⟩
  · have t : 0<T 0 := by rw [Teq,Aeq]; linarith only [b,c]
    obtain ⟨e,he,hb,hc,ht⟩ := chooseNeg _ ((posNear cB b).and ((posNear cC c).and (posNear cT t)))
    refine ⟨s e,?_⟩
    change 0<scalarAbsoluteDeficit (A e) (B e) (C e)
    rw [←localReplay6_scalarAbsoluteDeficit_rotate]
    exact localReplay6_scalar_strict_two_pos hb hc (Aneg he) (by linarith only [Teq e,ht])

end HlawkaSchatten.MiddlePrimal
end

section
open Filter Set HlawkaSchatten.DiagonalConstruction HlawkaSchatten.HessianCertificate
open scoped Topology

namespace HlawkaSchatten.MiddlePrimal

private theorem localReplay7_projection_at_own_slope (x : ℝ×ℝ) (hx : x.1≠0) :
    planarProjection (x.2/x.1) x=0 := by
  unfold planarProjection
  field_simp
  <;> ring

private theorem localReplay7_projection_ne_at_distinct_slope (x : ℝ×ℝ) (hx : x.1≠0) {s : ℝ}
    (hs : s≠x.2/x.1) : planarProjection s x≠0 := by
  intro zero
  apply hs
  apply (eq_div_iff hx).mpr
  exact (sub_eq_zero.mp zero).symm

private theorem localReplay7_zero_of_two_zero_projections {x : ℝ×ℝ} {s t : ℝ} (hst : s≠t)
    (hs : planarProjection s x=0) (ht : planarProjection t x=0) : x=0 := by
  unfold planarProjection at hs ht
  have prod : (s-t)*x.1=0 := by linarith only [hs,ht]
  have fst := (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hst)
  apply Prod.ext fst
  simp [fst] at hs
  exact hs

/-- A noncollinear planar triple with all rows and its total nonzero has a
strict scalar projection. -/
theorem exists_strict_planar_projection_of_two_slopes (x y z : ℝ×ℝ)
    (hx : x.1≠0) (hy : y.1≠0) (hz : z.1≠0) (hT : (x+y+z).1≠0)
    (hxy : x.2/x.1≠y.2/y.1) :
    ∃ t, 0<scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z) := by
  have strict (a b c : ℝ×ℝ) (ha : a.1≠0) (hb : b.1≠0) (hc : c.1≠0)
      (hab : a.2/a.1≠b.2/b.1) (hac : a.2/a.1≠c.2/c.1)
      (help : planarProjection (a.2/a.1) (a+b+c)≠0 ∨ b.2/b.1=c.2/c.1) :
      ∃ t, 0<scalarAbsoluteDeficit (planarProjection t a) (planarProjection t b) (planarProjection t c) := by
    refine exists_strict_planar_projection_of_isolated a b c ha
      (localReplay7_projection_ne_at_distinct_slope b hb hab) (localReplay7_projection_ne_at_distinct_slope c hc hac) ?_
    rcases help with active | equal
    · exact Or.inl active
    · by_cases ht : planarProjection (a.2/a.1) (a+b+c)=0
      · refine Or.inr (localReplay7_zero_of_two_zero_projections hab ?_ ?_)
        · rw [show a+b+c=a+(b+c) by abel,planarProjection_add,localReplay7_projection_at_own_slope a ha,zero_add] at ht
          exact ht
        · rw [planarProjection_add,localReplay7_projection_at_own_slope b hb,equal,localReplay7_projection_at_own_slope c hc,add_zero]
      · exact Or.inl ht
  have swap (t : ℝ) : scalarAbsoluteDeficit (planarProjection t y) (planarProjection t x) (planarProjection t z)=
      scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z) := by
    simp only [scalarAbsoluteDeficit,add_comm,add_left_comm]
  by_cases hxz : x.2/x.1=z.2/z.1
  · obtain ⟨t,ht⟩ := strict y x z hy hx hz hxy.symm (by simpa only [←hxz] using hxy.symm) (Or.inr hxz)
    exact ⟨t,swap t ▸ ht⟩
  by_cases hyz : y.2/y.1=z.2/z.1
  · exact strict x y z hx hy hz hxy hxz (Or.inr hyz)
  by_cases TZero : planarProjection (x.2/x.1) (x+y+z)=0
  · have t' : planarProjection (y.2/y.1) (y+x+z)≠0 := by
      rw [show y+x+z=x+y+z by abel]
      intro h
      have totalZero := localReplay7_zero_of_two_zero_projections hxy TZero h
      exact hT (congrArg Prod.fst totalZero)
    obtain ⟨t,ht⟩ := strict y x z hy hx hz hxy.symm hyz (Or.inl t')
    exact ⟨t,swap t ▸ ht⟩
  · exact strict x y z hx hy hz hxy hxz (Or.inl TZero)

/-- A nonconstant affine profile has at most one zero. -/
theorem finite_affine_zeros (a b : ℝ) (nontrivial : a≠0 ∨ b≠0) :
    {t : ℝ | a+t*b=0}.Finite := by
  by_cases hb : b=0
  · have ha := nontrivial.resolve_right (fun h => h hb)
    exact Set.finite_empty.subset (by simpa [hb,ha])
  · apply (Set.finite_singleton (-a/b)).subset
    intro t ht
    change a+t*b=0 at ht
    exact Set.mem_singleton_iff.mpr ((eq_div_iff hb).mpr (by linarith only [ht]))

private theorem localReplay7_normHessian_pos_of_minor {p : ℝ} (hp : 2<p) {u v : Fin 3→ℝ}
    {i j : Fin 3} (huI : u i≠0) (huJ : u j≠0) (minor : u i*v j-u j*v i≠0) :
    0<normHessian p u v := by
  have u₀ : u≠0 := fun h => huI (congrFun h i)
  rw [normHessian_cross hp u v u₀]
  refine mul_pos (by linarith only [hp]) (div_pos ?_ (Real.rpow_pos_of_pos (powerSum_pos (by linarith only [hp]) u₀) _))
  have positive : 0<crossSquare p u v i j :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr huI) _) (Real.rpow_pos_of_pos (abs_pos.mpr huJ) _))
      (sq_pos_of_ne_zero minor)
  have nonneg (i j : Fin 3) : 0≤crossSquare p u v i j :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)) (sq_nonneg _)
  have symm (i j : Fin 3) : crossSquare p u v j i=crossSquare p u v i j := by
    unfold crossSquare
    ring
  have diag (i : Fin 3) : crossSquare p u v i i=0 := by simp [crossSquare]
  unfold crossSum
  fin_cases i <;> fin_cases j
  all_goals first
    | (rw [diag] at positive; linarith only [positive])
    | change 0<crossSquare p u v 0 1 at positive
    | change 0<crossSquare p u v 0 2 at positive
    | change 0<crossSquare p u v 1 0 at positive
    | change 0<crossSquare p u v 1 2 at positive
    | change 0<crossSquare p u v 2 0 at positive
    | change 0<crossSquare p u v 2 1 at positive
  all_goals linarith only [positive,nonneg 0 1,nonneg 0 2,nonneg 1 2,symm 0 1,symm 0 2,symm 1 2]

/-- A nonzero basis minor allows the scalar witness to be chosen where the
norm Hessian is positive. -/
theorem exists_curved_strict_planar_projection {p : ℝ} (hp : 2<p) (u v : Fin 3→ℝ)
    {i j : Fin 3} (minor : u i*v j-u j*v i≠0) (x y z : ℝ×ℝ)
    (proj : ∃ t, 0<scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z)) :
    ∃ t, 0<normHessian p (u+t•v) v ∧
      0<scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z) := by
  let d (t : ℝ) := scalarAbsoluteDeficit (planarProjection t x) (planarProjection t y) (planarProjection t z)
  have hd : Continuous d := by
    unfold d scalarAbsoluteDeficit planarProjection
    fun_prop
  obtain ⟨t₀,ht₀⟩ := proj
  have posSet : {t : ℝ | 0<d t}∈𝓝 t₀ := hd.continuousAt (Ioi_mem_nhds ht₀)
  have inf : {t : ℝ | 0<d t}.Infinite := infinite_of_mem_nhds t₀ posSet
  have nI : u i≠0 ∨ v i≠0 := by
    by_contra! h
    exact minor (by simp [h.1,h.2])
  have nJ : u j≠0 ∨ v j≠0 := by
    by_contra! h
    exact minor (by simp [h.1,h.2])
  have exceptional := (finite_affine_zeros (u i) (v i) nI).union (finite_affine_zeros (u j) (v j) nJ)
  obtain ⟨t,ht,avoid⟩ := (inf.sdiff exceptional).nonempty
  have i₀ : (u+t•v) i≠0 := fun h => avoid (Or.inl h)
  have j₀ : (u+t•v) j≠0 := fun h => avoid (Or.inr h)
  have det : (u+t•v) i*v j-(u+t•v) j*v i=u i*v j-u j*v i := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  exact ⟨t,localReplay7_normHessian_pos_of_minor hp i₀ j₀ (det ▸ minor),ht⟩

end HlawkaSchatten.MiddlePrimal
end

section
open Set HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

private def localReplay8_shearPair (s : ℝ) (a : ℝ×ℝ) : ℝ×ℝ := (a.1+s*a.2,a.2)

private theorem localReplay8_shearPair_add (s : ℝ) (a b : ℝ×ℝ) :
    localReplay8_shearPair s (a+b)=localReplay8_shearPair s a+localReplay8_shearPair s b := by
  apply Prod.ext
  · change a.1+b.1+s*(a.2+b.2)=a.1+s*a.2+(b.1+s*b.2)
    ring
  · rfl

private theorem localReplay8_shearPair_combination (s : ℝ) (u v : Fin 3→ℝ) (a : ℝ×ℝ) :
    planarCombination u (v-s•u) (localReplay8_shearPair s a)=planarCombination u v a := by
  funext k
  simp only [planarCombination,localReplay8_shearPair,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

/-- Hlawka is strict for an arbitrary planar triple with two independent
rows, three nonzero rows, and nonzero total. -/
theorem ordinary_deficit_positive_of_planar_coordinates {p : ℝ} (hp : 2<p)
    (u v : Fin 3→ℝ) {i j : Fin 3} (basisMinor : u i*v j-u j*v i≠0)
    (x y z : ℝ×ℝ) (hxy : x.1*y.2-x.2*y.1≠0) (hz : z≠0) (total : x+y+z≠0) :
    0<hlawkaDeficit p 1 (planarCombination u v x) (planarCombination u v y) (planarCombination u v z) := by
  let Q := planarRowsAndSums x y z
  let exceptional (k : Fin 7) := {s : ℝ | Q k≠0 ∧ (localReplay8_shearPair s (Q k)).1=0}
  have finite (k : Fin 7) : (exceptional k).Finite := by
    by_cases hk : Q k=0
    · exact Set.finite_empty.subset (by simp [exceptional,hk])
    · have n : (Q k).1≠0 ∨ (Q k).2≠0 := by
        by_contra! hz
        exact hk (Prod.ext hz.1 hz.2)
      exact (finite_affine_zeros (Q k).1 (Q k).2 n).subset (fun _ hs => hs.2)
  have unionFinite := Set.finite_iUnion finite
  obtain ⟨s,_,avoid⟩ := (Set.infinite_univ.sdiff unionFinite).nonempty
  have nonzeroFirst : ∀ k, (localReplay8_shearPair s (Q k)).1≠0 ∨ Q k=0 := by
    intro k
    by_contra! h
    exact avoid (Set.mem_iUnion.mpr ⟨k,h.2,h.1⟩)
  let X := localReplay8_shearPair s x
  let Y := localReplay8_shearPair s y
  let Z := localReplay8_shearPair s z
  let V := v-s•u
  have x₀ : x≠0 := fun h => hxy (by simp [h])
  have y₀ : y≠0 := fun h => hxy (by simp [h])
  have hx : X.1≠0 := (nonzeroFirst 0).resolve_right x₀
  have hy : Y.1≠0 := (nonzeroFirst 1).resolve_right y₀
  have hz' : Z.1≠0 := (nonzeroFirst 2).resolve_right hz
  have hT : (X+Y+Z).1≠0 := by
    have h : (localReplay8_shearPair s (x+y+z)).1≠0 := (nonzeroFirst 6).resolve_right total
    simpa only [X,Y,Z,localReplay8_shearPair_add] using h
  have sameQ (k : Fin 7) : planarRowsAndSums X Y Z k=localReplay8_shearPair s (Q k) := by
    fin_cases k <;> simp [Q,planarRowsAndSums,X,Y,Z,localReplay8_shearPair_add]
  have regular : ∀ k : Fin 7, (planarRowsAndSums X Y Z k).1≠0 ∨ planarRowsAndSums X Y Z k=0 := by
    intro k
    rw [sameQ]
    rcases nonzeroFirst k with h | h
    · exact Or.inl h
    · right
      simp [h,localReplay8_shearPair]
  have xyDifferent : X.2/X.1≠Y.2/Y.1 := by
    intro same
    have eq := (div_eq_div_iff hx hy).mp same
    change x.2*(y.1+s*y.2)=y.2*(x.1+s*x.2) at eq
    exact hxy (by linarith only [eq])
  have detV : u i*V j-u j*V i=u i*v j-u j*v i := by
    simp only [V,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have minorV : u i*V j-u j*V i≠0 := detV ▸ basisMinor
  have lineNonzero (t : ℝ) : u+t•V≠0 := by
    intro zero
    have iEq : u i+t*V i=0 := congrFun zero i
    have jEq : u j+t*V j=0 := congrFun zero j
    exact minorV (by linear_combination V j*iEq-V i*jEq)
  obtain ⟨t,curved,strict⟩ := exists_curved_strict_planar_projection hp u V minorV X Y Z
    (exists_strict_planar_projection_of_two_slopes X Y Z hx hy hz' hT xyDifferent)
  have positive := ordinary_planar_deficit_pos_of_projection hp u V lineNonzero X Y Z regular t curved strict
  simpa only [X,Y,Z,V,localReplay8_shearPair_combination] using positive

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

def tripleDeterminant (x y z : Fin 3→ℝ) : ℝ :=
  x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)

/-- A rank-two triple cannot be an ordinary equality or counterexample
when its rows and total are all nonzero. -/
theorem ordinary_deficit_positive_of_planar_noncollinear {p : ℝ} (hp : 2<p)
    (x y z : Fin 3→ℝ) {i j : Fin 3} (minor : x i*y j-x j*y i≠0) (detZero : tripleDeterminant x y z=0)
    (hz : z≠0) (total : x+y+z≠0) : 0<hlawkaDeficit p 1 x y z := by
  let M := x i*y j-x j*y i
  let A := (z i*y j-z j*y i)/M
  let B := (x i*z j-x j*z i)/M
  have zEq : z=planarCombination x y (A,B) := by
    funext k
    change z k=(z i*y j-z j*y i)/(x i*y j-x j*y i)*x k+(x i*z j-x j*z i)/(x i*y j-x j*y i)*y k
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div]
    apply (eq_div_iff minor).mpr
    unfold tripleDeterminant at detZero
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals simp only [show (⟨0,by decide⟩ : Fin 3)=0 from rfl,
      show (⟨1,by decide⟩ : Fin 3)=1 from rfl,show (⟨2,by decide⟩ : Fin 3)=2 from rfl]
    all_goals first
      | (ring; done)
      | (linear_combination detZero; done)
      | linear_combination -detZero
  have xEq : planarCombination x y (1,0)=x := by simp [planarCombination]
  have yEq : planarCombination x y (0,1)=y := by simp [planarCombination]
  have nonzero : (A,B)≠0 := by
    intro zero
    rw [zEq,zero] at hz
    exact hz (by simp [planarCombination])
  have totalNe : (1,0)+(0,1)+(A,B)≠0 := by
    intro zero
    have h := congrArg (planarCombination x y) zero
    rw [planarCombination_add,planarCombination_add,xEq,yEq,←zEq] at h
    exact total (by simpa [planarCombination] using h)
  have pos := ordinary_deficit_positive_of_planar_coordinates hp x y minor (1,0) (0,1) (A,B)
    (by norm_num) nonzero totalNe
  simpa only [xEq,yEq,←zEq] using pos

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem ordinary_deficit_nonnegative_of_planar_noncollinear {p : ℝ} (hp : 2<p)
    (x y z : Fin 3→ℝ) {i j : Fin 3} (minor : x i*y j-x j*y i≠0) (detZero : tripleDeterminant x y z=0) :
    0≤hlawkaDeficit p 1 x y z := by
  have p₀ : 0<p := by linarith only [hp]
  by_cases hz : z=0
  · subst z
    simp only [hlawkaDeficit,one_mul,add_zero,lpNorm_zero p₀]
    linarith
  by_cases total : x+y+z=0
  · have xy : x+y= -z := by calc
      x+y = (x+y+z)-z := by abel
      _ = -z := by rw [total,zero_sub]
    have xz : x+z= -y := by calc
      x+z = (x+y+z)-y := by abel
      _ = -y := by rw [total,zero_sub]
    have yz : y+z= -x := by calc
      y+z = (x+y+z)-x := by abel
      _ = -x := by rw [total,zero_sub]
    simp only [hlawkaDeficit,one_mul,xy,xz,yz,neg_add_cancel,lpNorm_zero p₀,lpNorm_neg]
    linarith
  exact (ordinary_deficit_positive_of_planar_noncollinear hp x y z minor detZero hz total).le

private theorem localReplay10_ordinary_deficit_change_third {p : ℝ} (hp : 1≤p)
    (x y z w : Fin 3→ℝ) : hlawkaDeficit p 1 x y w≤hlawkaDeficit p 1 x y z+4*lpNorm p (z-w) := by
  have row := lpNorm_add hp z (w-z)
  rw [show z+(w-z)=w by abel,show w-z= -(z-w) by abel,lpNorm_neg] at row
  have total := lpNorm_add hp (x+y+z) (w-z)
  rw [show x+y+z+(w-z)=x+y+w by abel,show w-z= -(z-w) by abel,lpNorm_neg] at total
  have xz := lpNorm_add hp (x+w) (z-w)
  rw [show x+w+(z-w)=x+z by abel] at xz
  have yz := lpNorm_add hp (y+w) (z-w)
  rw [show y+w+(z-w)=y+z by abel] at yz
  unfold hlawkaDeficit
  linarith only [row,total,xz,yz]

/-- A quantitative planar exclusion. The first two coordinates pick a nonzero
minor of the first two rows. A sharp failure must have determinant larger than
the product of this minor, the sharp excess, and the total pair gap, divided by four. -/
theorem sharp_failure_det_gt_scaled_pair_gap {p K : ℝ} (hp : 2<p)
    (x y z : Fin 3→ℝ) (minor : x 0*y 1-x 1*y 0≠0) (negative : hlawkaDeficit p K x y z<0) :
    |x 0*y 1-x 1*y 0| * (K-1)*pairGapSum (lpNorm p) x y z<4*|tripleDeterminant x y z| := by
  let M := x 0*y 1-x 1*y 0
  let c := tripleDeterminant x y z/M
  let e : Fin 3→ℝ := ![0,0,1]
  let w := z-c•e
  have hw : tripleDeterminant x y w=0 := by
    have cancel : c*M=tripleDeterminant x y z := div_mul_cancel₀ _ minor
    change tripleDeterminant x y (z-c•e)=0
    unfold tripleDeterminant
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    have h0 : e 0=0 := rfl
    have h1 : e 1=0 := rfl
    have h2 : e 2=1 := rfl
    rw [h0,h1,h2]
    dsimp only [M,tripleDeterminant] at cancel
    nlinarith only [cancel]
  have positive : 0<p := by linarith only [hp]
  have unit : lpNorm p e=1 := by
    simp [lpNorm,e,Fin.sum_univ_three,Real.zero_rpow positive.ne']
  have step : lpNorm p (z-w)=|c| := by
    rw [show z-w=c•e by dsimp only [w]; abel,lpNorm_smul positive,unit,mul_one]
  have d0 := ordinary_deficit_nonnegative_of_planar_noncollinear hp x y w minor hw
  have dc := localReplay10_ordinary_deficit_change_third (show 1≤p by linarith only [hp]) x y z w
  rw [step] at dc
  have low : -(4*|c|)≤hlawkaDeficit p 1 x y z := by linarith only [d0,dc]
  rw [hlawkaDeficit_eq] at low negative
  have bound : (K-1)*pairGapSum (lpNorm p) x y z<4*|c| := by linarith only [low,negative]
  have scale := mul_lt_mul_of_pos_left bound (abs_pos.mpr minor)
  have product : |M| * |c|=|tripleDeterminant x y z| := by
    rw [show |c|=|tripleDeterminant x y z|/|M| from abs_div _ _,mul_comm,
      div_mul_cancel₀ _ (abs_pos.mpr minor).ne']
  calc
    _ = |M| * ((K-1)*pairGapSum (lpNorm p) x y z) := by dsimp [M]; ring
    _ < |M| * (4*|c|) := scale
    _ = _ := by linarith only [product]

end HlawkaSchatten.MiddlePrimal
end

theorem solution {p K : ℝ} (hp : 2<p) (x y z : Fin 3→ℝ)
    (minor : x 0*y 1-x 1*y 0≠0) (negative : hlawkaDeficit p K x y z<0) :
    |x 0*y 1-x 1*y 0| * (K-1)*pairGapSum (lpNorm p) x y z <
      4*|x 0*(y 1*z 2-y 2*z 1)-x 1*(y 0*z 2-y 2*z 0)+x 2*(y 0*z 1-y 1*z 0)| := by
  exact sharp_failure_det_gt_scaled_pair_gap hp x y z minor negative

#print axioms solution
