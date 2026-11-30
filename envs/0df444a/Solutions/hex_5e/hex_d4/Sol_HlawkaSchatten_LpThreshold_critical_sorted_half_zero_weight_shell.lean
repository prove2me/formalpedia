-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_zero_weight_shell
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:19:45.252398+00:00
-- url     : https://prove2.me/submissions/d3aef6de-7514-431c-9393-8991de53196c

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators Topology
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


section
namespace HlawkaSchatten.Threshold
open Set
noncomputable def moment (q x : ℝ) : ℝ := |x| ^ q

theorem moment_convex {q : ℝ} (hq : 1 ≤ q) : ConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ s t hs ht hst
  simp only [smul_eq_mul,moment]
  have h : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul, abs_of_nonneg hs, abs_of_nonneg ht] using abs_add_le (s*a) (t*b)
  have hj := (convexOn_rpow hq).2
    (show |a| ∈ Ici 0 from abs_nonneg a) (show |b| ∈ Ici 0 from abs_nonneg b) hs ht hst
  exact (Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)).trans hj

theorem moment_even (q x : ℝ) : moment q (-x) = moment q x := by
  simp [moment]
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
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
namespace HlawkaSchatten.Threshold
open Set
def rayPoint {R : Type*} [One R] (main : Fin 3) (x y : R) : Fin 3 → R :=
  ![![1,x,y],![x,1,y],![x,y,1]] main

private theorem rayPoint_zero {R : Type*} [One R] (x y : R) : rayPoint 0 x y=![1,x,y] := rfl
private theorem rayPoint_one {R : Type*} [One R] (x y : R) : rayPoint 1 x y=![x,1,y] := rfl
private theorem rayPoint_two {R : Type*} [One R] (x y : R) : rayPoint 2 x y=![x,y,1] := rfl

theorem ray_normalize (v : Fin 3 → ℝ) (h : v≠0) :
    ∃ (t : ℝ) (main : Fin 3) (x y : ℝ), |x|≤1 ∧ |y|≤1 ∧ v=t • rayPoint main x y := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|) Finset.univ_nonempty
  have hmax (k : Fin 3) : |v k|≤|v j| := hj k (Finset.mem_univ k)
  have ht : v j≠0 := by
    intro he
    apply h
    funext k
    have H := hmax k
    rw [he,abs_zero] at H
    exact abs_eq_zero.mp (le_antisymm H (abs_nonneg _))
  have hratio (k : Fin 3) : |v k/v j|≤1 := by
    rw [abs_div,div_le_iff₀ (abs_pos.mpr ht),one_mul]
    exact hmax k
  fin_cases j
  · refine ⟨v 0,0,v 1/v 0,v 2/v 0,hratio 1,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_zero,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 0≠0 from ht),mul_comm (v 0)]
  · refine ⟨v 1,1,v 0/v 1,v 2/v 1,hratio 0,hratio 2,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_one,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 1≠0 from ht),mul_comm (v 1)]
  · refine ⟨v 2,2,v 0/v 2,v 1/v 2,hratio 0,hratio 1,?_⟩
    funext k
    fin_cases k <;> simp [rayPoint_two,Pi.smul_apply,Matrix.cons_val_two,smul_eq_mul,
      (show v 2≠0 from ht),mul_comm (v 2)]

def RayBudget (q : ℝ) (w : Fin 4 → ℝ) (a x : Fin 3 → ℝ) (h : ℝ) : Prop :=
  (∑ i,w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2))≤
    ∑ j,a j * moment q (x j)

private theorem signCenters_mul (t x y z : ℝ) (i : Fin 4) :
    signCenters (t*x) (t*y) (t*z) i = t*signCenters x y z i := by
  fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem RayBudget.scale {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ} {h : ℝ}
    (H : RayBudget q w a x h) (t : ℝ) : RayBudget q w a (t • x) (t*h) := by
  have moment_mul (s : ℝ) : moment q (t*s)=|t|^q*moment q s := by
    rw [moment,abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),moment]
  unfold RayBudget at H ⊢
  simp only [Pi.smul_apply,smul_eq_mul]
  simp_rw [signCenters_mul,← mul_sub,mul_div_assoc,moment_mul]
  have reorder (a b : ℝ) : a*(|t|^q*b)=|t|^q*(a*b) := by ring
  simp_rw [reorder,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (abs_nonneg _) _)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem rayPoint_mem_same_interval {a b x y : ℝ} {main : Fin 3}
    (hA : a≤1) (hB : 1≤b) (hx : a≤x ∧ x≤b) (hy : a≤y ∧ y≤b) (i : Fin 3) :
    a≤rayPoint main x y i ∧ rayPoint main x y i≤b := by
  fin_cases main <;> fin_cases i <;> first
    | exact ⟨hA,hB⟩
    | exact hx
    | exact hy
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def halfNormalized : Set (Fin 3 → ℝ) :=
  Icc (fun _ => -1) (fun _ => 1) ∩ ⋃ i : Fin 3, {x | x i=1}

theorem halfNormalized_compact : IsCompact halfNormalized :=
  isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_eq (continuous_apply i) continuous_const)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
noncomputable def signedMoment (q t : ℝ) : ℝ :=
  if 0≤t then t^(q-1) else -(-t)^(q-1)

theorem signedMoment_mono {q : ℝ} (hq : 1≤q) : Monotone (signedMoment q) := by
  intro s t h
  unfold signedMoment
  have hp : 0≤q-1 := sub_nonneg.mpr hq
  by_cases hs : 0≤s
  · rw [if_pos hs,if_pos (hs.trans h)]
    exact Real.rpow_le_rpow hs h hp
  · by_cases ht : 0≤t
    · rw [if_neg hs,if_pos ht]
      exact (neg_nonpos.mpr (Real.rpow_nonneg (by linarith only [hs]) _)).trans
        (Real.rpow_nonneg ht _)
    · rw [if_neg hs,if_neg ht]
      exact neg_le_neg (Real.rpow_le_rpow (by linarith only [ht]) (by linarith only [h]) hp)

theorem hasDerivAt_moment {q : ℝ} (hq : 1<q) (t : ℝ) :
    HasDerivAt (moment q) (q*signedMoment q t) t := by
  have hv : q*signedMoment q t=q*|t|^(q-2)*t := by
    unfold signedMoment
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · rw [if_neg (not_le.mpr ht),abs_of_neg ht,show q-1=q-2+1 by ring,
        Real.rpow_add_one (neg_ne_zero.mpr ht.ne)]
      ring
    · simp [Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    · rw [if_pos ht.le,abs_of_pos ht,show q-1=q-2+1 by ring,Real.rpow_add_one ht.ne']
      ring
  rw [hv]
  exact hasDerivAt_abs_rpow t hq
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem moment_strictConvex {q : ℝ} (hq : 1 < q) : StrictConvexOn ℝ univ (moment q) := by
  refine ⟨convex_univ, ?_⟩
  intro a _ b _ hab s t hs ht hst
  simp only [smul_eq_mul,moment]
  have hnorm : |s*a+t*b| ≤ s*|a|+t*|b| := by
    simpa only [abs_mul,abs_of_pos hs,abs_of_pos ht] using abs_add_le (s*a) (t*b)
  by_cases he : |a|=|b|
  · obtain heq | hop := abs_eq_abs.mp he
    · exact (hab heq).elim
    have ha : a≠0 := by
      rintro rfl
      exfalso
      apply hab
      linarith only [hop]
    have hc : |s-t| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hr : |s*a+t*b| < |a| := by
      rw [show b = -a by linarith only [hop],show s*a+t*(-a)=(s-t)*a by ring,abs_mul]
      exact mul_lt_of_lt_one_left (abs_pos.mpr ha) hc
    calc
      _ < |a|^q := Real.rpow_lt_rpow (abs_nonneg _) hr (zero_lt_one.trans hq)
      _ = _ := by rw [← he,←add_mul,hst,one_mul]
  · exact (Real.rpow_le_rpow (abs_nonneg _) hnorm (zero_le_one.trans hq.le)).trans_lt
      ((strictConvexOn_rpow hq).2 (show |a|∈Ici 0 from abs_nonneg a) (show |b|∈Ici 0 from abs_nonneg b)
        he hs ht hst)

theorem paired_mean_strict {q a b m : ℝ} (hq : 1 < q) (ham : a<m) (hmb : m<b) :
    moment q m + moment q (a+b-m) < moment q a + moment q b := by
  have hab : 0 < b-a := sub_pos.mpr (ham.trans hmb)
  let t := (m-a)/(b-a)
  have h0 : 0 < t := div_pos (sub_pos.mpr ham) hab
  have h1 : t < 1 := (div_lt_one hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    (sub_pos.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_strictConvex hq).2 (mem_univ a) (mem_univ b) (ham.trans hmb).ne
    h0 (sub_pos.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,ha] at hC
  simp only [smul_eq_mul,hb] at hD
  linarith only [hC,hD]

theorem signedMoment_strictMono {q : ℝ} (hq : 1 < q) : StrictMono (signedMoment q) := by
  intro a b hab
  have hp : 0<q-1 := sub_pos.mpr hq
  unfold signedMoment
  by_cases ha : 0≤a
  · rw [if_pos ha,if_pos (ha.trans hab.le)]
    exact Real.rpow_lt_rpow ha hab hp
  by_cases hb : 0≤b
  · rw [if_neg ha,if_pos hb]
    exact (neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (lt_of_not_ge ha)) _)).trans_le
      (Real.rpow_nonneg hb _)
  · rw [if_neg ha,if_neg hb]
    exact neg_lt_neg (Real.rpow_lt_rpow (neg_nonneg.mpr (le_of_not_ge hb)) (neg_lt_neg hab) hp)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem strict_improvement_of_derivative {f : ℝ → ℝ} {m s : ℝ}
    (h : HasDerivAt f s m) (hs : s≠0) : ∃ t, f t < f m := by
  by_contra! e
  exact hs ((show IsLocalMin f m from Filter.Eventually.of_forall e).hasDerivAt_eq_zero h)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem taylor_lower_of_derivatives {f df ddf : ℝ → ℝ} {m : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m≤ddf t) :
    f 0+df 0+m/2≤f 1 := by
  let g := fun t : ℝ => f t-(f 0+df 0*t+(m/2)*t^2)
  let dg := fun t : ℝ => df t-df 0-m*t
  have hZero : (0:ℝ)∈Icc 0 1 := by norm_num
  have hOne : (1:ℝ)∈Icc 0 1 := by norm_num
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t-m) t := by
    have H := (((h₂ t ht).sub_const (df 0)).sub ((hasDerivAt_id t).const_mul m))
    convert H using 1 <;> first | rfl | (funext x; rfl) | simp
  have mono₁ : MonotoneOn dg (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₁ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₁ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(step₁ t (interior_subset ht)).deriv]
    exact sub_nonneg.mpr (hm t (interior_subset ht))
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have linear := ((hasDerivAt_id t).const_mul (df 0)).const_add (f 0)
    have quadratic := ((hasDerivAt_id t).pow 2).const_mul (m/2)
    convert (h₁ t ht).sub (linear.add quadratic) using 1 <;>
      first | rfl | simp [dg]; ring
  have mono₂ : MonotoneOn g (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (step₂ t ht).continuousAt.continuousWithinAt)
      (fun t ht => (step₂ t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [(step₂ t ht').deriv]
    have H := mono₁ hZero ht' ht'.1
    simpa only [dg,sub_self,mul_zero,sub_zero] using H
  have H := mono₂ hZero hOne zero_le_one
  simpa only [g,mul_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero,sub_self,
    mul_one,one_pow,sub_nonneg] using H
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem hasDerivAt_signedMoment_away (q : ℝ) {x : ℝ} (hx : x≠0) :
    HasDerivAt (signedMoment q) ((q-1)*|x|^(q-2)) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · have H := ((Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl (neg_ne_zero.mpr hx))).comp x
      (hasDerivAt_id x).neg).neg
    simp only [Function.comp_apply,id_eq,neg_mul,one_mul,mul_neg,mul_one,neg_neg,
      show q-1-1=q-2 by ring] at H
    rw [abs_of_neg h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_neg (not_le.mpr hy)
  · have H := Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hx)
    rw [show q-1-1=q-2 by ring] at H
    rw [abs_of_pos h]
    refine H.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_pos (show (0:ℝ)≤y from hy.le)

noncomputable def momentRayValue {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*moment q (x i+t*y i)

noncomputable def momentRaySlope {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*(q*signedMoment q (x i+t*y i)*y i)

noncomputable def momentRayCurvature {ι : Type*} [Fintype ι] (q : ℝ)
    (w x y : ι → ℝ) (t : ℝ) : ℝ := ∑ i,w i*|x i+t*y i|^(q-2)*(y i)^2

theorem hasDerivAt_momentRayValue {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w x y : ι → ℝ) (t : ℝ) :
    HasDerivAt (momentRayValue q w x y) (momentRaySlope q w x y t) t := by
  apply HasDerivAt.fun_sum (u:=Finset.univ)
  intro i _
  have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
  exact ((hasDerivAt_moment hq _).comp t ha).const_mul (w i)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem rpow_sub_upper {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : B≤x) (hxy : x≤y) :
    y^(q-1)-x^(q-1)≤(q-1)*B^(q-2)*(y-x) := by
  let C := (q-1)*B^(q-2)
  let f := fun x : ℝ => C*x-x^(q-1)
  have hd {z : ℝ} (hz : 0<z) : HasDerivAt f (C-(q-1)*z^(q-2)) z := by
    have H := ((hasDerivAt_id z).const_mul C).sub
      (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne'))
    convert H using 1 <;> first | rfl |
      simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
  have hm : MonotoneOn f (Ici B) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici B)
      (fun x h => (hd (hB.trans_le h)).continuousAt.continuousWithinAt)
      (fun x h => (hd (hB.trans_le (interior_subset h))).differentiableAt.differentiableWithinAt) ?_
    intro z hz
    have hz' : B≤z := interior_subset hz
    rw [(hd (hB.trans_le hz')).deriv]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hz' (sub_nonpos.mpr hq₂)) (sub_nonneg.mpr hq.le))
  have H := hm hx (hx.trans hxy) hxy
  change C*x-x^(q-1)≤C*y-y^(q-1) at H
  linarith only [H]
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem moment_taylor_upper_smooth {q B x d : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤x+d) ∨ (x≤ -B ∧ x+d≤ -B)) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+
      q*(q-1)/2*B^(q-2)*d^2 := by
  let C := (q-1)*B^(q-2)
  let α := q*signedMoment q x*d
  let β := q*C*d^2/2
  let f := fun t : ℝ => moment q x+α*t+β*t^2-moment q (x+d*t)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hB.le _)
  have hq₀ := zero_lt_one.trans hq
  have hder (t : ℝ) : HasDerivAt f
      (q*C*d^2*t-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have H := ((hasDerivAt_id t).const_mul α).const_add (moment q x)
    have G := ((hasDerivAt_id t).pow 2).const_mul β
    have J : HasDerivAt (fun t : ℝ => x+d*t) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have K := (hasDerivAt_moment hq (x+d*t)).comp t J
    convert (H.add G).sub K using 1 <;> first | rfl |
      simp only [id_eq,show 2-1=1 by decide,pow_one,Nat.cast_ofNat,mul_one] <;>
      dsimp [α,β] <;> ring
  have hm : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ : t∈Icc (0:ℝ) 1 := interior_subset ht
    have hRepr : x+d*t=(1-t)*x+t*(x+d) := by ring
    have hSep : (B≤x ∧ B≤x+d*t) ∨ (x≤ -B ∧ x+d*t≤ -B) := by
      rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
      · left
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
      · right
        refine ⟨hx,?_⟩
        rw [hRepr]
        have A := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht₁)
        have B := mul_le_mul_of_nonneg_left hy ht₀
        linarith only [A,B]
    have H := signedMoment_lipschitz_separated hq hq₂ hB hSep
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀] at H
    let J := signedMoment q (x+d*t)-signedMoment q x
    have E : q*d*J≤q*C*d^2*t := by
      calc
        _ = q*(d*J) := by ring
        _ ≤ q*(|d| * |J|) := mul_le_mul_of_nonneg_left (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (C*(|d| * t))) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = q*C*|d|^2*t := by ring
        _ = _ := by rw [sq_abs]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr E
  have H := hm (show (0:ℝ)∈Icc 0 1 by norm_num) (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have HH : moment q (x+d)≤moment q x+α+β := by
    simpa only [f,zero_pow (by decide : (2:ℕ)≠0),mul_zero,add_zero,sub_self,
      mul_one,one_pow,sub_nonneg] using H
  dsimp [α,β,C] at HH
  linarith only [HH]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

structure SeamJet where
  value : ℝ
  first : ℝ
  second : ℝ

namespace SeamJet

def const (c : ℝ) : SeamJet := ⟨c,0,0⟩
def affine (a b t : ℝ) : SeamJet := ⟨a+b*t,b,0⟩
def plus (x y : SeamJet) : SeamJet := ⟨x.value+y.value,x.first+y.first,x.second+y.second⟩
def minus (x y : SeamJet) : SeamJet := ⟨x.value-y.value,x.first-y.first,x.second-y.second⟩
def times (x y : SeamJet) : SeamJet :=
  ⟨x.value*y.value,x.first*y.value+x.value*y.first,x.second*y.value+2*x.first*y.first+x.value*y.second⟩

noncomputable def affinePower (q b t : ℝ) : SeamJet :=
  ⟨(1+b*t)^q,q*b*(1+b*t)^(q-1),q*(q-1)*b^2*(1+b*t)^(q-2)⟩

def Correct (f : ℝ → SeamJet) (t : ℝ) : Prop :=
  HasDerivAt (fun s => (f s).value) (f t).first t ∧
    HasDerivAt (fun s => (f s).first) (f t).second t

theorem correct_const (c t : ℝ) : Correct (fun _ => const c) t :=
  ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩

theorem correct_affine (a b t : ℝ) : Correct (affine a b) t := by
  refine ⟨?_,hasDerivAt_const _ _⟩
  simpa only [affine,id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a

theorem Correct.add {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).plus (g s)) t :=
  ⟨hf.1.add hg.1,hf.2.add hg.2⟩

theorem Correct.sub {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).minus (g s)) t :=
  ⟨hf.1.sub hg.1,hf.2.sub hg.2⟩

theorem Correct.mul {f g : ℝ → SeamJet} {t : ℝ} (hf : Correct f t) (hg : Correct g t) :
    Correct (fun s => (f s).times (g s)) t := by
  refine ⟨?_,?_⟩
  · exact hf.1.fun_mul hg.1
  · convert (hf.2.fun_mul hg.1).add (hf.1.fun_mul hg.2) using 1 <;> first | rfl | simp only [times]; ring

theorem correct_affinePower {q b t : ℝ} (h : 0<1+b*t) : Correct (affinePower q b) t := by
  have H := (correct_affine 1 b t).1
  refine ⟨?_,?_⟩
  · convert H.rpow_const (Or.inl h.ne') using 1 <;> first | rfl | simp only [affine,affinePower]; ring
  · convert (H.rpow_const (p:=q-1) (Or.inl h.ne')).const_mul (q*b) using 1 <;>
      first | rfl | simp only [affine,affinePower,show q-1-1=q-2 by ring]; ring

def ContinuousAtJet {α : Type*} [TopologicalSpace α] (f : α → SeamJet) (x : α) : Prop :=
  ContinuousAt (fun p => (f p).value) x ∧ ContinuousAt (fun p => (f p).first) x ∧
    ContinuousAt (fun p => (f p).second) x

theorem cont_affine {α : Type*} [TopologicalSpace α] {x : α} {a b t : α → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (ht : ContinuousAt t x) :
    ContinuousAtJet (fun p => affine (a p) (b p) (t p)) x :=
  ⟨ha.add (hb.mul ht),hb,continuousAt_const⟩

theorem cont_const {α : Type*} [TopologicalSpace α] {x : α} {f : α → ℝ} (hf : ContinuousAt f x) :
    ContinuousAtJet (fun p => const (f p)) x := ⟨hf,continuousAt_const,continuousAt_const⟩

theorem ContinuousAtJet.add {α : Type*} [TopologicalSpace α] {x : α} {f g : α → SeamJet}
    (hf : ContinuousAtJet f x) (hg : ContinuousAtJet g x) :
    ContinuousAtJet (fun p => (f p).plus (g p)) x :=
  ⟨hf.1.add hg.1,hf.2.1.add hg.2.1,hf.2.2.add hg.2.2⟩

theorem ContinuousAtJet.sub {α : Type*} [TopologicalSpace α] {x : α} {f g : α → SeamJet}
    (hf : ContinuousAtJet f x) (hg : ContinuousAtJet g x) :
    ContinuousAtJet (fun p => (f p).minus (g p)) x :=
  ⟨hf.1.sub hg.1,hf.2.1.sub hg.2.1,hf.2.2.sub hg.2.2⟩

theorem ContinuousAtJet.mul {α : Type*} [TopologicalSpace α] {x : α} {f g : α → SeamJet}
    (hf : ContinuousAtJet f x) (hg : ContinuousAtJet g x) :
    ContinuousAtJet (fun p => (f p).times (g p)) x :=
  ⟨hf.1.mul hg.1,(hf.2.1.mul hg.1).add (hf.1.mul hg.2.1),
    ((hf.2.2.mul hg.1).add ((hf.2.1.const_mul 2).mul hg.2.1)).add (hf.1.mul hg.2.2)⟩

theorem cont_affinePower {α : Type*} [TopologicalSpace α] {x : α} {q : ℝ} {b t : α → ℝ}
    (hb : ContinuousAt b x) (ht : ContinuousAt t x) (h : 1+b x*t x≠0) :
    ContinuousAtJet (fun p => affinePower q (b p) (t p)) x := by
  have H : ContinuousAt (fun p => 1+b p*t p) x := continuousAt_const.add (hb.mul ht)
  have C (s : ℝ) : ContinuousAt (fun p => (1+b p*t p)^s) x := H.rpow_const (Or.inl h)
  exact ⟨C q,(hb.const_mul q).mul (C (q-1)),((hb.pow 2).const_mul (q*(q-1))).mul (C (q-2))⟩

end SeamJet

noncomputable def seamDefectJet (q D τ d k v t : ℝ) : SeamJet :=
  let A := SeamJet.affinePower q ((1-τ)*k) t
  let B := SeamJet.affinePower q (-τ*k) t
  let C := SeamJet.affinePower q v t
  let R := SeamJet.affinePower q ((1-2*τ)*k-v) t
  let W := SeamJet.affine 0 (D*d) t
  ((R.plus C).minus A).minus B |>.minus
    (W.times ((C.minus ((SeamJet.const τ).times A)).minus ((SeamJet.const (1-τ)).times B)))

noncomputable def seamGradientJet (q ε τ d k v t : ℝ) : SeamJet :=
  let A := SeamJet.affinePower (q-1) ((1-τ)*k) t
  let B := SeamJet.affinePower (q-1) (-τ*k) t
  let C := SeamJet.affinePower (q-1) v t
  let R := SeamJet.affinePower (q-1) ((1-2*τ)*k-v) t
  let w0 := SeamJet.affine (1/2) (-d) t
  let mass := SeamJet.affine (1/2-ε) d t
  (w0.times C).minus (mass.times (((SeamJet.const τ).times A).plus ((SeamJet.const (1-τ)).times B))) |>.minus
    ((SeamJet.const ε).times R)

noncomputable def seamCombinedJet (q D M ε τ d k v t : ℝ) : SeamJet :=
  let g := seamGradientJet q ε τ d k v t
  (seamDefectJet q D τ d k v t).minus ((SeamJet.const M).times (g.times g))

theorem seamCombined_correct {q D M ε τ d k v t : ℝ}
    (hA : 0<1+((1-τ)*k)*t) (hB : 0<1+(-τ*k)*t) (hC : 0<1+v*t)
    (hR : 0<1+((1-2*τ)*k-v)*t) :
    SeamJet.Correct (seamCombinedJet q D M ε τ d k v) t := by
  have hE : SeamJet.Correct (seamDefectJet q D τ d k v) t := by
    have A := SeamJet.correct_affinePower (q:=q) hA
    have B := SeamJet.correct_affinePower (q:=q) hB
    have C := SeamJet.correct_affinePower (q:=q) hC
    have R := SeamJet.correct_affinePower (q:=q) hR
    exact (((R.add C).sub A).sub B).sub
      ((SeamJet.correct_affine 0 (D*d) t).mul
        ((C.sub ((SeamJet.correct_const τ t).mul A)).sub ((SeamJet.correct_const (1-τ) t).mul B)))
  have hG : SeamJet.Correct (seamGradientJet q ε τ d k v) t := by
    have A := SeamJet.correct_affinePower (q:=q-1) hA
    have B := SeamJet.correct_affinePower (q:=q-1) hB
    have C := SeamJet.correct_affinePower (q:=q-1) hC
    have R := SeamJet.correct_affinePower (q:=q-1) hR
    exact (((SeamJet.correct_affine (1/2) (-d) t).mul C).sub
      ((SeamJet.correct_affine (1/2-ε) d t).mul
        (((SeamJet.correct_const τ t).mul A).add ((SeamJet.correct_const (1-τ) t).mul B)))).sub
      ((SeamJet.correct_const ε t).mul R)
  exact hE.sub ((SeamJet.correct_const M t).mul (hG.mul hG))

theorem seamCombined_at_origin (q D M ε τ d k v : ℝ) :
    (seamCombinedJet q D M ε τ d k v 0).value=0 ∧
      (seamCombinedJet q D M ε τ d k v 0).first=0 := by
  constructor <;>
    simp only [seamCombinedJet,seamDefectJet,seamGradientJet,SeamJet.const,SeamJet.affinePower,
      SeamJet.affine,SeamJet.plus,SeamJet.minus,SeamJet.times,mul_zero,add_zero,Real.one_rpow] <;> ring

theorem seamCombined_curvature_origin (q D M τ d k v : ℝ) :
    (seamCombinedJet q D M 0 τ d k v 0).second =
      2*(q*(q-1)*(v^2-(1-2*τ)*v*k-τ*(1-τ)*k^2)-D*q*d*v-
        M*(-2*d+(q-1)/2*v)^2) := by
  simp only [seamCombinedJet,seamDefectJet,seamGradientJet,SeamJet.const,SeamJet.affinePower,
    SeamJet.affine,SeamJet.plus,SeamJet.minus,SeamJet.times,mul_zero,add_zero,Real.one_rpow]
  ring


end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

private noncomputable def seamSlopeScale (q θ : ℝ) : ℝ :=
  (q*(q-1)+q*(q-1)/(2*θ^2)+2)/((q-1)/2)

noncomputable def seamD (q θ : ℝ) : ℝ := 2*seamSlopeScale q θ/q
noncomputable def seamM (q θ : ℝ) : ℝ := (seamSlopeScale q θ)^2/4+1

theorem seamD_pos {q θ : ℝ} (hq : 1<q) (hθ : 0<θ) : 0<seamD q θ := by
  have hq0 := zero_lt_one.trans hq
  have hq1 := sub_pos.mpr hq
  unfold seamD seamSlopeScale
  positivity

theorem seamM_pos (q θ : ℝ) : 0<seamM q θ := by
  unfold seamM
  positivity

private theorem seam_young {θ v k : ℝ} (hθ : 0<θ) :
    |v| * |k|≤v^2/(2*θ^2)+θ^2*k^2/2 := by
  have H := sq_nonneg (|v|/θ-θ*|k|)
  have hId : (|v|/θ-θ*|k|)^2 = v^2/θ^2-2*(|v| * |k|)+θ^2*k^2 := by
    have hM : (|v|/θ)*(θ*|k|)=|v| * |k| := by field_simp [hθ.ne']
    calc
      _ = (|v|/θ)^2-2*((|v|/θ)*(θ*|k|))+(θ*|k|)^2 := by ring
      _ = _ := by rw [div_pow,mul_pow,sq_abs,sq_abs,hM]
  rw [hId] at H
  have hV : v^2/(2*θ^2)=(v^2/θ^2)/2 := by ring
  rw [hV]
  linarith only [H]

theorem seam_curvature_negative {q θ τ d k v : ℝ} (hq : 1<q) (hθ : 0<θ)
    (hτ : τ∈Icc θ (1-θ)) (hne : d≠0 ∨ k≠0 ∨ v≠0) :
    (seamCombinedJet q (seamD q θ) (seamM q θ) 0 τ d k v 0).second<0 := by
  let a := (q-1)/2
  let c := q*(q-1)
  let L := seamSlopeScale q θ
  let g := -2*d+a*v
  have ha : 0<a := by dsimp [a]; linarith only [hq]
  have hc : 0<c := mul_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  have hL : L*a=c+c/(2*θ^2)+2 := by
    unfold L seamSlopeScale
    change (c+c/(2*θ^2)+2)/a*a=_
    exact div_mul_cancel₀ _ ha.ne'
  have hD : seamD q θ*q=2*L := by
    unfold seamD
    exact div_mul_cancel₀ _ (zero_lt_one.trans hq).ne'
  have h1 : θ≤1-τ := by linarith only [hτ.2]
  have hz : |1-2*τ|≤1 := by
    apply abs_le.mpr
    constructor <;> linarith only [hθ,hτ.1,hτ.2]
  have hτs : θ^2≤τ*(1-τ) := by
    have HH := mul_le_mul hτ.1 h1 hθ.le (hθ.le.trans hτ.1)
    simpa only [pow_two] using HH
  have hcross : -(1-2*τ)*v*k≤v^2/(2*θ^2)+θ^2*k^2/2 := by
    calc
      _ ≤ |-(1-2*τ)*v*k| := le_abs_self _
      _ ≤ |v| * |k| := by
        rw [abs_mul,abs_mul,abs_neg]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (abs_nonneg v)) (abs_nonneg k)
      _ ≤ _ := seam_young hθ
  have hCore : c*(v^2-(1-2*τ)*v*k-τ*(1-τ)*k^2)≤
      (c+c/(2*θ^2))*v^2-(c*θ^2/2)*k^2 := by
    have H := mul_le_mul_of_nonneg_left hcross hc.le
    have J := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hτs (sq_nonneg k)) hc.le
    linear_combination H + J
  have hMix : L*g*v≤v^2+(L^2/4)*g^2 := by
    nlinarith only [sq_nonneg (v-L*g/2)]
  have hGD : seamD q θ*q*d*v=(L*a)*v^2-L*g*v := by
    rw [hD]
    dsimp [g]
    ring
  have hb : 0<v^2+(c*θ^2/2)*k^2+g^2 := by
    have hkC : 0<c*θ^2/2 := by positivity
    have hkP : 0≤(c*θ^2/2)*k^2 := by positivity
    rcases eq_or_ne v 0 with rfl | hv
    · rcases eq_or_ne k 0 with rfl | hk
      · have hd : d≠0 := by simpa using hne
        have hg : g≠0 := by simp [g,hd]
        have H := sq_pos_of_ne_zero hg
        norm_num
        exact H
      · have H := mul_pos hkC (sq_pos_of_ne_zero hk)
        nlinarith only [H,sq_nonneg g]
    · have H := sq_pos_of_ne_zero hv
      nlinarith only [H,hkP,sq_nonneg g]
  rw [seamCombined_curvature_origin,hGD,hL]
  change 2*(c*(v^2-(1-2*τ)*v*k-τ*(1-τ)*k^2)-
    ((c+c/(2*θ^2)+2)*v^2-L*g*v)-(L^2/4+1)*g^2)<0
  nlinarith only [hCore,hMix,hb]

private abbrev SeamSample := (ℝ × ℝ) × (ℝ × (Fin 3 → ℝ))

private noncomputable def seamJetSample (q D M : ℝ) (p : SeamSample) : SeamJet :=
  seamCombinedJet q D M p.1.1 p.2.1 (p.2.2 0) (p.2.2 1) (p.2.2 2) p.1.2

private theorem seamJet_continuous_at (q D M τ : ℝ) (y : Fin 3 → ℝ) :
    SeamJet.ContinuousAtJet (seamJetSample q D M) (((0,0),(τ,y)):SeamSample) := by
  let z : SeamSample := ((0,0),(τ,y))
  let e (p : SeamSample) := p.1.1
  let t (p : SeamSample) := p.1.2
  let u (p : SeamSample) := p.2.1
  let d (p : SeamSample) := p.2.2 0
  let k (p : SeamSample) := p.2.2 1
  let v (p : SeamSample) := p.2.2 2
  let a (p : SeamSample) := (1-u p)*k p
  let b (p : SeamSample) := -u p*k p
  let r (p : SeamSample) := (1-2*u p)*k p-v p
  have ht : ContinuousAt t z := by dsimp [t]; fun_prop
  have hu : ContinuousAt u z := by dsimp [u]; fun_prop
  have hA : ContinuousAt a z := by dsimp [a,u,k]; fun_prop
  have hB : ContinuousAt b z := by dsimp [b,u,k]; fun_prop
  have hC : ContinuousAt v z := by dsimp [v]; fun_prop
  have hR : ContinuousAt r z := by dsimp [r,u,k,v]; fun_prop
  have P (p : ℝ) (B : SeamSample → ℝ) (hB : ContinuousAt B z) :
      SeamJet.ContinuousAtJet (fun s => SeamJet.affinePower p (B s) (t s)) z :=
    SeamJet.cont_affinePower hB ht (by simp [t,z])
  have hM₀ := SeamJet.cont_const (show ContinuousAt (fun _ : SeamSample => M) z from continuousAt_const)
  have hε := SeamJet.cont_const (show ContinuousAt e z by dsimp [e]; fun_prop)
  have hτ := SeamJet.cont_const hu
  have hτ' := SeamJet.cont_const
    ((show ContinuousAt (fun _ : SeamSample => (1:ℝ)) z from continuousAt_const).sub hu)
  have hD : SeamJet.ContinuousAtJet (fun s => seamDefectJet q D (u s) (d s) (k s) (v s) (t s)) z := by
    have hW := SeamJet.cont_affine (show ContinuousAt (fun _ : SeamSample => (0:ℝ)) z from continuousAt_const)
      (show ContinuousAt (fun p => D*d p) z by dsimp [d]; fun_prop) ht
    exact ((((P q r hR).add (P q v hC)).sub (P q a hA)).sub (P q b hB)).sub
      (hW.mul (((P q v hC).sub (hτ.mul (P q a hA))).sub (hτ'.mul (P q b hB))))
  have hG : SeamJet.ContinuousAtJet (fun s => seamGradientJet q (e s) (u s) (d s) (k s) (v s) (t s)) z := by
    have hW := SeamJet.cont_affine (show ContinuousAt (fun _ : SeamSample => (1/2:ℝ)) z from continuousAt_const)
      (show ContinuousAt (fun p => -d p) z by dsimp [d]; fun_prop) ht
    have hMass := SeamJet.cont_affine (show ContinuousAt (fun p => 1/2-e p) z by dsimp [e]; fun_prop)
      (show ContinuousAt d z by dsimp [d]; fun_prop) ht
    exact ((hW.mul (P (q-1) v hC)).sub
      (hMass.mul ((hτ.mul (P (q-1) a hA)).add (hτ'.mul (P (q-1) b hB))))).sub
      (hε.mul (P (q-1) r hR))
  exact hD.sub (hM₀.mul (hG.mul hG))

private theorem halfNormalized_ne_zero {y : Fin 3 → ℝ} (hy : y∈halfNormalized) : y≠0 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy.2
  intro eq
  change y i=1 at hi
  rw [eq] at hi
  norm_num at hi

theorem seam_jet_second_near_zero {q θ : ℝ} (hq : 1<q) (hθ : 0<θ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/8 ∧ ∀ ε t τ : ℝ, |ε|≤δ → |t|≤δ → τ∈Icc θ (1-θ) →
      ∀ y∈halfNormalized,
        (seamCombinedJet q (seamD q θ) (seamM q θ) ε τ (y 0) (y 1) (y 2) t).second<0 := by
  let J := seamJetSample q (seamD q θ) (seamM q θ)
  let K : Set SeamSample := (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1) ×ˢ (Icc θ (1-θ) ×ˢ halfNormalized)
  let Good : Set SeamSample := interior {p | (J p).second<0}
  let bad := K∩Goodᶜ
  let distance (p : SeamSample) := max |p.1.1| |p.1.2|
  have hCompact : IsCompact bad := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod halfNormalized_compact)).inter_right isOpen_interior.isClosed_compl
  have hCont : Continuous distance := by dsimp [distance]; fun_prop
  have hPos (p : SeamSample) (hp : p∈bad) : 0<distance p := by
    have hpLeft := hp.1
    rcases p with ⟨⟨ε,t⟩,⟨τ,y⟩⟩
    have hτ : τ∈Icc θ (1-θ) := hpLeft.2.1
    have hy : y∈halfNormalized := hpLeft.2.2
    by_contra! hh
    change max |ε| |t|≤0 at hh
    obtain ⟨hε,ht⟩ := max_le_iff.mp hh
    have hε₀ := abs_eq_zero.mp (le_antisymm hε (abs_nonneg ε))
    have ht₀ := abs_eq_zero.mp (le_antisymm ht (abs_nonneg t))
    subst ε
    subst t
    have hN : y 0≠0 ∨ y 1≠0 ∨ y 2≠0 := by
      by_contra! hn
      apply halfNormalized_ne_zero hy
      funext i
      fin_cases i
      · exact hn.1
      · exact hn.2.1
      · exact hn.2.2
    have hOrigin := seam_curvature_negative hq hθ hτ hN
    have hC := (seamJet_continuous_at q (seamD q θ) (seamM q θ) τ y).2.2
    have he : ∀ᶠ p : SeamSample in 𝓝 ((0,0),(τ,y)), (J p).second<0 :=
      hC.eventually_lt continuousAt_const hOrigin
    exact hp.2 (mem_interior_iff_mem_nhds.mpr he)
  obtain ⟨r,hr,hMin⟩ := hCompact.exists_forall_le' hCont.continuousOn hPos
  let δ := min (1/8:ℝ) (r/2)
  have hδ₀ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ≤1/8 := min_le_left _ _
  refine ⟨δ,hδ₀,hδ₁,?_⟩
  intro ε t τ hε ht hτ y hy
  let p : SeamSample := ((ε,t),(τ,y))
  have hp : p∈K := by
    refine ⟨⟨abs_le.mp (hε.trans (hδ₁.trans (by norm_num))),
      abs_le.mp (ht.trans (hδ₁.trans (by norm_num)))⟩,hτ,hy⟩
  have hG : p∈Good := by
    by_contra hn
    have hh := hMin p ⟨hp,hn⟩
    change r≤max |ε| |t| at hh
    have hb : max |ε| |t|≤δ := max_le hε ht
    have hd : δ≤r/2 := min_le_right _ _
    linarith only [hh,hb,hd,hr]
  have hh : p∈{p | (J p).second<0} := interior_subset hG
  exact hh

private theorem seam_scale_value (q D M ε τ ρ d k v : ℝ) :
    (seamCombinedJet q D M ε τ (ρ*d) (ρ*k) (ρ*v) 1).value=
      (seamCombinedJet q D M ε τ d k v ρ).value := by
  simp only [seamCombinedJet,seamDefectJet,seamGradientJet,SeamJet.const,SeamJet.affinePower,
    SeamJet.affine,SeamJet.plus,SeamJet.minus,SeamJet.times,mul_one,zero_add]
  ring_nf

theorem seam_defect_control_near_diagonal {q θ : ℝ} (hq : 1<q) (hθ : 0<θ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/8 ∧ ∀ ε τ d k v : ℝ, |ε|≤δ → τ∈Icc θ (1-θ) →
      |d|≤δ → |k|≤δ → |v|≤δ →
      (seamDefectJet q (seamD q θ) τ d k v 1).value≤
        seamM q θ*(seamGradientJet q ε τ d k v 1).value^2 := by
  obtain ⟨δ,hδ,hδ₁,H⟩ := seam_jet_second_near_zero hq hθ
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro ε τ d k v hε hτ hd hk hv
  let y : Fin 3 → ℝ := ![d,k,v]
  let D := seamD q θ
  let M := seamM q θ
  by_cases hy : y=0
  · have ed : d=0 := congrFun hy 0
    have ek : k=0 := congrFun hy 1
    have ev : v=0 := congrFun hy 2
    subst d
    subst k
    subst v
    have hE : (seamDefectJet q D τ 0 0 0 1).value=0 := by
      simp [seamDefectJet,SeamJet.const,SeamJet.affinePower,SeamJet.affine,SeamJet.plus,
        SeamJet.minus,SeamJet.times,Real.one_rpow]
    rw [hE]
    exact mul_nonneg (seamM_pos q θ).le (sq_nonneg _)
  obtain ⟨ρ,i,x,z,hx,hz,he⟩ := ray_normalize y hy
  let Y := rayPoint i x z
  have hYi : Y i=1 := by fin_cases i <;> rfl
  have hY : Y∈halfNormalized := by
    have hB := rayPoint_mem_same_interval (main:=i) (by norm_num : (-1:ℝ)≤1) le_rfl (abs_le.mp hx) (abs_le.mp hz)
    exact ⟨⟨fun j => (hB j).1,fun j => (hB j).2⟩,mem_iUnion.mpr ⟨i,hYi⟩⟩
  have hyBound (j : Fin 3) : |y j|≤δ := by
    fin_cases j
    · exact hd
    · exact hk
    · exact hv
  have hYBound (j : Fin 3) : |Y j|≤1 := abs_le.mpr ⟨hY.1.1 j,hY.1.2 j⟩
  have HY (j : Fin 3) : y j=ρ*Y j := congrFun he j
  have hρ : |ρ|≤δ := by simpa only [HY i,hYi,mul_one] using hyBound i
  have hτ₀ : 0≤τ := hθ.le.trans hτ.1
  have hτ₁ : τ≤1 := by linarith only [hτ.2,hθ]
  have hτ₂ : |1-2*τ|≤1 := abs_le.mpr ⟨by linarith only [hτ₁],by linarith only [hτ₀]⟩
  have hbA : |(1-τ)*Y 1|≤2 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hτ₁)]
    have H := mul_le_mul_of_nonneg_left (hYBound 1) (sub_nonneg.mpr hτ₁)
    linarith only [H,hτ₀]
  have hbB : |-τ*Y 1|≤2 := by
    rw [abs_mul,abs_neg,abs_of_nonneg hτ₀]
    have H := mul_le_mul_of_nonneg_left (hYBound 1) hτ₀
    linarith only [H,hτ₁]
  have hbC : |Y 2|≤2 := (hYBound 2).trans (by norm_num)
  have hbR : |(1-2*τ)*Y 1-Y 2|≤2 := by
    have hh := mul_le_mul hτ₂ (hYBound 1) (abs_nonneg _) zero_le_one
    rw [←abs_mul,one_mul] at hh
    linarith only [(abs_sub_le _ _ _ :
      |(1-2*τ)*Y 1-Y 2|≤|(1-2*τ)*Y 1-0|+|0-Y 2|),hh,hYBound 2,
      show |(1-2*τ)*Y 1-0|=|(1-2*τ)*Y 1| by simp,show |0-Y 2|=|Y 2| by simp]
  have hSize (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : |ρ*t|≤δ := by
    rw [abs_mul,abs_of_nonneg ht.1]
    exact mul_le_of_le_one_right (abs_nonneg _) ht.2 |>.trans hρ
  have hArg (b s : ℝ) (hb : |b|≤2) (hs : |s|≤δ) : 0<1+b*s := by
    have H := mul_le_mul hb (hs.trans hδ₁) (abs_nonneg _) (by norm_num : (0:ℝ)≤2)
    rw [←abs_mul] at H
    linarith only [(abs_le.mp H).1]
  let J := seamCombinedJet q D M ε τ (Y 0) (Y 1) (Y 2)
  let f (s : ℝ) := -(J (ρ*s)).value
  let df (s : ℝ) := -ρ*(J (ρ*s)).first
  let ddf (s : ℝ) := -(ρ^2)*(J (ρ*s)).second
  have hJ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : SeamJet.Correct J (ρ*t) :=
    seamCombined_correct (hArg _ _ hbA (hSize t ht)) (hArg _ _ hbB (hSize t ht))
      (hArg _ _ hbC (hSize t ht)) (hArg _ _ hbR (hSize t ht))
  have hDer (t : ℝ) : HasDerivAt (fun s => ρ*s) ρ t := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul ρ
  have h₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt f (df t) t := by
    convert (((hJ t ht).1.comp t (hDer t)).neg) using 1 <;> first | rfl | simp [df]; ring
  have h₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt df (ddf t) t := by
    convert (((hJ t ht).2.comp t (hDer t)).const_mul (-ρ)) using 1 <;> first | rfl | simp [ddf]; ring
  have h₃ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : 0≤ddf t := by
    have hC := H ε (ρ*t) τ hε (hSize t ht) hτ Y hY
    have hh := mul_nonneg (sq_nonneg ρ) (neg_nonneg.mpr hC.le)
    simpa only [ddf,J,mul_neg,neg_mul] using hh
  have h0 := seamCombined_at_origin q D M ε τ (Y 0) (Y 1) (Y 2)
  have hF := taylor_lower_of_derivatives h₁ h₂ h₃
  have hNeg : (J ρ).value≤0 := by
    simpa only [f,df,J,mul_zero,h0.1,h0.2,neg_zero,add_zero,zero_div,mul_one,neg_nonneg] using hF
  have hScale := seam_scale_value q D M ε τ ρ (Y 0) (Y 1) (Y 2)
  rw [←HY 0,←HY 1,←HY 2] at hScale
  have hZ : (seamCombinedJet q D M ε τ d k v 1).value≤0 := hScale.trans_le hNeg
  simpa only [seamCombinedJet,SeamJet.minus,SeamJet.times,SeamJet.const,←pow_two,sub_nonpos] using hZ


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

noncomputable def seamWeights (ε τ d : ℝ) : Fin 4 → ℝ :=
  ![1/2-d,(1/2+d-ε)*(1-τ),(1/2+d-ε)*τ,ε]

noncomputable def seamCoefficients (D ε τ d : ℝ) : Fin 3 → ℝ :=
  let w := seamWeights ε τ d
  ![w 2+ε-ε*(D*d)*τ,w 1+ε-ε*(D*d)*(1-τ),w 0-ε+ε*(D*d)]

def seamArguments (x : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![x 2,-x 1,-x 0,x 2-x 0-x 1]

noncomputable def seamGrad (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i,w i*signedMoment q (seamArguments x i)

noncomputable def seamDefect (q D τ d : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  moment q (x 2-x 0-x 1)+moment q (x 2)-moment q (x 0)-moment q (x 1)-
    D*d*(moment q (x 2)-τ*moment q (x 0)-(1-τ)*moment q (x 1))

noncomputable def shiftedMoment (q : ℝ) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) : ℝ :=
  ∑ i,w i*moment q (seamArguments x i-s)

theorem seamWeights_sum (ε τ d : ℝ) : (∑ i,seamWeights ε τ d i)=1 := by
  rw [Fin.sum_univ_four]
  change 1/2-d+(1/2+d-ε)*(1-τ)+(1/2+d-ε)*τ+ε=1
  ring

theorem seamWeights_nonneg {ε τ d : ℝ} (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) :
    ∀ i,0≤seamWeights ε τ d i := by
  have hm : 0≤1/2+d-ε := by linarith only [hd,hε₁]
  intro i
  fin_cases i
  · change 0≤1/2-d
    linarith only [hd₁]
  · exact mul_nonneg hm (sub_nonneg.mpr hτ₁)
  · exact mul_nonneg hm hτ
  · exact hε

theorem seamCoefficients_sum (D ε τ d : ℝ) : (∑ i,seamCoefficients D ε τ d i)=1 := by
  rw [Fin.sum_univ_three]
  change (1/2+d-ε)*τ+ε-ε*(D*d)*τ+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))+(1/2-d-ε+ε*(D*d))=1
  ring

theorem seamCoefficients_nonneg {D ε τ d : ℝ} (hD : 0≤D) (hε : 0≤ε) (hε₁ : ε≤1/8)
    (hτ : 0≤τ) (hτ₁ : τ≤1) (hd : 0≤d) (hd₁ : d≤1/8) (hc : D*d≤1) :
    ∀ i,0≤seamCoefficients D ε τ d i := by
  have hw := seamWeights_nonneg hε hε₁ hτ hτ₁ hd hd₁
  have hκ : 0≤D*d := mul_nonneg hD hd
  have h0 : ε*(D*d)≤ε := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc hε
  have h1 : ε*(D*d)*τ≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) hτ₁ |>.trans h0
  have h2 : ε*(D*d)*(1-τ)≤ε := mul_le_of_le_one_right (mul_nonneg hε hκ) (by linarith only [hτ]) |>.trans h0
  have h3 : 0≤ε*(D*d) := mul_nonneg hε hκ
  intro i
  fin_cases i
  · change 0≤seamWeights ε τ d 2+ε-ε*(D*d)*τ
    linarith only [hw 2,h1]
  · change 0≤seamWeights ε τ d 1+ε-ε*(D*d)*(1-τ)
    linarith only [hw 1,h2]
  · change 0≤1/2-d-ε+ε*(D*d)
    linarith only [hd₁,hε₁,h3]

theorem seam_shiftedMoment_identity {q : ℝ} (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) (s : ℝ) :
    (∑ i,w i*moment q ((signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2)) =
      shiftedMoment q w x s := by
  have he (i : Fin 4) :
      (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2+2*s))/2=seamArguments x i-s := by
    fin_cases i
    · change (x 0+x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-s
      ring
    · change (x 0-x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 1-s
      ring
    · change (-x 0+x 1-x 2-(x 0+x 1-x 2+2*s))/2= -x 0-s
      ring
    · change (-x 0-x 1+x 2-(x 0+x 1-x 2+2*s))/2=x 2-x 0-x 1-s
      ring
  simp_rw [he,shiftedMoment]

theorem seam_unshifted_defect (q D ε τ d : ℝ) (x : Fin 3 → ℝ) :
    shiftedMoment q (seamWeights ε τ d) x 0 -
      (∑ i,seamCoefficients D ε τ d i*moment q (x i))=ε*seamDefect q D τ d x := by
  rw [shiftedMoment,Fin.sum_univ_four,Fin.sum_univ_three]
  simp only [sub_zero]
  change (1/2-d)*moment q (x 2)+(1/2+d-ε)*(1-τ)*moment q (-x 1)+
    (1/2+d-ε)*τ*moment q (-x 0)+ε*moment q (x 2-x 0-x 1)-
    (((1/2+d-ε)*τ+ε-ε*(D*d)*τ)*moment q (x 0)+
    ((1/2+d-ε)*(1-τ)+ε-ε*(D*d)*(1-τ))*moment q (x 1)+
    (1/2-d-ε+ε*(D*d))*moment q (x 2))=_
  simp only [moment_even,seamDefect]
  ring

theorem shiftedMoment_derivative {q : ℝ} (hq : 1<q) (w : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    HasDerivAt (shiftedMoment q w x) (-(q*seamGrad q w x)) 0 := by
  have H := hasDerivAt_momentRayValue hq w (seamArguments x) (fun _ => (-1:ℝ)) 0
  unfold momentRayValue momentRaySlope at H
  convert H using 1
  · funext s
    simp [shiftedMoment,sub_eq_add_neg]
  · simp only [zero_mul,add_zero,mul_neg,mul_one,Finset.sum_neg_distrib,neg_inj,seamGrad,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

noncomputable def seamShiftScale (q : ℝ) : ℝ := (q-1)*(1/4:ℝ)^(q-2)

theorem seamShiftScale_pos {q : ℝ} (hq : 1<q) : 0<seamShiftScale q :=
  mul_pos (sub_pos.mpr hq) (Real.rpow_pos_of_pos (by norm_num) _)

theorem seam_shift_smooth {q : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (w : Fin 4 → ℝ) (hw : ∀ i,0≤w i) (hsum : ∑ i,w i=1)
    (x : Fin 3 → ℝ) (hSep : ∀ i,1/2≤|seamArguments x i|)
    (hg : |seamGrad q w x|≤seamShiftScale q/4) :
    ∃ s,shiftedMoment q w x s≤shiftedMoment q w x 0-
      (q/(2*seamShiftScale q))*seamGrad q w x^2 := by
  let C := seamShiftScale q
  let g := seamGrad q w x
  let s := g/C
  have hC : 0<C := seamShiftScale_pos hq
  have hs : |s|≤1/4 := by
    unfold s
    rw [abs_div,abs_of_pos hC,div_le_iff₀ hC]
    rw [show (1/4:ℝ)*C=C/4 by ring]
    exact hg
  have hRow (i : Fin 4) :
      moment q (seamArguments x i-s)≤moment q (seamArguments x i)-
      q*signedMoment q (seamArguments x i)*s+(q*C/2)*s^2 := by
    have h : (1/4≤seamArguments x i ∧ 1/4≤seamArguments x i+(-s)) ∨
        (seamArguments x i≤ -(1/4:ℝ) ∧ seamArguments x i+(-s)≤ -(1/4:ℝ)) := by
      rcases le_total 0 (seamArguments x i) with hh | hh
      · have hm := hSep i
        rw [abs_of_nonneg hh] at hm
        exact Or.inl ⟨by linarith only [hm],by linarith only [hm,(abs_le.mp hs).2]⟩
      · have hm := hSep i
        rw [abs_of_nonpos hh] at hm
        exact Or.inr ⟨by linarith only [hm],by linarith only [hm,(abs_le.mp hs).1]⟩
    have H := moment_taylor_upper_smooth hq hq₂ (by norm_num : (0:ℝ)<1/4) h
    calc
      _ = moment q (seamArguments x i+(-s)) := by rw [sub_eq_add_neg]
      _ ≤ _ := H
      _ = _ := by
        rw [show (-s)^2=s^2 by ring]
        dsimp [C,seamShiftScale]
        ring
  have H := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (hRow i) (hw i))
  have hId (i : Fin 4) :
      w i*(moment q (seamArguments x i)-q*signedMoment q (seamArguments x i)*s+(q*C/2)*s^2)=
        w i*moment q (seamArguments x i)-(q*s)*(w i*signedMoment q (seamArguments x i))+
          ((q*C/2)*s^2)*w i := by ring
  simp_rw [hId,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hsum,mul_one] at H
  have he : -(q*s)*g+(q*C/2)*s^2= -(q/(2*C))*g^2 := by
    unfold s
    field_simp [hC.ne']
    ring
  refine ⟨s,?_⟩
  have hbase : shiftedMoment q w x 0=(∑ i,w i*moment q (seamArguments x i)) := by simp [shiftedMoment]
  rw [hbase]
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-(q/(2*C))*g^2
  change shiftedMoment q w x s≤(∑ i,w i*moment q (seamArguments x i))-(q*s)*g+(q*C/2)*s^2 at H
  linarith only [H,he]

theorem seam_budget_of_shift {q D ε τ d : ℝ} {x : Fin 3 → ℝ} {s : ℝ}
    (h : shiftedMoment q (seamWeights ε τ d) x s≤
      ∑ i,seamCoefficients D ε τ d i*moment q (x i)) :
    RayBudget q (seamWeights ε τ d) (seamCoefficients D ε τ d) x (x 0+x 1-x 2+2*s) := by
  unfold RayBudget
  rw [seam_shiftedMoment_identity]
  exact h

theorem seam_budget_of_defect_control {q D M ε τ d : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hε : 0≤ε) (hW : ∀ i,0≤seamWeights ε τ d i)
    (hSmall : ε*M≤q/(2*seamShiftScale q)) (x : Fin 3 → ℝ)
    (hSep : ∀ i,1/2≤|seamArguments x i|)
    (hg : |seamGrad q (seamWeights ε τ d) x|≤seamShiftScale q/4)
    (hE : seamDefect q D τ d x≤M*seamGrad q (seamWeights ε τ d) x^2) :
    ∃ h,RayBudget q (seamWeights ε τ d) (seamCoefficients D ε τ d) x h := by
  let w := seamWeights ε τ d
  let g := seamGrad q w x
  obtain ⟨s,hs⟩ := seam_shift_smooth hq hq₂ w hW (seamWeights_sum ε τ d) x hSep hg
  have h0 := seam_unshifted_defect q D ε τ d x
  have h1 := mul_le_mul_of_nonneg_left hE hε
  have h2 := mul_le_mul_of_nonneg_right hSmall (sq_nonneg g)
  change ε*seamDefect q D τ d x≤ε*(M*g^2) at h1
  change shiftedMoment q w x 0-(∑ i,seamCoefficients D ε τ d i*moment q (x i))=
    ε*seamDefect q D τ d x at h0
  have hu : ε*(M*g^2)=(ε*M)*g^2 := by ring
  rw [hu] at h1
  exact ⟨x 0+x 1-x 2+2*s,seam_budget_of_shift (by linarith only [hs,h0,h1,h2])⟩


end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev SeamQuery := (ℝ × ℝ) × (ℝ × (Fin 3 → ℝ))

def seamRegular (q θ : ℝ) (p : SeamQuery) : Prop :=
  0≤p.1.1 → 0≤p.1.2 → p.2.1∈Icc θ (1-θ) →
    ∃ h, RayBudget q (seamWeights p.1.1 p.2.1 p.1.2)
      (seamCoefficients (seamD q θ) p.1.1 p.2.1 p.1.2) p.2.2 h

theorem seamSigned_as_max {q : ℝ} (hq : 1<q) (x : ℝ) :
    signedMoment q x=(max 0 x)^(q-1)-(max 0 (-x))^(q-1) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [signedMoment,if_pos hx,max_eq_right hx,max_eq_left (neg_nonpos.mpr hx),Real.zero_rpow (sub_ne_zero.mpr hq.ne'),sub_zero]
  · rw [signedMoment,if_neg (not_le.mpr hx),max_eq_left hx.le,max_eq_right (neg_nonneg.mpr hx.le),
      Real.zero_rpow (sub_ne_zero.mpr hq.ne'),zero_sub]

theorem seamSigned_continuous {q : ℝ} (hq : 1<q) : Continuous (signedMoment q) := by
  rw [show signedMoment q = (fun x => (max 0 x)^(q-1)-(max 0 (-x))^(q-1)) from
    funext (seamSigned_as_max hq)]
  exact (((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).comp (continuous_const.max continuous_id))).sub
    ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).comp (continuous_const.max continuous_id.neg))

theorem seamMoment_continuous {q : ℝ} (hq : 1<q) : Continuous (moment q) :=
  (Real.continuous_rpow_const (zero_lt_one.trans hq).le).comp continuous_abs

private def seamDiagonalRay (τ k v : ℝ) : Fin 3 → ℝ := ![1+(1-τ)*k,1-τ*k,1+v]

private theorem seamDiagonal_arguments (τ k v : ℝ) :
    seamArguments (seamDiagonalRay τ k v) = ![1+v,-(1-τ*k),-(1+(1-τ)*k),-(1+((1-2*τ)*k-v))] := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change (1+v)-(1+(1-τ)*k)-(1-τ*k)= -(1+((1-2*τ)*k-v))
    ring

private theorem seamDiagonal_defectJet {q D τ d k v : ℝ}
    (hA : 0≤1+(1-τ)*k) (hB : 0≤1-τ*k) (hC : 0≤1+v) (hR : 0≤1+((1-2*τ)*k-v)) :
    seamDefect q D τ d (seamDiagonalRay τ k v)=(seamDefectJet q D τ d k v 1).value := by
  have h : (1+v)-(1+(1-τ)*k)-(1-τ*k)= -(1+((1-2*τ)*k-v)) := by ring
  unfold seamDefect
  change moment q ((1+v)-(1+(1-τ)*k)-(1-τ*k))+moment q (1+v)-
    moment q (1+(1-τ)*k)-moment q (1-τ*k)-
    D*d*(moment q (1+v)-τ*moment q (1+(1-τ)*k)-(1-τ)*moment q (1-τ*k))=_
  rw [h,moment_even]
  simp only [moment,abs_of_nonneg hA,abs_of_nonneg hB,abs_of_nonneg hC,abs_of_nonneg hR]
  simp only [
    seamDefectJet,SeamJet.affinePower,SeamJet.affine,SeamJet.const,SeamJet.plus,SeamJet.minus,
    SeamJet.times,mul_one,zero_add,neg_mul,sub_eq_add_neg]

private theorem seamDiagonal_gradientJet {q ε τ d k v : ℝ}
    (hA : 0<1+(1-τ)*k) (hB : 0<1-τ*k) (hC : 0<1+v) (hR : 0<1+((1-2*τ)*k-v)) :
    seamGrad q (seamWeights ε τ d) (seamDiagonalRay τ k v)=(seamGradientJet q ε τ d k v 1).value := by
  rw [seamGrad,seamDiagonal_arguments,Fin.sum_univ_four]
  change (1/2-d)*signedMoment q (1+v)+(1/2+d-ε)*(1-τ)*signedMoment q (-(1-τ*k))+
    (1/2+d-ε)*τ*signedMoment q (-(1+(1-τ)*k))+
    ε*signedMoment q (-(1+((1-2*τ)*k-v)))=_
  have hn (a : ℝ) (ha : 0<a) : signedMoment q (-a)= -(a^(q-1)) := by
    rw [signedMoment,if_neg (not_le.mpr (neg_neg_of_pos ha)),neg_neg]
  simp only [hn _ hA,hn _ hB,hn _ hR]
  rw [signedMoment,if_pos hC.le]
  simp only [seamGradientJet,SeamJet.affinePower,SeamJet.affine,SeamJet.const,SeamJet.plus,
    SeamJet.minus,SeamJet.times,mul_one,neg_mul,sub_eq_add_neg]
  ring

theorem seam_diagonal_eventually {q θ τ : ℝ} (hq : 1<q) (hq₂ : q≤2) (hθ : 0<θ)
    (hτ : τ∈Icc θ (1-θ)) :
    ∀ᶠ p : SeamQuery in 𝓝 ((0,0),(τ,fun _ => 1)), seamRegular q θ p := by
  obtain ⟨δ,hδ,hδ₁,hJet⟩ := seam_defect_control_near_diagonal hq hθ
  let z : SeamQuery := ((0,0),(τ,fun _ => 1))
  let e (p : SeamQuery) := p.1.1
  let d (p : SeamQuery) := p.1.2
  let u (p : SeamQuery) := p.2.1
  let x (p : SeamQuery) := p.2.2
  let m (p : SeamQuery) := u p*(x p 0)+(1-u p)*(x p 1)
  let y (p : SeamQuery) (i : Fin 3) := x p i/m p
  let k (p : SeamQuery) := y p 0-y p 1
  let v (p : SeamQuery) := y p 2-1
  let W (p : SeamQuery) := seamWeights (e p) (u p) (d p)
  let G (p : SeamQuery) := seamGrad q (W p) (y p)
  let C := seamShiftScale q
  let M := seamM q θ
  let D := seamD q θ
  have hC : 0<C := seamShiftScale_pos hq
  have hq₀ := zero_lt_one.trans hq
  have hm₀ : m z=1 := by simp [m,u,x,z]
  have hy₀ (i : Fin 3) : y z i=1 := by simp [y,x,z,hm₀]
  have hs₀ (i : Fin 4) : seamArguments (y z) i=(if i=0 then 1 else -1) := by
    have e : y z=(fun _ => (1:ℝ)) := funext hy₀
    rw [e]
    fin_cases i <;> norm_num [seamArguments,Matrix.cons_val_two,Matrix.cons_val_three]
  have hG₀ : G z=0 := by
    unfold G seamGrad
    rw [Fin.sum_univ_four]
    simp only [hs₀,if_pos rfl,if_neg (by decide : (1 : Fin 4) ≠ 0),
      if_neg (by decide : (2 : Fin 4) ≠ 0),if_neg (by decide : (3 : Fin 4) ≠ 0)]
    change (1/2-0)*signedMoment q 1+(1/2+0-0)*(1-τ)*signedMoment q (-1)+
      (1/2+0-0)*τ*signedMoment q (-1)+0*signedMoment q (-1)=0
    simp only [seamSigned_as_max hq]
    norm_num [Real.one_rpow,Real.zero_rpow (sub_ne_zero.mpr hq.ne')]
    ring
  have hc (a : ℝ) : ContinuousAt (fun _ : SeamQuery => a) z := continuousAt_const
  have heC : ContinuousAt e z := by dsimp [e]; fun_prop
  have hdC : ContinuousAt d z := by dsimp [d]; fun_prop
  have hmC : ContinuousAt m z := by dsimp [m,u,x]; fun_prop
  have hyC (i : Fin 3) : ContinuousAt (fun p => y p i) z :=
    (show ContinuousAt (fun p => x p i) z by dsimp [x]; fun_prop).div hmC (by rw [hm₀]; norm_num)
  have hrow (i : Fin 4) : ContinuousAt (fun p => seamArguments (y p) i) z := by
    fin_cases i
    · exact hyC 2
    · exact (hyC 1).neg
    · exact (hyC 0).neg
    · exact ((hyC 2).sub (hyC 0)).sub (hyC 1)
  have hWC (i : Fin 4) : ContinuousAt (fun p => W p i) z := by
    fin_cases i
    · change ContinuousAt (fun p => 1/2-d p) z
      exact (hc _).sub hdC
    · change ContinuousAt (fun p => (1/2+d p-e p)*(1-u p)) z
      dsimp [d,e,u]
      fun_prop
    · change ContinuousAt (fun p => (1/2+d p-e p)*u p) z
      dsimp [d,e,u]
      fun_prop
    · exact heC
  have hGC : ContinuousAt G z := by
    unfold G seamGrad
    simp only [Fin.sum_univ_four]
    have h (i : Fin 4) : ContinuousAt (fun p => W p i * signedMoment q (seamArguments (y p) i)) z :=
      (hWC i).mul ((seamSigned_continuous hq).continuousAt.comp (hrow i))
    exact (((h 0).add (h 1)).add (h 2)).add (h 3)
  have hmm := (hc 0).eventually_lt hmC (by rw [hm₀]; norm_num)
  have hhE := heC.abs.eventually_lt (hc δ) (by simpa [e,z] using hδ)
  have hhD := hdC.abs.eventually_lt (hc δ) (by simpa [d,z] using hδ)
  have hK := ((hyC 0).sub (hyC 1)).abs.eventually_lt (hc δ) (by simpa [hy₀] using hδ)
  have hV := ((hyC 2).sub (hc 1)).abs.eventually_lt (hc δ) (by simpa [hy₀] using hδ)
  have hhG := hGC.abs.eventually_lt (hc (C/4)) (by rw [abs_eq_zero.mpr hG₀]; positivity)
  have hSmall := (heC.mul (hc M)).eventually_lt (hc (q/(2*C))) (by
    change 0*M < q/(2*C)
    rw [zero_mul]
    positivity)
  have hP := (hc (1/2)).eventually_lt (hrow 0) (by rw [hs₀]; norm_num)
  have hB := (hrow 1).eventually_lt (hc (-1/2)) (by rw [hs₀]; norm_num)
  have hA := (hrow 2).eventually_lt (hc (-1/2)) (by rw [hs₀,if_neg (by decide : (2 : Fin 4) ≠ 0)]; norm_num)
  have hR := (hrow 3).eventually_lt (hc (-1/2)) (by rw [hs₀,if_neg (by decide : (3 : Fin 4) ≠ 0)]; norm_num)
  change ∀ᶠ p : SeamQuery in 𝓝 z, _
  filter_upwards [hmm,hhE,hhD,hK,hV,hhG,hSmall,hP,hB,hA,hR] with p
    hm hE hD hkk hvv hg hSmall hp hbb haa hrr
  intro he₀ hd₀ ht
  have hScale (i : Fin 3) : x p i=m p*y p i := (mul_div_cancel₀ _ hm.ne').symm
  have hMean : (u p)*(y p 0)+(1-u p)*(y p 1)=1 := by
    unfold y
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_self hm.ne'
  have hyEq : y p=seamDiagonalRay (u p) (k p) (v p) := by
    funext i
    fin_cases i
    · change y p 0=1+(1-u p)*(y p 0-y p 1)
      linear_combination hMean
    · change y p 1=1-u p*(y p 0-y p 1)
      linear_combination hMean
    · change y p 2=1+(y p 2-1)
      ring
  have H := hJet (e p) (u p) (d p) (k p) (v p) hE.le ht hD.le hkk.le hvv.le
  have hRpos : 0<1+((1-2*u p)*k p-v p) := by
    rw [hyEq,seamDiagonal_arguments] at hrr
    change -(1+((1-2*u p)*k p-v p))< -1/2 at hrr
    linarith only [hrr]
  have hApos : 0<1+(1-u p)*k p := by
    rw [hyEq,seamDiagonal_arguments] at haa
    change -(1+(1-u p)*k p)< -1/2 at haa
    linarith only [haa]
  have hBpos : 0<1-u p*k p := by
    rw [hyEq,seamDiagonal_arguments] at hbb
    change -(1-u p*k p)< -1/2 at hbb
    linarith only [hbb]
  have hCpos : 0<1+v p := by
    rw [hyEq,seamDiagonal_arguments] at hp
    change 1/2<1+v p at hp
    linarith only [hp]
  have hControl : seamDefect q D (u p) (d p) (y p)≤M*G p^2 := by
    unfold G W
    rw [hyEq,seamDiagonal_defectJet hApos.le hBpos.le hCpos.le hRpos.le,
      seamDiagonal_gradientJet hApos hBpos hCpos hRpos]
    exact H
  have ht₀ := hθ.le.trans ht.1
  have ht₁ : u p≤1 := by
    have hu : u p≤1-θ := ht.2
    linarith only [hu,hθ]
  have hw := seamWeights_nonneg he₀ ((le_abs_self _).trans (hE.le.trans hδ₁)) ht₀ ht₁ hd₀
    ((le_abs_self _).trans (hD.le.trans hδ₁))
  have hSep (i : Fin 4) : 1/2≤|seamArguments (y p) i| := by
    fin_cases i
    · exact hp.le.trans (le_abs_self _)
    · exact (show 1/2≤ -seamArguments (y p) 1 by linarith only [hbb]).trans (neg_le_abs _)
    · exact (show 1/2≤ -seamArguments (y p) 2 by linarith only [haa]).trans (neg_le_abs _)
    · exact (show 1/2≤ -seamArguments (y p) 3 by linarith only [hrr]).trans (neg_le_abs _)
  obtain ⟨s,hs⟩ := seam_budget_of_defect_control hq hq₂ he₀ hw hSmall.le (y p) hSep hg.le hControl
  have hX : x p=m p • y p := funext hScale
  refine ⟨m p*s,?_⟩
  change RayBudget q (W p) (seamCoefficients D (e p) (u p) (d p)) (x p) (m p*s)
  rw [hX]
  exact hs.scale (m p)


end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6500000

private theorem seamSigned_neg {q : ℝ} (hq : 1<q) (x : ℝ) :
    signedMoment q (-x)= -signedMoment q x := by
  simp only [seamSigned_as_max hq,neg_neg]
  ring

private theorem seam_stationary_strict {q D τ : ℝ} (hq : 1<q) (hτ : 0<τ) (ht : τ<1)
    (x : Fin 3 → ℝ) (hne : ¬(x 0=x 1 ∧ x 1=x 2))
    (hs : seamGrad q (seamWeights 0 τ 0) x=0) :
    seamDefect q D τ 0 x<0 := by
  let a := x 0
  let b := x 1
  let c := x 2
  let J := signedMoment q
  have hg : J c=τ*J a+(1-τ)*J b := by
    rw [seamGrad,Fin.sum_univ_four] at hs
    change (1/2-(0:ℝ))*J c+(1/2+0-0)*(1-τ)*J (-b)+(1/2+0-0)*τ*J (-a)+
      0*J (c-a-b)=0 at hs
    simp only [J,seamSigned_neg hq] at hs
    linarith only [hs]
  have hAB : a≠b := by
    intro he
    rw [he] at hg
    have H : J c=J b := by
      rw [←show τ*J b+(1-τ)*J b=J b by ring]
      exact hg
    exact hne ⟨he,((signedMoment_strictMono hq).injective H).symm⟩
  have hC : moment q c+moment q (a+b-c)<moment q a+moment q b := by
    rcases lt_or_gt_of_ne hAB with hab | hba
    · have hJ := signedMoment_strictMono hq hab
      have ha : J a<J c := by
        have H := mul_lt_mul_of_pos_left hJ (sub_pos.mpr ht)
        linarith only [hg,H]
      have hb : J c<J b := by
        have H := mul_lt_mul_of_pos_left hJ hτ
        linarith only [hg,H]
      exact paired_mean_strict hq ((signedMoment_strictMono hq).lt_iff_lt.mp ha)
        ((signedMoment_strictMono hq).lt_iff_lt.mp hb)
    · have hJ := signedMoment_strictMono hq hba
      have hb : J b<J c := by
        have H := mul_lt_mul_of_pos_left hJ hτ
        linarith only [hg,H]
      have ha : J c<J a := by
        have H := mul_lt_mul_of_pos_left hJ (sub_pos.mpr ht)
        linarith only [hg,H]
      have H := paired_mean_strict hq ((signedMoment_strictMono hq).lt_iff_lt.mp hb)
        ((signedMoment_strictMono hq).lt_iff_lt.mp ha)
      simpa only [add_comm a b,add_comm (moment q a) (moment q b)] using H
  unfold seamDefect
  change moment q (c-a-b)+moment q c-moment q a-moment q b-D*0*(_)<0
  rw [show c-a-b= -(a+b-c) by ring,moment_even]
  simp only [mul_zero,zero_mul,sub_zero]
  linarith only [hC]

private theorem seam_off_diagonal_eventually {q θ τ : ℝ} (hq : 1<q) (hθ : 0<θ)
    (hτ : τ∈Icc θ (1-θ)) (x : Fin 3 → ℝ) (hne : ¬(x 0=x 1 ∧ x 1=x 2)) :
    ∀ᶠ p : SeamQuery in 𝓝 ((0,0),(τ,x)), seamRegular q θ p := by
  let z : SeamQuery := ((0,0),(τ,x))
  let D := seamD q θ
  let F (s : ℝ) (p : SeamQuery) := shiftedMoment q (seamWeights p.1.1 p.2.1 p.1.2) p.2.2 s
  let B (p : SeamQuery) := ∑ i,seamCoefficients D p.1.1 p.2.1 p.1.2 i*moment q (p.2.2 i)
  let E (p : SeamQuery) := seamDefect q D p.2.1 p.1.2 p.2.2
  have hEq (p : SeamQuery) : F 0 p-B p=p.1.1*E p :=
    seam_unshifted_defect q D p.1.1 p.2.1 p.1.2 p.2.2
  change ∀ᶠ p : SeamQuery in 𝓝 z, _
  by_cases hc : seamGrad q (seamWeights 0 τ 0) x=0
  · have hE : Continuous E := by
      unfold E seamDefect
      have hP : Continuous (moment q) := seamMoment_continuous hq
      fun_prop
    have hτ₀ := hθ.trans_le hτ.1
    have hτ₁ : τ<1 := by linarith only [hθ,hτ.2]
    have hNeg : E z<0 := seam_stationary_strict hq hτ₀ hτ₁ x hne hc
    filter_upwards [hE.continuousAt.eventually_lt continuousAt_const hNeg] with p hNeg
    intro hh _ _
    have hL := hEq p
    have hV := mul_nonpos_of_nonneg_of_nonpos hh hNeg.le
    exact ⟨p.2.2 0+p.2.2 1-p.2.2 2+2*0,seam_budget_of_shift (by linarith only [hL,hV])⟩
  · obtain ⟨s,hs⟩ := strict_improvement_of_derivative (shiftedMoment_derivative hq (seamWeights 0 τ 0) x)
      (neg_ne_zero.mpr (mul_ne_zero (zero_lt_one.trans hq).ne' hc))
    have hF : Continuous (F s) := by
      unfold F shiftedMoment
      have hP : Continuous (moment q) := seamMoment_continuous hq
      simp only [Fin.sum_univ_four]
      change Continuous (fun p : SeamQuery =>
        (1/2-p.1.2)*moment q (p.2.2 2-s)+(1/2+p.1.2-p.1.1)*(1-p.2.1)*moment q (-p.2.2 1-s)+
        (1/2+p.1.2-p.1.1)*p.2.1*moment q (-p.2.2 0-s)+p.1.1*moment q (p.2.2 2-p.2.2 0-p.2.2 1-s))
      fun_prop
    have hB : Continuous B := by
      unfold B
      have hP : Continuous (moment q) := seamMoment_continuous hq
      simp only [Fin.sum_univ_three]
      change Continuous (fun p : SeamQuery =>
        ((1/2+p.1.2-p.1.1)*p.2.1+p.1.1-p.1.1*(D*p.1.2)*p.2.1)*moment q (p.2.2 0)+
        ((1/2+p.1.2-p.1.1)*(1-p.2.1)+p.1.1-p.1.1*(D*p.1.2)*(1-p.2.1))*moment q (p.2.2 1)+
        (1/2-p.1.2-p.1.1+p.1.1*(D*p.1.2))*moment q (p.2.2 2))
      fun_prop
    have hG : F s z < B z := by
      have H := hEq z
      change F 0 z-B z=0*E z at H
      change F s z<F 0 z at hs
      linarith only [H,hs]
    filter_upwards [hF.continuousAt.eventually_lt hB.continuousAt hG] with p hh
    intro _ _ _
    exact ⟨p.2.2 0+p.2.2 1-p.2.2 2+2*s,seam_budget_of_shift hh.le⟩

theorem seam_scalar_shell {q θ : ℝ} (hq : 1<q) (hq₂ : q≤2) (hθ : 0<θ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/8 ∧ ∀ ε d τ : ℝ, 0≤ε → ε≤δ → 0≤d → d≤δ →
      τ∈Icc θ (1-θ) → ScalarBudget q (seamWeights ε τ d) 1 := by
  let D := seamD q θ
  have hD : 0<D := seamD_pos hq hθ
  let K : Set SeamQuery := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ×ˢ (Icc θ (1-θ) ×ˢ halfNormalized)
  let G : Set SeamQuery := interior {p | seamRegular q θ p}
  let bad := K∩Gᶜ
  let distance (p : SeamQuery) := max p.1.1 p.1.2
  have hC : IsCompact bad := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod halfNormalized_compact)).inter_right
    isOpen_interior.isClosed_compl
  have hPos (p : SeamQuery) (hp : p∈bad) : 0<distance p := by
    have hk := hp.1
    rcases p with ⟨⟨ε,d⟩,⟨τ,x⟩⟩
    have hτ : τ∈Icc θ (1-θ) := hk.2.1
    have hNorm : x∈halfNormalized := hk.2.2
    by_contra! h
    change max ε d≤0 at h
    have hε : ε=0 := le_antisymm (max_le_iff.mp h).1 hk.1.1.1
    have hd : d=0 := le_antisymm (max_le_iff.mp h).2 hk.1.2.1
    subst ε
    subst d
    by_cases he : x 0=x 1 ∧ x 1=x 2
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hNorm.2
      change x i=1 at hi
      have hm (j : Fin 3) : x j=x 0 := by
        fin_cases j
        · rfl
        · exact he.1.symm
        · exact (he.1.trans he.2).symm
      have ha : x 0=1 := (hm i).symm.trans hi
      have hvec : x=(fun _ => 1) := funext fun j => (hm j).trans ha
      subst x
      exact hp.2 (mem_interior_iff_mem_nhds.mpr (seam_diagonal_eventually hq hq₂ hθ hτ))
    · exact hp.2 (mem_interior_iff_mem_nhds.mpr (seam_off_diagonal_eventually hq hθ hτ x he))
  have hDist : Continuous distance := by dsimp [distance]; fun_prop
  obtain ⟨r,hr,hMin⟩ := hC.exists_forall_le' hDist.continuousOn hPos
  let δ : ℝ := min (1/8) (min (r/2) (1/D))
  have hδ : 0<δ := lt_min (by norm_num) (lt_min (by positivity) (one_div_pos.mpr hD))
  have hδ₁ : δ≤1/8 := min_le_left _ _
  have hδ₂ : δ≤r/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ≤1/D := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro ε d τ hε₀ hε hd₀ hd hτ
  have hτ₀ := hθ.le.trans hτ.1
  have hτ₁ : τ≤1 := by linarith only [hθ,hτ.2]
  have hDD : D*d≤1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (hd.trans hδ₃)
  have hα := seamCoefficients_nonneg hD.le hε₀ (hε.trans hδ₁) hτ₀ hτ₁ hd₀ (hd.trans hδ₁) hDD
  refine ⟨seamCoefficients D ε τ d,hα,(seamCoefficients_sum D ε τ d).le,?_⟩
  intro x
  by_cases hx : x=0
  · subst x
    have hc (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    exact ⟨0,by simp [moment,hc,Real.zero_rpow (zero_lt_one.trans hq).ne']⟩
  obtain ⟨a,i,y,z,hy,hz,hx⟩ := ray_normalize x hx
  let X := rayPoint i y z
  have he : X i=1 := by fin_cases i <;> rfl
  have hb := rayPoint_mem_same_interval (main:=i) (by norm_num : (-1:ℝ)≤1) le_rfl (abs_le.mp hy) (abs_le.mp hz)
  have hX : X∈halfNormalized :=
    ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,mem_iUnion.mpr ⟨i,he⟩⟩
  let p : SeamQuery := ((ε,d),(τ,X))
  have hG : p∈G := by
    by_contra hn
    have hK : p∈K :=
      ⟨⟨⟨hε₀,hε.trans (hδ₁.trans (by norm_num))⟩,⟨hd₀,hd.trans (hδ₁.trans (by norm_num))⟩⟩,hτ,hX⟩
    have H := hMin p ⟨hK,hn⟩
    change r≤max ε d at H
    have hBound := max_le hε hd
    linarith only [H,hBound,hδ₂,hr]
  have HH : seamRegular q θ p := interior_subset hG
  obtain ⟨s,hs⟩ := HH hε₀ hd₀ hτ
  exact ⟨a*s,hx.symm ▸ hs.scale a⟩


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem seam_weight_shell {q θ : ℝ} (hq : 1<q) (hq₂ : q≤2) (hθ : 0<θ) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/8 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤δ →
      1/2-δ≤w 0 → w 0≤1/2 →
      θ*(w 1+w 2)≤w 1 → θ*(w 1+w 2)≤w 2 → ScalarBudget q w 1 := by
  obtain ⟨δ,hδ,hδ₁,H⟩ := seam_scalar_shell hq hq₂ hθ
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro w hsum hε₀ hε hlow hhalf h1 h2
  let d := 1/2-w 0
  let m := w 1+w 2
  let τ := w 2/m
  have he : m=1/2+d-w 3 := by
    rw [Fin.sum_univ_four] at hsum
    dsimp [m,d]
    linarith only [hsum]
  have hm : 0<m := by
    dsimp [d] at he
    linarith only [he,hhalf,hε,hδ₁]
  have ht : τ∈Icc θ (1-θ) := by
    refine ⟨(le_div_iff₀ hm).mpr h2,(div_le_iff₀ hm).mpr ?_⟩
    dsimp [m] at h1 ⊢
    linarith only [h1]
  have hW : seamWeights (w 3) τ d = w := by
    funext i
    fin_cases i
    · change 1/2-d=w 0
      dsimp [d]
      ring
    · change (1/2+d-w 3)*(1-w 2/m)=w 1
      rw [←he,mul_sub,mul_one,mul_div_cancel₀ _ hm.ne']
      dsimp [m]
      ring
    · change (1/2+d-w 3)*(w 2/m)=w 2
      rw [←he,mul_div_cancel₀ _ hm.ne']
    · rfl
  rw [←hW]
  exact H (w 3) d τ hε₀ hε (sub_nonneg.mpr hhalf) (by dsimp [d]; linarith only [hlow]) ht

theorem seam_sorted_weight_shell {q : ℝ} (hq : 1<q) (hq₂ : q≤2) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/100 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 →
      w 2≤w 1 → 7/100<w 2+w 3 → 0≤w 3 → w 3≤δ →
      1/2-δ≤w 0 → w 0≤1/2 → ScalarBudget q w 1 := by
  obtain ⟨D,hD,_,H⟩ := seam_weight_shell hq hq₂ (by norm_num : (0:ℝ)<1/10)
  let δ : ℝ := min D (1/100)
  have hδ : δ≤1/100 := min_le_right _ _
  have hδD : δ≤D := min_le_left _ _
  refine ⟨δ,lt_min hD (by norm_num),hδ,?_⟩
  intro w hsum h21 hedge h3 h3δ h0 h0half
  have hmass : w 1+w 2≤51/100 := by
    rw [Fin.sum_univ_four] at hsum
    linarith only [hsum,h3,h0,hδ]
  have hmiddle : (1/10)*(w 1+w 2)≤w 2 := by
    linarith only [hmass,hedge,h3δ,hδ]
  exact H w hsum h3 (h3δ.trans hδD) (by linarith only [h0,hδD]) h0half
    (hmiddle.trans h21) hmiddle


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem critical_seam_sorted_weight_shell :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/100 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 →
      w 2≤w 1 → 7/100<w 2+w 3 → 0≤w 3 → w 3≤δ →
      1/2-δ≤w 0 → w 0≤1/2 →
      ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
        ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
          (∑ i,w i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
            (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2) := by
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hq : 1<Real.log 3/Real.log 2 := by
    apply (lt_div_iff₀ h₂).mpr
    rw [one_mul]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hq₂ : Real.log 3/Real.log 2≤2 := by
    apply (div_le_iff₀ h₂).mpr
    have hlog := Real.log_lt_log (show (0:ℝ)<3 by norm_num) (show (3:ℝ)<2^2 by norm_num)
    rw [Real.log_pow] at hlog
    exact hlog.le
  simpa only [ScalarBudget,signCenters,moment] using seam_sorted_weight_shell hq hq₂


end HlawkaSchatten.Threshold
end

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∃ d : ℝ, 0<d ∧ d≤1/100 ∧
      ∀ v : Fin 4 → ℝ, (∑ i,v i)=1 → v 2≤v 1 → 7/100<v 2+v 3 →
        0≤v 3 → v 3≤d → 1/2-d≤v 0 → v 0≤1/2 → B v := by
  exact HlawkaSchatten.Threshold.critical_seam_sorted_weight_shell

#print axioms solution
