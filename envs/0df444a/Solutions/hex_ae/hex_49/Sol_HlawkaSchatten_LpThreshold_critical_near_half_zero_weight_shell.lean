-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_near_half_zero_weight_shell
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T13:05:17.809749+00:00
-- url     : https://prove2.me/submissions/18925d9a-7ef1-4eb7-90ae-c50808938b24

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false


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
namespace HlawkaSchatten.Threshold
noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def halfRayWeights (r : ℝ) (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons r (fun i => (1-r)*u i)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
/-- A signed linear combination of scalar power moments of affine forms. -/
noncomputable def affinePowerSum {ι : Type*} [Fintype ι] (q : ℝ) (w c u v : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*moment q (c i+u i*x+v i*y)

/-- A partial derivative divided by the common power q. -/
noncomputable def affinePowerPartial {ι : Type*} [Fintype ι] (q : ℝ) (w c u v d : ι → ℝ)
    (x y : ℝ) : ℝ := ∑ i,w i*d i*signedMoment q (c i+u i*x+v i*y)

private theorem affinePower_line_deriv {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) (x y r : ℝ) :
    HasDerivAt (fun t => affinePowerSum q w c u v (t*x) (t*y))
      (q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
           y*affinePowerPartial q w c u v v (r*x) (r*y))) r := by
  have H (i : ι) :
      HasDerivAt (fun t => w i*moment q (c i+u i*(t*x)+v i*(t*y)))
        (w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y))) r := by
    have h₁ := ((hasDerivAt_id r).mul_const x).const_mul (u i) |>.const_add (c i)
    have h₂ := ((hasDerivAt_id r).mul_const y).const_mul (v i)
    simpa only [Function.comp_apply,Pi.add_apply,id_eq,one_mul] using
      ((hasDerivAt_moment hq _).comp r (h₁.add h₂)).const_mul (w i)
  have Hsum := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)
  have hder : (∑ i,w i*(q*signedMoment q (c i+u i*(r*x)+v i*(r*y))*(u i*x+v i*y)))=
      q*(x*affinePowerPartial q w c u v u (r*x) (r*y)+
          y*affinePowerPartial q w c u v v (r*x) (r*y)) := by
    unfold affinePowerPartial
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hder] at Hsum
  exact Hsum

theorem affinePowerSum_le_midpoint {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℝ) {rx ry lx ly x y : ℝ}
    (hlx : 0≤lx) (hly : 0≤ly) (hx : |x|≤rx) (hy : |y|≤ry)
    (gx : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v u a b|≤lx)
    (gy : ∀ a b : ℝ, |a|≤rx → |b|≤ry → |affinePowerPartial q w c u v v a b|≤ly) :
    affinePowerSum q w c u v x y≤affinePowerSum q w c u v 0 0+q*(rx*lx+ry*ly) := by
  let F (t : ℝ) := affinePowerSum q w c u v (t*x) (t*y)
  obtain ⟨t,ht,hder⟩ := exists_deriv_eq_slope F (show (0:ℝ)<1 by norm_num)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).continuousAt.continuousWithinAt)
    (fun t _ => (affinePower_line_deriv hq w c u v x y t).differentiableAt.differentiableWithinAt)
  rw [(affinePower_line_deriv hq w c u v x y t).deriv] at hder
  have hscale (z R : ℝ) (h : |z|≤R) : |t*z|≤R := by
    rw [abs_mul,abs_of_nonneg ht.1.le]
    exact (mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg z)).trans_eq (one_mul _)|>.trans h
  have Hx := gx _ _ (hscale _ _ hx) (hscale _ _ hy)
  have Hy := gy _ _ (hscale _ _ hx) (hscale _ _ hy)
  have hprod (z a L R : ℝ) (hz : |z|≤R) (ha : |a|≤L) (hL : 0≤L) : z*a≤R*L := by
    calc
      z*a ≤ |z*a| := le_abs_self _
      _ = |z| * |a| := abs_mul _ _
      _ ≤ |z| * L := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ ≤ R*L := mul_le_mul_of_nonneg_right hz hL
  have H := mul_le_mul_of_nonneg_left (add_le_add (hprod _ _ _ _ hx Hx hlx)
    (hprod _ _ _ _ hy Hy hly)) (zero_lt_one.trans hq).le
  simp only [F,one_mul,zero_mul,sub_zero,div_one] at hder
  linarith only [hder,H]
end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

def affineArgumentInterval (c u v rx ry : ℚ) : RatInterval :=
  ⟨c - |u| * rx - |v| * ry,c + |u| * rx + |v| * ry⟩

theorem affineArgument_contains {c u v rx ry : ℚ} {a b : ℝ}
    (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
    (affineArgumentInterval c u v rx ry).Contains ((c:ℝ)+(u:ℝ)*a+(v:ℝ)*b) := by
  have A : |(u:ℝ)*a|≤|(u:ℝ)| * (rx:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  have B : |(v:ℝ)*b|≤|(v:ℝ)| * (ry:ℝ) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  obtain ⟨al,au⟩ := abs_le.mp A
  obtain ⟨bl,bu⟩ := abs_le.mp B
  simp only [affineArgumentInterval,RatInterval.Contains,Rat.cast_sub,Rat.cast_add,
    Rat.cast_mul,Rat.cast_abs]
  constructor <;> linarith only [al,au,bl,bu]

def affinePowerBound {ι : Type*} [Fintype ι] (w u v : ι → ℚ) (center slope : ι → RatInterval)
    (rx ry qUpper : ℚ) : ℚ :=
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  C.hi+qUpper*(rx*U.absUpper+ry*V.absUpper)

theorem affinePowerBound_sound {ι : Type*} [Fintype ι] {q : ℝ} (hq : 1<q)
    (w c u v : ι → ℚ) (center slope : ι → RatInterval) {rx ry qUpper : ℚ}
    (hqUpper : q≤(qUpper:ℝ)) (hc : ∀ i,(center i).Contains (moment q (c i:ℝ)))
    (hj : ∀ i t, (affineArgumentInterval (c i) (u i) (v i) rx ry).Contains t →
      (slope i).Contains (signedMoment q t)) {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤
      (affinePowerBound w u v center slope rx ry qUpper:ℝ) := by
  let C := RatInterval.sum (fun i => (center i).scale (w i))
  let U := RatInterval.sum (fun i => (slope i).scale (w i*u i))
  let V := RatInterval.sum (fun i => (slope i).scale (w i*v i))
  let pp (d : ι → ℚ) (a b : ℝ) :=
    affinePowerPartial q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i)
      (fun i => d i) a b
  have H (d : ι → ℚ) (a b : ℝ) (ha : |a|≤(rx:ℝ)) (hb : |b|≤(ry:ℝ)) :
      |pp d a b|≤((RatInterval.sum fun i => (slope i).scale (w i*d i)).absUpper:ℝ) := by
    have h := RatInterval.contains_sum fun i =>
      RatInterval.contains_scale (hj i _ (affineArgument_contains ha hb)) (w i*d i)
    simpa only [pp,affinePowerPartial,Rat.cast_mul] using RatInterval.abs_le_upper h
  have hmid := RatInterval.contains_sum fun i => RatInterval.contains_scale (hc i) (w i)
  have hm : affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) 0 0≤(C.hi:ℝ) := by
    simpa only [affinePowerSum,mul_zero,add_zero] using hmid.2
  have hx₀ := (abs_nonneg _).trans hx
  have hy₀ := (abs_nonneg _).trans hy
  have hxZero : |(0:ℝ)|≤(rx:ℝ) := by simpa only [abs_zero] using hx₀
  have hyZero : |(0:ℝ)|≤(ry:ℝ) := by simpa only [abs_zero] using hy₀
  have hU : (0:ℝ)≤U.absUpper := (abs_nonneg _).trans (H u 0 0 hxZero hyZero)
  have hV : (0:ℝ)≤V.absUpper := (abs_nonneg _).trans (H v 0 0 hxZero hyZero)
  apply (affinePowerSum_le_midpoint hq _ _ _ _ hU hV hx hy (H u) (H v)).trans
  unfold affinePowerBound
  push_cast
  exact add_le_add hm (mul_le_mul_of_nonneg_right hqUpper
    (add_nonneg (mul_nonneg hx₀ hU) (mul_nonneg hy₀ hV)))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft

def signedPowerInterval (t : ℚ) (b : RatInterval) : RatInterval :=
  if 0≤t then b else ⟨-b.hi,-b.lo⟩

theorem signedPowerInterval_sound {t lo hi : ℚ} {b : PowerIntervalCertificate}
    (hb : b.Valid |t| lo hi) (hlo : 0<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ)) :
    (signedPowerInterval t b.values).Contains (signedMoment q (t:ℝ)) := by
  have H := PowerIntervalCertificate.sound hb hlo hl hh
  rw [signedPowerInterval,signedMoment]
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    rw [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬ (0:ℝ)≤t := by exact_mod_cast ht
    have H' : b.values.Contains ((-(t:ℝ))^(q-1)) := by
      simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using H
    rw [if_neg ht,if_neg ht']
    simp only [RatInterval.Contains,Rat.cast_neg]
    exact ⟨neg_le_neg H'.2,neg_le_neg H'.1⟩

structure PowerRowCertificate where
  center : PowerIntervalCertificate
  left : PowerIntervalCertificate
  right : PowerIntervalCertificate

def PowerRowCertificate.slopes (b : PowerRowCertificate) (arg : RatInterval) : RatInterval :=
  ⟨(signedPowerInterval arg.lo b.left.values).lo,(signedPowerInterval arg.hi b.right.values).hi⟩

def PowerRowCertificate.Valid (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval)
    (lo hi : ℚ) : Prop :=
  b.center.Valid |c| lo hi ∧ b.left.Valid |arg.lo| (lo-1) (hi-1) ∧
    b.right.Valid |arg.hi| (lo-1) (hi-1)

instance (b : PowerRowCertificate) (c : ℚ) (arg : RatInterval) (lo hi : ℚ) :
    Decidable (b.Valid c arg lo hi) := by
  unfold PowerRowCertificate.Valid
  infer_instance

private theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
    {lo hi : ℚ} (hb : b.Valid c arg lo hi) (hlo : 1<lo) {q : ℝ}
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
      b.center.values.Contains (moment q (c:ℝ)) ∧
      ∀ t, arg.Contains t → (b.slopes arg).Contains (signedMoment q t) := by
  have H : b.center.values.Contains (|(c:ℝ)|^q) := by
    simpa only [Rat.cast_abs] using PowerIntervalCertificate.sound hb.1 (zero_lt_one.trans hlo) hl hh
  refine ⟨H,?_⟩
  intro t ht
  have hsub : 0<lo-1 := sub_pos.mpr hlo
  have hl' : ((lo-1:ℚ):ℝ)≤q-1 := by simpa using sub_le_sub_right hl 1
  have hh' : q-1≤((hi-1:ℚ):ℝ) := by simpa using sub_le_sub_right hh 1
  have hq : 1≤q := (show (1:ℝ)<lo by exact_mod_cast hlo).le.trans hl
  exact ⟨(signedPowerInterval_sound hb.2.1 hsub hl' hh').1.trans (signedMoment_mono hq ht.1),
    (signedMoment_mono hq ht.2).trans (signedPowerInterval_sound hb.2.2 hsub hl' hh').2⟩

theorem affinePowerSum_nonpos_of_certificate {ι : Type*} [Fintype ι] {q : ℝ}
    (w c u v : ι → ℚ) (certificate : ι → PowerRowCertificate) {rx ry lo hi : ℚ}
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (valid : ∀ i,(certificate i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)
    (total : affinePowerBound w u v (fun i => (certificate i).center.values)
      (fun i => (certificate i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)
    {x y : ℝ} (hx : |x|≤(rx:ℝ)) (hy : |y|≤(ry:ℝ)) :
    affinePowerSum q (fun i => w i) (fun i => c i) (fun i => u i) (fun i => v i) x y≤0 := by
  have hq : 1<q := (show (1:ℝ)<lo by exact_mod_cast hlo).trans_le hl
  have h (i : ι) := PowerRowCertificate.sound (valid i) hlo hl hh
  exact (affinePowerBound_sound hq w c u v _ _ hh (fun i => (h i).1)
    (fun i => (h i).2) hx hy).trans (by exact_mod_cast total)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
private def logTwo : LogWitness := ⟨1,1,1⟩
private def logThree : LogWitness := ⟨3,2,1⟩

private theorem criticalQ_bounds_of_integer_logs {lo hi : ℚ}
    (hlo₀ : (0:ℚ)≤lo) (hhi₀ : (0:ℚ)≤hi)
    (hlo : lo*(logTwo.bounds.2:ℚ)≤(logThree.bounds.1:ℚ))
    (hhi : (logThree.bounds.2:ℚ)≤hi*(logTwo.bounds.1:ℚ)) :
    (lo:ℝ)≤criticalQ ∧ criticalQ≤(hi:ℝ) := by
  have h₂ := LogWitness.sound (a:=logTwo) (x:=2) (by decide +kernel)
  have h₃ := LogWitness.sound (a:=logThree) (x:=3) (by decide +kernel)
  norm_num only [Rat.cast_ofNat] at h₂ h₃
  have hS : (0:ℝ)<logScale := by norm_num [logScale]
  have hlog : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlo' : (lo:ℝ)*(logTwo.bounds.2:ℝ)≤(logThree.bounds.1:ℝ) := by
    exact_mod_cast hlo
  have hhi' : (logThree.bounds.2:ℝ)≤(hi:ℝ)*(logTwo.bounds.1:ℝ) := by
    exact_mod_cast hhi
  unfold criticalQ
  constructor
  · refine (le_div_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤lo := by exact_mod_cast hlo₀
    exact (mul_le_mul_of_nonneg_left h₂.2 hnonneg).trans
      ((by simpa only [mul_div_assoc] using div_le_div_of_nonneg_right hlo' hS.le) :
        (lo:ℝ)*((logTwo.bounds.2:ℝ)/logScale)≤
          (logThree.bounds.1:ℝ)/logScale) |>.trans h₃.1
  · refine (div_le_iff₀ hlog).mpr ?_
    have hnonneg : (0:ℝ)≤hi := by exact_mod_cast hhi₀
    exact h₃.2.trans (((by simpa only [mul_div_assoc] using
      div_le_div_of_nonneg_right hhi' hS.le) :
        (logThree.bounds.2:ℝ)/logScale≤
          (hi:ℝ)*((logTwo.bounds.1:ℝ)/logScale)).trans
      (mul_le_mul_of_nonneg_left h₂.1 hnonneg))

theorem criticalQ_rational_bounds :
    ((39624/25000:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((396241/250000:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem criticalQ_tight_rational_bounds :
    ((780239/492276:ℚ):ℝ)≤criticalQ ∧ criticalQ≤((301994/190537:ℚ):ℝ) :=
  criticalQ_bounds_of_integer_logs (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_curvature_absolute {p x : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hx : x∈Icc (1:ℝ) 2) :
    |p*(p-1)*x^(p-2)|≤12 := by
  have hE : x^(p-2)≤2 := by
    have H := Real.rpow_le_rpow_of_exponent_le hx.1 (show p-2≤1 by linarith only [hp₁])
    rw [Real.rpow_one] at H
    exact H.trans hx.2
  have hXp : 0≤x^(p-2) := Real.rpow_nonneg (zero_le_one.trans hx.1) _
  have hP : |p-1|≤2 := abs_le.mpr ⟨by linarith only [hp],by linarith only [hp₁]⟩
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hXp]
  calc
    _ ≤ (3*2)*(2:ℝ) := mul_le_mul (mul_le_mul hp₁ hP (abs_nonneg _) (by norm_num)) hE hXp (by norm_num)
    _ = _ := by norm_num

private theorem rpow_parabola_convex {p σ : ℝ} (hp : 0≤p) (hp₁ : p≤3) (hs : |σ|≤1) :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x => 6*x^2+σ*x^p) := by
  let f := fun x : ℝ => 6*x^2+σ*x^p
  let d := fun x : ℝ => 12*x+σ*(p*x^(p-1))
  let dd := fun x : ℝ => 12+σ*(p*(p-1)*x^(p-2))
  have hf (x : ℝ) (hx : 0<x) : HasDerivAt f (d x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul (6:ℝ)).add
      ((Real.hasDerivAt_rpow_const (p:=p) (Or.inl hx.ne')).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [d]; simp [id_eq]; ring
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt d (dd x) x := by
    have H := ((hasDerivAt_id x).const_mul (12:ℝ)).add
      (((Real.hasDerivAt_rpow_const (p:=p-1) (Or.inl hx.ne')).const_mul p).const_mul σ)
    convert H using 1 <;> first | rfl | dsimp [dd]; rw [show p-1-1=p-2 by ring]; ring
  have hCont : Continuous f := by
    unfold f
    exact (continuous_const.mul (continuous_id.pow 2)).add (continuous_const.mul (Real.continuous_rpow_const hp))
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) hCont.continuousOn
      (fun x hx => (hf x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx => (hd x (zero_lt_one.trans_le (interior_subset hx).1)).hasDerivWithinAt)
  intro x hx
  have H := rpow_curvature_absolute hp hp₁ (interior_subset hx)
  have H' : |σ*(p*(p-1)*x^(p-2))|≤12 := by
    rw [abs_mul]
    exact (mul_le_mul hs H (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  change 0≤dd x
  dsimp [dd]
  linarith only [(abs_le.mp H').1]

theorem rpow_secant_mantissa {p a b θ : ℝ} (hp : 0≤p) (hp₁ : p≤3)
    (ha : a∈Icc (1:ℝ) 2) (hb : b∈Icc (1:ℝ) 2) (ht : 0≤θ) (ht' : θ≤1) :
    let s := θ*a^p+(1-θ)*b^p
    let e := 6*θ*(1-θ)*(b-a)^2
    s-e≤(θ*a+(1-θ)*b)^p ∧ (θ*a+(1-θ)*b)^p≤s+e := by
  have ht₂ : 0≤1-θ := sub_nonneg.mpr ht'
  have hsum : θ+(1-θ)=1 := by ring
  have h1 : |(1:ℝ)|≤1 := by norm_num
  have hN : |(-1:ℝ)|≤1 := by norm_num
  have HU := (rpow_parabola_convex hp hp₁ h1).2 ha hb ht ht₂ hsum
  have HL := (rpow_parabola_convex hp hp₁ hN).2 ha hb ht ht₂ hsum
  simp only [smul_eq_mul,one_mul,neg_one_mul] at HU HL
  have he : θ*(6*a^2)+(1-θ)*(6*b^2)-6*(θ*a+(1-θ)*b)^2=6*θ*(1-θ)*(b-a)^2 := by ring
  dsimp only
  exact ⟨by linarith only [HL,he],by linarith only [HU,he]⟩


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.natPower (I : RatInterval) (n : ℕ) : RatInterval := ⟨I.lo^n,I.hi^n⟩

def RatInterval.intPower (I : RatInterval) : ℤ → RatInterval
  | .ofNat n => I.natPower n
  | .negSucc n => (I.natPower (n+1)).reciprocal

theorem RatInterval.contains_natPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0≤I.lo) (n : ℕ) : (I.natPower n).Contains (x^n) := by
  unfold RatInterval.Contains RatInterval.natPower
  push_cast
  have hp' : (0:ℝ)≤I.lo := by exact_mod_cast hp
  exact ⟨pow_le_pow_left₀ hp' h.1 _,pow_le_pow_left₀ (hp'.trans h.1) h.2 _⟩

theorem RatInterval.contains_intPower {I : RatInterval} {x : ℝ} (h : I.Contains x)
    (hp : 0<I.lo) (k : ℤ) : (I.intPower k).Contains (x^k) := by
  cases k with
  | ofNat n => simpa [RatInterval.intPower] using RatInterval.contains_natPower h hp.le n
  | negSucc n =>
    have hInv := RatInterval.contains_reciprocal (RatInterval.contains_natPower h hp.le (n+1))
      (show 0<(I.natPower (n+1)).lo from pow_pos hp _)
    simpa [RatInterval.intPower,zpow_negSucc,one_div] using hInv

def powerGridPoint (n : ℕ) (i : Fin (n+1)) : ℚ := 1+(i.val:ℚ)/n

structure PowerGrid (n : ℕ) where
  data : Fin (n+1) → ℕ × ℕ

def PowerGrid.cert {n : ℕ} (grid : PowerGrid n) (i : Fin (n+1)) : PowerIntervalCertificate :=
  powerIntervalFromScaled (powerGridPoint n i) (grid.data i)

def PowerGrid.Valid {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Prop :=
  (∀ i,(grid.cert i).Valid (powerGridPoint n i) lo hi) ∧
    0<(grid.cert (Fin.last n)).values.lo

instance {n : ℕ} (grid : PowerGrid n) (lo hi : ℚ) : Decidable (grid.Valid lo hi) := by
  unfold PowerGrid.Valid
  infer_instance

structure MantissaCell (n : ℕ) where
  base : LogWitness
  index : Fin n

def MantissaCell.mantissa {n : ℕ} (c : MantissaCell n) : ℚ := (c.base.num:ℚ)/c.base.den
def MantissaCell.left {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.castSucc
def MantissaCell.right {n : ℕ} (c : MantissaCell n) : ℚ := powerGridPoint n c.index.succ
def MantissaCell.fraction {n : ℕ} (c : MantissaCell n) : ℚ := (c.right-c.mantissa)/(c.right-c.left)

def MantissaCell.Valid {n : ℕ} (c : MantissaCell n) (x : ℚ) : Prop :=
  c.base.Valid x ∧ c.left≤c.mantissa ∧ c.mantissa≤c.right

instance {n : ℕ} (c : MantissaCell n) (x : ℚ) : Decidable (c.Valid x) := by
  unfold MantissaCell.Valid
  infer_instance

def mantissaCell (n : ℕ) (h : 0<n) (x : ℚ) : MantissaCell n :=
  let a := logWitnessFor x
  let j := (((a.num:ℚ)/a.den-1)*(n:ℚ)).floor.toNat
  ⟨a,⟨min (n-1) j,(Nat.min_le_left _ _).trans_lt (Nat.sub_lt h (by decide))⟩⟩

def MantissaCell.secant {n : ℕ} (c : MantissaCell n) (grid : PowerGrid n) : RatInterval :=
  let l := (grid.cert c.index.castSucc).values.scale c.fraction
  let r := (grid.cert c.index.succ).values.scale (1-c.fraction)
  let join := l.add r
  let err := 6*c.fraction*(1-c.fraction)*(c.right-c.left)^2
  ⟨max 0 (join.lo-err),join.hi+err⟩

def MantissaCell.range {n : ℕ} (c : MantissaCell n) (grid : PowerGrid n) : RatInterval :=
  (c.secant grid).mul ((grid.cert (Fin.last n)).values.intPower c.base.shift)

private theorem powerGridPoint_mem {n : ℕ} (hn : 0<n) (i : Fin (n+1)) :
    ((powerGridPoint n i:ℚ):ℝ)∈Icc (1:ℝ) 2 := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hi : (i.val:ℝ)≤n := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hi₀ : (0:ℝ)≤(i.val:ℝ) := Nat.cast_nonneg _
  unfold powerGridPoint
  push_cast
  exact ⟨by linarith only [div_nonneg hi₀ hN.le],by linarith only [(div_le_one hN).mpr hi]⟩

theorem PowerGrid.last_is_two {n : ℕ} (hn : 0<n) : powerGridPoint n (Fin.last n)=2 := by
  have hN : (0:ℚ)<n := by exact_mod_cast hn
  unfold powerGridPoint
  change 1+(n:ℚ)/n=2
  rw [div_self hN.ne']
  norm_num

theorem MantissaCell.secant_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.secant grid).Contains ((c.mantissa:ℝ)^q) := by
  have cq : (0:ℝ)<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hR : ((c.right:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.succ
  have hPos : c.left<c.right := by
    have hN : (0:ℚ)<n := by exact_mod_cast hn
    unfold MantissaCell.left MantissaCell.right powerGridPoint
    apply add_lt_add_right
    apply div_lt_div_of_pos_right _ hN
    exact_mod_cast Nat.lt_succ_self c.index.val
  have hΔ : 0<c.right-c.left := sub_pos.mpr hPos
  have hθ₀ : 0≤c.fraction := div_nonneg (sub_nonneg.mpr hc.2.2) hΔ.le
  have hθ₁ : c.fraction≤1 := (div_le_one hΔ).mpr (sub_le_sub_left hc.2.1 _)
  have hf : c.fraction*c.left+(1-c.fraction)*c.right=c.mantissa := by
    unfold MantissaCell.fraction
    field_simp [hΔ.ne']
    ring
  have hh := rpow_secant_mantissa (θ:=(c.fraction:ℝ)) cq.le hq₃ hL hR
    (by exact_mod_cast hθ₀) (by exact_mod_cast hθ₁)
  have hEq : (c.fraction:ℝ)*(c.left:ℝ)+(1-(c.fraction:ℝ))*(c.right:ℝ)=(c.mantissa:ℝ) := by exact_mod_cast hf
  dsimp only at hh
  rw [hEq] at hh
  have eL := PowerIntervalCertificate.sound (hg.1 c.index.castSucc) hlo hql hqh
  have eR := PowerIntervalCertificate.sound (hg.1 c.index.succ) hlo hql hqh
  have hLR := RatInterval.contains_add (RatInterval.contains_scale eL c.fraction)
    (RatInterval.contains_scale eR (1-c.fraction))
  simp only [Rat.cast_sub,Rat.cast_one] at hLR
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  unfold MantissaCell.secant RatInterval.Contains
  push_cast
  refine ⟨max_le (Real.rpow_nonneg hm _)
    ((sub_le_sub_right hLR.1 _).trans hh.1),?_⟩
  exact hh.2.trans (add_le_add hLR.2 (le_refl _))

theorem MantissaCell.sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (c : MantissaCell n) (hc : c.Valid x) (hg : grid.Valid lo hi)
    (hn : 0<n) (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (c.range grid).Contains ((x:ℝ)^q) := by
  have hS := MantissaCell.secant_sound c hc hg hn hlo hql hqh hq₃
  have hL : ((c.left:ℚ):ℝ)∈Icc (1:ℝ) 2 := powerGridPoint_mem hn c.index.castSucc
  have hm : 0≤(c.mantissa:ℝ) :=
    (zero_le_one.trans hL.1).trans (by exact_mod_cast hc.2.1)
  have e₂ := PowerIntervalCertificate.sound (hg.1 (Fin.last n)) hlo hql hqh
  rw [PowerGrid.last_is_two hn] at e₂
  have hTwo := RatInterval.contains_intPower e₂ hg.2 c.base.shift
  have hx : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
    rw [hc.1.2.2.2]
    simp [LogWitness.rational,MantissaCell.mantissa]
  have hPow : ((2:ℝ)^c.base.shift)^q=((2:ℝ)^q)^c.base.shift := by
    rw [←Real.rpow_intCast_mul (by norm_num : (0:ℝ)≤2),mul_comm,Real.rpow_mul (by norm_num),Real.rpow_intCast]
  rw [hx,Real.mul_rpow hm (zpow_nonneg (by norm_num) _),hPow]
  exact RatInterval.contains_mul hS hTwo

def PowerGrid.pointRange {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (x : ℚ) : RatInterval :=
  if x=0 then RatInterval.point 0 else (mantissaCell n hn x).range grid

def PowerGrid.CheckPoint (n : ℕ) (hn : 0<n) (x : ℚ) : Prop := x=0 ∨ (mantissaCell n hn x).Valid x

instance (n : ℕ) (hn : 0<n) (x : ℚ) : Decidable (PowerGrid.CheckPoint n hn x) := by
  unfold PowerGrid.CheckPoint
  infer_instance

theorem PowerGrid.pointRange_sound {n : ℕ} {x lo hi : ℚ} {q : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hc : PowerGrid.CheckPoint n hn x) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.pointRange hn x).Contains ((x:ℝ)^q) := by
  unfold PowerGrid.pointRange
  split_ifs with h
  · have hq : 0<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
    rw [h,Rat.cast_zero,Real.zero_rpow hq.ne']
    simpa using RatInterval.point_contains 0
  · exact (mantissaCell n hn x).sound (hc.resolve_left h) hg hn hlo hql hqh hq₃

def PowerGrid.intervalRange {n : ℕ} (grid : PowerGrid n) (hn : 0<n) (x : RatInterval) : RatInterval :=
  ⟨(grid.pointRange hn x.lo).lo,(grid.pointRange hn x.hi).hi⟩

theorem PowerGrid.intervalRange_sound {n : ℕ} {x : RatInterval} {lo hi : ℚ} {q y : ℝ} {grid : PowerGrid n}
    (hn : 0<n) (hx : 0≤x.lo) (hy : x.Contains y) (hl : PowerGrid.CheckPoint n hn x.lo)
    (hr : PowerGrid.CheckPoint n hn x.hi) (hg : grid.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (grid.intervalRange hn x).Contains (y^q) := by
  have hq : 0≤q := (show (0:ℝ)≤lo by exact_mod_cast hlo.le).trans hql
  have hx' : (0:ℝ)≤x.lo := by exact_mod_cast hx
  have eL := PowerGrid.pointRange_sound (grid:=grid) hn hl hg hlo hql hqh hq₃
  have eR := PowerGrid.pointRange_sound (grid:=grid) hn hr hg hlo hql hqh hq₃
  exact ⟨eL.1.trans (Real.rpow_le_rpow hx' hy.1 hq),
    (Real.rpow_le_rpow (hx'.trans hy.1) hy.2 hq).trans eR.2⟩


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def fixedScale : ℕ := 10000000000000

theorem fixedScale_pos : 0<fixedScale := by decide

structure FixedInterval where
  lo : ℤ
  hi : ℤ

namespace FixedInterval

def rational (I : FixedInterval) : RatInterval :=
  ⟨(I.lo:ℚ)/(fixedScale:ℚ),(I.hi:ℚ)/(fixedScale:ℚ)⟩

def Contains (I : FixedInterval) (x : ℝ) : Prop :=
  (I.lo:ℝ)≤(fixedScale:ℝ)*x ∧ (fixedScale:ℝ)*x≤(I.hi:ℝ)

private theorem scale_positive : (0:ℝ)<fixedScale := by exact_mod_cast fixedScale_pos

theorem contains_iff {I : FixedInterval} {x : ℝ} : I.rational.Contains x ↔ I.Contains x := by
  unfold RatInterval.Contains rational Contains
  push_cast
  rw [div_le_iff₀ scale_positive,le_div_iff₀ scale_positive,mul_comm x]

def fromRational (I : RatInterval) : FixedInterval :=
  ⟨(I.lo.num*fixedScale)/(I.lo.den:ℤ),-((-I.hi.num*fixedScale)/(I.hi.den:ℤ))⟩

private theorem floorInt_le (a : ℤ) (b : ℕ) : ((a/(b:ℤ):ℤ):ℝ)≤(a:ℝ)/(b:ℝ) := by
  have h := Int.floor_le ((a:ℚ)/(b:ℚ))
  rw [Rat.floor_intCast_div_natCast] at h
  exact_mod_cast h

private theorem le_ceilInt (a : ℤ) (b : ℕ) : (a:ℝ)/(b:ℝ)≤((-((-a)/(b:ℤ)):ℤ):ℝ) := by
  have h := neg_le_neg (floorInt_le (-a) b)
  push_cast at h ⊢
  simpa only [neg_div,neg_neg] using h

theorem contains_fromRational {I : RatInterval} {x : ℝ} (h : I.Contains x) :
    (fromRational I).Contains x := by
  have hl : (I.lo.num:ℝ)/(I.lo.den:ℝ)=(I.lo:ℝ) := by exact_mod_cast I.lo.num_div_den
  have hh : (I.hi.num:ℝ)/(I.hi.den:ℝ)=(I.hi:ℝ) := by exact_mod_cast I.hi.num_div_den
  refine ⟨?_,?_⟩
  · calc
      (fromRational I).lo ≤ ((I.lo.num*(fixedScale:ℤ):ℤ):ℝ)/(I.lo.den:ℝ) := floorInt_le _ _
      _ = (fixedScale:ℝ)*(I.lo:ℝ) := by push_cast; rw [mul_comm (I.lo.num:ℝ),mul_div_assoc,hl]
      _ ≤ (fixedScale:ℝ)*x := mul_le_mul_of_nonneg_left h.1 scale_positive.le
  · calc
      (fixedScale:ℝ)*x ≤ (fixedScale:ℝ)*(I.hi:ℝ) := mul_le_mul_of_nonneg_left h.2 scale_positive.le
      _ = ((I.hi.num*(fixedScale:ℤ):ℤ):ℝ)/(I.hi.den:ℝ) := by
        push_cast
        rw [mul_comm (I.hi.num:ℝ),mul_div_assoc,hh]
      _ ≤ (fromRational I).hi := by
        simpa only [fromRational,neg_mul] using le_ceilInt (I.hi.num*fixedScale) I.hi.den

def add (I J : FixedInterval) : FixedInterval := ⟨I.lo+J.lo,I.hi+J.hi⟩
def sub (I J : FixedInterval) : FixedInterval := ⟨I.lo-J.hi,I.hi-J.lo⟩
def neg (I : FixedInterval) : FixedInterval := ⟨-I.hi,-I.lo⟩

theorem contains_add {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.add J).Contains (x+y) := by
  simpa only [Contains,add,Int.cast_add,mul_add] using ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩

theorem contains_sub {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.sub J).Contains (x-y) := by
  simpa only [Contains,sub,Int.cast_sub,mul_sub] using ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩

theorem contains_neg {I : FixedInterval} {x : ℝ} (h : I.Contains x) : I.neg.Contains (-x) := by
  simpa only [Contains,neg,Int.cast_neg,mul_neg] using ⟨neg_le_neg h.2,neg_le_neg h.1⟩

def absolute (I : FixedInterval) : FixedInterval := ⟨max 0 (max I.lo (-I.hi)),max (-I.lo) I.hi⟩

theorem contains_absolute {I : FixedInterval} {x : ℝ} (h : I.Contains x) : I.absolute.Contains |x| := by
  have hEq : |(fixedScale:ℝ)*x|=(fixedScale:ℝ)*|x| := by rw [abs_mul,abs_of_pos scale_positive]
  unfold Contains absolute
  push_cast
  rw [←hEq]
  exact ⟨max_le (abs_nonneg _) (max_le (h.1.trans (le_abs_self _)) ((neg_le_neg h.2).trans (neg_le_abs _))),
    abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans (by simpa using h.1),h.2.trans (le_max_right _ _)⟩⟩

private def productsLo (I J : FixedInterval) : ℤ :=
  min (min (I.lo*J.lo) (I.lo*J.hi)) (min (I.hi*J.lo) (I.hi*J.hi))

private def productsHi (I J : FixedInterval) : ℤ :=
  max (max (I.lo*J.lo) (I.lo*J.hi)) (max (I.hi*J.lo) (I.hi*J.hi))

def mul (I J : FixedInterval) : FixedInterval :=
  ⟨productsLo I J/fixedScale,-((-productsHi I J)/fixedScale)⟩

private theorem contains_products {I J : FixedInterval} {x y : ℝ}
    (hx : (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)) (hy : (J.lo:ℝ)≤y ∧ y≤(J.hi:ℝ)) :
    ((productsLo I J:ℤ):ℝ)≤x*y ∧ x*y≤((productsHi I J:ℤ):ℝ) := by
  have h (a : ℝ) : min (a*(J.lo:ℝ)) (a*(J.hi:ℝ))≤a*y ∧
      a*y≤max (a*(J.lo:ℝ)) (a*(J.hi:ℝ)) := by
    rcases le_total 0 a with ha | ha
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ha),
        (mul_le_mul_of_nonneg_left hy.2 ha).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ha),
        (mul_le_mul_of_nonpos_left hy.1 ha).trans (le_max_left _ _)⟩
  unfold productsLo productsHi
  push_cast
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans ((h _).1.trans (mul_le_mul_of_nonneg_right hx.1 hy)),
      (mul_le_mul_of_nonneg_right hx.2 hy).trans ((h _).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((h _).1.trans (mul_le_mul_of_nonpos_right hx.2 hy)),
      (mul_le_mul_of_nonpos_right hx.1 hy).trans ((h _).2.trans (le_max_left _ _))⟩

theorem contains_mul {I J : FixedInterval} {x y : ℝ} (h : I.Contains x) (k : J.Contains y) :
    (I.mul J).Contains (x*y) := by
  have H := contains_products h k
  have hE : ((fixedScale:ℝ)*x)*((fixedScale:ℝ)*y)=(fixedScale:ℝ)*((fixedScale:ℝ)*(x*y)) := by ring
  rw [hE] at H
  unfold Contains mul
  exact ⟨(floorInt_le _ _).trans ((div_le_iff₀ scale_positive).mpr (by simpa only [mul_comm] using H.1)),
    ((le_div_iff₀ scale_positive).mpr (by simpa only [mul_comm] using H.2)).trans (le_ceilInt _ _)⟩

def divPos (I J : FixedInterval) : FixedInterval :=
  let L := I.lo*fixedScale
  let U := -(I.hi*fixedScale)
  ⟨min (L/J.lo) (L/J.hi),max (-(U/J.lo)) (-(U/J.hi))⟩

theorem contains_divPos {I J : FixedInterval} {x y : ℝ}
    (h : I.Contains x) (k : J.Contains y) (hj : 0<J.lo) : (I.divPos J).Contains (x/y) := by
  have hl : (0:ℝ)<J.lo := by exact_mod_cast hj
  have hy : (0:ℝ)<(fixedScale:ℝ)*y := hl.trans_le k.1
  have hu : (0:ℝ)<J.hi := hy.trans_le k.2
  have hyl : (0:ℝ)<y := pos_of_mul_pos_right hy scale_positive.le
  have ratio (t : ℤ) (b : ℤ) (hp : 0<b) :
      (((t*fixedScale)/b:ℤ):ℝ)≤(fixedScale:ℝ)*(t:ℝ)/(b:ℝ) ∧
       (fixedScale:ℝ)*(t:ℝ)/(b:ℝ)≤(((-((-(t*fixedScale))/b)):ℤ):ℝ) := by
    have hb : (b.toNat:ℤ)=b := Int.toNat_of_nonneg hp.le
    have hL := floorInt_le (t*fixedScale) b.toNat
    have hU := le_ceilInt (t*fixedScale) b.toNat
    rw [hb] at hL hU
    have hb' : (b.toNat:ℝ)=(b:ℝ) := by exact_mod_cast hb
    push_cast at hL hU
    rw [hb',mul_comm (t:ℝ)] at hL hU
    exact ⟨hL,by simpa only [Int.cast_neg] using hU⟩
  have anti (a b c : ℝ) (ha : a≤0) (hb : 0<b) (hbc : b≤c) : a/b≤a/c := by
    have H := neg_le_neg (div_le_div_of_nonneg_left (neg_nonneg.mpr ha) hb hbc)
    simpa only [neg_div,neg_neg] using H
  have hL : min ((I.lo:ℝ)/(J.lo:ℝ)) ((I.lo:ℝ)/(J.hi:ℝ))≤x/y := by
    have hf : ((I.lo:ℝ)/((fixedScale:ℝ)*y))≤x/y := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((div_le_iff₀ scale_positive).mpr (by simpa [mul_comm] using h.1)) hyl.le
    rcases le_total 0 (I.lo:ℝ) with hpos | hneg
    · exact (min_le_right _ _).trans ((div_le_div_of_nonneg_left hpos hy k.2).trans hf)
    · exact (min_le_left _ _).trans ((anti _ _ _ hneg hl k.1).trans hf)
  have hU : x/y≤max ((I.hi:ℝ)/(J.lo:ℝ)) ((I.hi:ℝ)/(J.hi:ℝ)) := by
    have hf : x/y≤((I.hi:ℝ)/((fixedScale:ℝ)*y)) := by
      rw [div_mul_eq_div_div]
      exact div_le_div_of_nonneg_right ((le_div_iff₀ scale_positive).mpr (by simpa [mul_comm] using h.2)) hyl.le
    rcases le_total 0 (I.hi:ℝ) with hpos | hneg
    · exact hf.trans ((div_le_div_of_nonneg_left hpos hl k.1).trans (le_max_left _ _))
    · exact hf.trans ((anti _ _ _ hneg hy k.2).trans (le_max_right _ _))
  unfold Contains divPos
  push_cast
  have hs := scale_positive.le
  constructor
  · have H := mul_le_mul_of_nonneg_left hL hs
    rw [mul_min_of_nonneg _ _ hs] at H
    exact (min_le_min (by simpa only [mul_div_assoc] using (ratio I.lo J.lo hj).1)
      (by simpa only [mul_div_assoc] using (ratio I.lo J.hi (by exact_mod_cast hu)).1)).trans H
  · have H := mul_le_mul_of_nonneg_left hU hs
    rw [mul_max_of_nonneg _ _ hs] at H
    exact H.trans (max_le_max (by simpa only [mul_div_assoc,Int.cast_neg] using (ratio I.hi J.lo hj).2)
      (by simpa only [mul_div_assoc,Int.cast_neg] using (ratio I.hi J.hi (by exact_mod_cast hu)).2))

end FixedInterval


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def dyadicGridShift (i : Fin 67) : ℤ := (i.val:ℤ)-50

structure ExponentGrid (n : ℕ) where
  mantissas : PowerGrid n
  scales : Fin 67 → ℕ × ℕ

namespace ExponentGrid

def scaleCert {n : ℕ} (G : ExponentGrid n) (i : Fin 67) : PowerIntervalCertificate :=
  powerIntervalFromScaled ((2:ℚ)^dyadicGridShift i) (G.scales i)

def Valid {n : ℕ} (G : ExponentGrid n) (lo hi : ℚ) : Prop :=
  G.mantissas.Valid lo hi ∧ ∀ i,(G.scaleCert i).Valid ((2:ℚ)^dyadicGridShift i) lo hi

instance {n : ℕ} (G : ExponentGrid n) (lo hi : ℚ) : Decidable (G.Valid lo hi) := by
  unfold Valid
  infer_instance

def shiftIndex (k : ℤ) : Fin 67 :=
  ⟨min 66 (k+50).toNat,(Nat.min_le_left _ _).trans_lt (by decide)⟩

def CheckPoint (n : ℕ) (hn : 0<n) (x : ℚ) : Prop :=
  x=0 ∨ let c := mantissaCell n hn x
    c.Valid x ∧ dyadicGridShift (shiftIndex c.base.shift)=c.base.shift

instance (n : ℕ) (hn : 0<n) (x : ℚ) : Decidable (CheckPoint n hn x) := by
  unfold CheckPoint
  infer_instance

def scaleData {n : ℕ} (G : ExponentGrid n) (i : Fin 67) : FixedInterval :=
  let t := G.scales i
  ⟨t.1,t.2⟩

private theorem scaleData_is_cert {n : ℕ} (G : ExponentGrid n) (i : Fin 67) :
    (G.scaleData i).rational=(G.scaleCert i).values := by
  simp [scaleData,scaleCert,FixedInterval.rational,powerIntervalFromScaled,packedPowerScale,fixedScale]

def pointRange {n : ℕ} (G : ExponentGrid n) (hn : 0<n) (x : ℚ) : FixedInterval :=
  if x=0 then ⟨0,0⟩ else
    let c := mantissaCell n hn x
    (FixedInterval.fromRational (c.secant G.mantissas)).mul (G.scaleData (shiftIndex c.base.shift))

theorem pointRange_sound {n : ℕ} {G : ExponentGrid n} {x lo hi : ℚ} {q : ℝ}
    (hn : 0<n) (hx : CheckPoint n hn x) (hG : G.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (G.pointRange hn x).Contains ((x:ℝ)^q) := by
  unfold pointRange
  split_ifs with hz
  · have hq : 0<q := lt_of_lt_of_le (by exact_mod_cast hlo) hql
    simp [hz,Real.zero_rpow hq.ne',FixedInterval.Contains]
  · let c := mantissaCell n hn x
    let i := shiftIndex c.base.shift
    obtain ⟨hx₁,hx₂⟩ := hx.resolve_left hz
    have hC := FixedInterval.contains_fromRational
      (MantissaCell.secant_sound c hx₁ hG.1 hn hlo hql hqh hq₃)
    have hS' := PowerIntervalCertificate.sound (hG.2 i) hlo hql hqh
    rw [show dyadicGridShift i=c.base.shift from hx₂] at hS'
    push_cast at hS'
    have hS : (G.scaleData i).Contains (((2:ℝ)^c.base.shift)^q) := by
      apply FixedInterval.contains_iff.mp
      rw [scaleData_is_cert]
      exact hS'
    have hEq : (x:ℝ)=(c.mantissa:ℝ)*(2:ℝ)^c.base.shift := by
      rw [hx₁.1.2.2.2]
      simp [c,LogWitness.rational,MantissaCell.mantissa]
    have hm : (0:ℝ)≤c.mantissa := by unfold MantissaCell.mantissa; positivity
    rw [hEq,Real.mul_rpow hm (zpow_nonneg (by norm_num) _)]
    exact FixedInterval.contains_mul hC hS

def intervalRange {n : ℕ} (G : ExponentGrid n) (hn : 0<n) (x : RatInterval) : FixedInterval :=
  ⟨(G.pointRange hn x.lo).lo,(G.pointRange hn x.hi).hi⟩

theorem intervalRange_sound {n : ℕ} {G : ExponentGrid n} {x : RatInterval} {lo hi : ℚ} {q y : ℝ}
    (hn : 0<n) (hx : 0≤x.lo) (hy : x.Contains y) (hl : CheckPoint n hn x.lo)
    (hr : CheckPoint n hn x.hi) (hG : G.Valid lo hi)
    (hlo : 0<lo) (hql : (lo:ℝ)≤q) (hqh : q≤(hi:ℝ)) (hq₃ : q≤3) :
    (G.intervalRange hn x).Contains (y^q) := by
  have hq : (0:ℝ)≤q := (by exact_mod_cast hlo.le : (0:ℝ)≤lo).trans hql
  have hx' : (0:ℝ)≤x.lo := by exact_mod_cast hx
  have hL := pointRange_sound hn hl hG hlo hql hqh hq₃
  have hR := pointRange_sound hn hr hG hlo hql hqh hq₃
  have hS : (0:ℝ)≤fixedScale := by positivity
  exact ⟨hL.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx' hy.1 hq) hS),
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx'.trans hy.1) hy.2 hq) hS).trans hR.2⟩

end ExponentGrid


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CheckedInterval where
  fixed : FixedInterval
  ok : Bool

namespace CheckedInterval

def range (a : CheckedInterval) : RatInterval := a.fixed.rational
def Bounds (a : CheckedInterval) (x : ℝ) : Prop := a.ok=true → a.range.Contains x
def input (a : RatInterval) : CheckedInterval := ⟨FixedInterval.fromRational a,true⟩
def point (a : ℚ) : CheckedInterval := input (RatInterval.point a)

private theorem and_true {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  simpa only [Bool.and_eq_true] using h

instance : Add CheckedInterval := ⟨fun a b => ⟨a.fixed.add b.fixed,a.ok && b.ok⟩⟩
instance : Sub CheckedInterval := ⟨fun a b => ⟨a.fixed.sub b.fixed,a.ok && b.ok⟩⟩
instance : Mul CheckedInterval := ⟨fun a b => ⟨a.fixed.mul b.fixed,a.ok && b.ok⟩⟩
instance : Div CheckedInterval := ⟨fun a b => ⟨a.fixed.divPos b.fixed,(a.ok && b.ok) && decide (0<b.fixed.lo)⟩⟩

def absolute (a : CheckedInterval) : CheckedInterval := ⟨a.fixed.absolute,a.ok⟩
def square (a : CheckedInterval) : CheckedInterval := a.absolute*a.absolute

theorem input_bounds {I : RatInterval} {x : ℝ} (h : I.Contains x) : (input I).Bounds x :=
  fun _ => FixedInterval.contains_iff.mpr (FixedInterval.contains_fromRational h)
theorem point_bounds (a : ℚ) : (point a).Bounds (a:ℝ) := input_bounds (RatInterval.point_contains a)

private theorem fixed_bounds {a : CheckedInterval} {x : ℝ} (h : a.Bounds x) (ha : a.ok=true) : a.fixed.Contains x :=
  FixedInterval.contains_iff.mp (h ha)

theorem add_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a+b).Bounds (x+y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_add (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem sub_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a-b).Bounds (x-y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_sub (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem mul_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a*b).Bounds (x*y) := by
  intro h
  have hh := and_true h
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_mul (fixed_bounds ha hh.1) (fixed_bounds hb hh.2))

theorem div_bounds {a b : CheckedInterval} {x y : ℝ} (ha : a.Bounds x) (hb : b.Bounds y) :
    (a/b).Bounds (x/y) := by
  intro h
  have hh := and_true h
  have hh' := and_true hh.1
  exact FixedInterval.contains_iff.mpr (FixedInterval.contains_divPos (fixed_bounds ha hh'.1)
    (fixed_bounds hb hh'.2) (of_decide_eq_true hh.2))

theorem absolute_bounds {a : CheckedInterval} {x : ℝ} (ha : a.Bounds x) :
    a.absolute.Bounds |x| :=
  fun h => FixedInterval.contains_iff.mpr (FixedInterval.contains_absolute (fixed_bounds ha h))

theorem square_bounds {a : CheckedInterval} {x : ℝ} (ha : a.Bounds x) : a.square.Bounds (x^2) := by
  simpa only [square,←pow_two,sq_abs] using mul_bounds (absolute_bounds ha) (absolute_bounds ha)

def power {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (a : CheckedInterval) : CheckedInterval :=
  ⟨grid.intervalRange hn a.range,((a.ok && decide (0≤a.range.lo)) &&
    decide (ExponentGrid.CheckPoint n hn a.range.lo)) && decide (ExponentGrid.CheckPoint n hn a.range.hi)⟩

theorem power_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi : ℚ} {p x : ℝ} {a : CheckedInterval}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤p) (hh : p≤(hi:ℝ))
    (h3 : p≤3) (ha : a.Bounds x) : (power grid hn a).Bounds (x^p) := by
  intro h
  have r := and_true h
  have l := and_true r.1
  have a' := and_true l.1
  exact FixedInterval.contains_iff.mpr
    (ExponentGrid.intervalRange_sound hn (of_decide_eq_true a'.2) (ha a'.1)
      (of_decide_eq_true l.2) (of_decide_eq_true r.2) hg hlo hl hh h3)

def signedEnd {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (t : ℚ) : CheckedInterval :=
  let I := grid.pointRange hn |t|
  ⟨if 0≤t then I else I.neg,decide (ExponentGrid.CheckPoint n hn |t|)⟩

theorem signedEnd_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi t : ℚ} {q : ℝ}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ))
    (h3 : q-1≤3) : (signedEnd grid hn t).Bounds (signedMoment q (t:ℝ)) := by
  intro h
  have H := ExponentGrid.pointRange_sound (G:=grid) hn (of_decide_eq_true h) hg hlo hl hh h3
  apply FixedInterval.contains_iff.mpr
  unfold signedEnd signedMoment
  by_cases ht : 0≤t
  · have ht' : (0:ℝ)≤t := by exact_mod_cast ht
    simp only [if_pos ht,if_pos ht']
    simpa only [abs_of_nonneg ht] using H
  · have ht' : ¬(0:ℝ)≤t := by exact_mod_cast ht
    simp only [if_neg ht,if_neg ht']
    simpa only [abs_of_neg (lt_of_not_ge ht),Rat.cast_neg] using FixedInterval.contains_neg H

def signed {n : ℕ} (grid : ExponentGrid n) (hn : 0<n) (a : CheckedInterval) : CheckedInterval :=
  let L := signedEnd grid hn a.range.lo
  let R := signedEnd grid hn a.range.hi
  ⟨⟨L.fixed.lo,R.fixed.hi⟩,(a.ok && L.ok) && R.ok⟩

theorem signed_bounds {n : ℕ} {grid : ExponentGrid n} {lo hi : ℚ} {q x : ℝ} {a : CheckedInterval}
    (hn : 0<n) (hg : grid.Valid lo hi) (hlo : 0<lo) (hl : (lo:ℝ)≤q-1) (hh : q-1≤(hi:ℝ))
    (h3 : q-1≤3) (hq : 1≤q) (ha : a.Bounds x) : (signed grid hn a).Bounds (signedMoment q x) := by
  intro h
  have r := and_true h
  have l := and_true r.1
  have H := ha l.1
  have LL := signedEnd_bounds hn hg hlo hl hh h3 l.2
  have RR := signedEnd_bounds hn hg hlo hl hh h3 r.2
  have M := signedMoment_mono hq
  exact ⟨LL.1.trans (M H.1),(M H.2).trans RR.2⟩

end CheckedInterval

end HlawkaSchatten.Threshold
end

section
open Filter Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

private abbrev ZeroQuery := (ℝ × (Fin 3 → ℝ)) × (Fin 3 → ℝ)

def zeroCoefficients (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (r : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (1-r)*u i+r*β u i

noncomputable def zeroTrial (q : ℝ) (p : ZeroQuery) (s : ℝ) : ℝ :=
  p.1.1*moment q ((∑ i,p.2 i)-s)+(1-p.1.1)*(∑ i,p.1.2 i*moment q (p.2 i-s))

noncomputable def zeroBudget (q : ℝ) (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ZeroQuery) : ℝ :=
  ∑ i,zeroCoefficients β p.1.1 p.1.2 i*moment q (p.2 i)

private def zeroShellGood (q : ℝ) (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ZeroQuery) : Prop :=
  (∀ i,0≤zeroCoefficients β p.1.1 p.1.2 i) ∧
    (0≤p.1.1 → ∃ s,zeroTrial q p s≤zeroBudget q β p)

private theorem zeroTrial_is_ray {q r s : ℝ} {u x : Fin 3 → ℝ} :
    (∑ i,halfRayWeights r u i * moment q ((signCenters (x 0) (x 1) (x 2) i-
      (-(∑ j,x j)+2*s))/2))=zeroTrial q ((r,u),x) s := by
  have hr (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(-(∑ j,x j)+2*s))/2 =
      (Fin.cons ((∑ j,x j)-s) (fun j => x j-s) : Fin 4 → ℝ) i := by
    fin_cases i <;> simp only [Fin.sum_univ_three] <;>
      first
      | change (x 0+x 1+x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 0+x 1+x 2-s; ring
      | change (x 0-x 1-x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 0-s; ring
      | change (-x 0+x 1-x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 1-s; ring
      | change (-x 0-x 1+x 2-(-(x 0+x 1+x 2)+2*s))/2 = x 2-s; ring
  simp_rw [hr]
  rw [Fin.sum_univ_succ]
  simp only [zeroTrial,halfRayWeights,Fin.cons_zero,Fin.cons_succ,Finset.mul_sum,mul_assoc]

private theorem zeroTrial_derivative {q : ℝ} {u x : Fin 3 → ℝ} (hq : 1<q) :
    HasDerivAt (zeroTrial q ((0,u),x)) (-(q*(∑ i,u i*signedMoment q (x i)))) 0 := by
  have H := hasDerivAt_momentRayValue hq u x (fun _ => (-1:ℝ)) 0
  unfold momentRayValue momentRaySlope at H
  convert H using 1
  · funext s
    simp [zeroTrial,sub_eq_add_neg]
  · simp only [zero_mul,add_zero,mul_neg,mul_one,Finset.sum_neg_distrib,neg_inj]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem zeroShell_point {q : ℝ} {β : (Fin 3 → ℝ) → Fin 3 → ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hβ : Continuous β) (hu : ∀ i,0<u i)
    (hFirst : (∑ i,u i*signedMoment q (x i))=0 →
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i)) :
    (((0,u),x) : ZeroQuery) ∈ interior {p | zeroShellGood q β p} := by
  let z : ZeroQuery := ((0,u),x)
  apply mem_interior_iff_mem_nhds.mpr
  have hm : Continuous (moment q) := by
    unfold moment
    exact (Real.continuous_rpow_const (zero_lt_one.trans hq).le).comp continuous_abs
  have hβi (i : Fin 3) : Continuous (fun p : ZeroQuery => β p.1.2 i) :=
    (continuous_apply i).comp (hβ.comp continuous_fst.snd)
  have ha (i : Fin 3) : Continuous (fun p : ZeroQuery => zeroCoefficients β p.1.1 p.1.2 i) := by
    unfold zeroCoefficients
    fun_prop
  have hPos (i : Fin 3) : ∀ᶠ p : ZeroQuery in 𝓝 z, 0<zeroCoefficients β p.1.1 p.1.2 i := by
    have hZero : ContinuousAt (fun _ : ZeroQuery => (0:ℝ)) z := continuousAt_const
    exact hZero.eventually_lt (ha i).continuousAt (by simpa [z,zeroCoefficients] using hu i)
  by_cases hEq : (∑ i,u i*signedMoment q (x i))=0
  · have hInner : Continuous (fun p : ZeroQuery => moment q (∑ i,p.2 i)) := hm.comp (by fun_prop)
    have hOuter : Continuous (fun p : ZeroQuery => ∑ i,β p.1.2 i*moment q (p.2 i)) := by fun_prop
    have hAt : moment q (∑ i,z.2 i)<∑ i,β z.1.2 i*moment q (z.2 i) := hFirst hEq
    have hOrder := hInner.continuousAt.eventually_lt hOuter.continuousAt hAt
    filter_upwards [eventually_all.mpr hPos,hOrder] with p hP hV
    refine ⟨fun i => (hP i).le,fun hr => ⟨0,?_⟩⟩
    unfold zeroTrial zeroBudget zeroCoefficients
    simp only [sub_zero,add_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
    have H := mul_le_mul_of_nonneg_left hV.le hr
    linarith only [H]
  · obtain ⟨s,hs⟩ := strict_improvement_of_derivative (zeroTrial_derivative hq)
      (neg_ne_zero.mpr (mul_ne_zero (zero_lt_one.trans hq).ne' hEq))
    have hF : Continuous (fun p => zeroTrial q p s) := by unfold zeroTrial; fun_prop
    have hB : Continuous (zeroBudget q β) := by unfold zeroBudget; fun_prop
    have he : zeroTrial q z 0 = zeroBudget q β z := by simp [zeroTrial,zeroBudget,zeroCoefficients,z]
    have hh : zeroTrial q z s < zeroBudget q β z := hs.trans_eq he
    filter_upwards [eventually_all.mpr hPos,hF.continuousAt.eventually_lt hB.continuousAt hh] with p hP hV
    exact ⟨fun i => (hP i).le,fun _ => ⟨s,hV.le⟩⟩

/-- A strict first variation on the stationary rays gives a positive-width neighborhood of a compact zero-face region. -/
theorem zero_scalar_shell {q : ℝ} (hq : 1<q) {U : Set (Fin 3 → ℝ)} (hU : IsCompact U)
    (hu : ∀ u∈U, (∑ i,u i=1) ∧ ∀ i,0<u i)
    (β : (Fin 3 → ℝ) → Fin 3 → ℝ) (hβ : Continuous β) (hSum : ∀ u∈U,∑ i,β u i≤1)
    (hFirst : ∀ u∈U, ∀ x∈halfNormalized, (∑ i,u i*signedMoment q (x i))=0 →
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i)) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ (r : ℝ) (u : Fin 3 → ℝ),
      0≤r → r≤δ → u∈U → ScalarBudget q (halfRayWeights r u) 1 := by
  let K : Set ZeroQuery := (Icc (0:ℝ) (1/4) ×ˢ U) ×ˢ halfNormalized
  let G : Set ZeroQuery := interior {p | zeroShellGood q β p}
  let bad := K ∩ Gᶜ
  have hC : IsCompact bad := ((isCompact_Icc.prod hU).prod halfNormalized_compact).inter_right
    isOpen_interior.isClosed_compl
  have hPos (p : ZeroQuery) (hp : p∈bad) : 0<p.1.1 := by
    have hne : p.1.1≠0 := by
      intro he
      have hGood := zeroShell_point hq hβ (hu p.1.2 hp.1.1.2).2 (hFirst p.1.2 hp.1.1.2 p.2 hp.1.2)
      have eq : p=(((0,p.1.2),p.2) : ZeroQuery) := by
        rcases p with ⟨⟨r,u⟩,x⟩
        change r=0 at he
        subst r
        rfl
      exact hp.2 (eq.symm ▸ hGood)
    exact lt_of_le_of_ne hp.1.1.1.1 hne.symm
  have hR : Continuous (fun p : ZeroQuery => p.1.1) := continuous_fst.fst
  obtain ⟨d,hd,hMin⟩ := hC.exists_forall_le' hR.continuousOn hPos
  let δ : ℝ := min (1/4) (d/2)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ≤1/4 := min_le_left _ _
  have hδ₂ : δ≤d/2 := min_le_right _ _
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro r u hr₀ hr huU
  have hGood (x : Fin 3 → ℝ) (hx : x∈halfNormalized) : zeroShellGood q β ((r,u),x) := by
    have hG : (((r,u),x) : ZeroQuery)∈G := by
      by_contra hn
      have H := hMin ((r,u),x) ⟨⟨⟨⟨hr₀,hr.trans hδ₁⟩,huU⟩,hx⟩,hn⟩
      change d≤r at H
      linarith only [H,hr,hδ₂,hd]
    have hSub : G ⊆ {p : ZeroQuery | zeroShellGood q β p} := interior_subset
    exact hSub hG
  have hone : (fun _ : Fin 3 => (1:ℝ))∈halfNormalized :=
    ⟨⟨fun _ => by norm_num,fun _ => le_rfl⟩,mem_iUnion.mpr ⟨0,rfl⟩⟩
  refine ⟨zeroCoefficients β r u,(hGood _ hone).1,?_,?_⟩
  · simp only [zeroCoefficients,Finset.sum_add_distrib,←Finset.mul_sum,(hu u huU).1,mul_one]
    have H := mul_le_mul_of_nonneg_left (hSum u huU) hr₀
    linarith only [H]
  · intro x
    by_cases hx : x=0
    · subst x
      have hZero (i : Fin 4) : signCenters (0:ℝ) 0 0 i=0 := by
        fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
      exact ⟨0,by simp [moment,hZero,Real.zero_rpow (zero_lt_one.trans hq).ne']⟩
    obtain ⟨a,main,y,z,hy,hz,hx⟩ := ray_normalize x hx
    have hb := rayPoint_mem_same_interval (main:=main) (by norm_num : (-1:ℝ)≤1) le_rfl
      (abs_le.mp hy) (abs_le.mp hz)
    have hOne : rayPoint main y z main=1 := by fin_cases main <;> rfl
    have hNorm : rayPoint main y z∈halfNormalized :=
      ⟨⟨fun i => (hb i).1,fun i => (hb i).2⟩,mem_iUnion.mpr ⟨main,hOne⟩⟩
    obtain ⟨s,hs⟩ := (hGood _ hNorm).2 hr₀
    let shift := -(∑ i,rayPoint main y z i)+2*s
    have H : RayBudget q (halfRayWeights r u) (zeroCoefficients β r u) (rayPoint main y z) shift := by
      unfold RayBudget shift
      rw [zeroTrial_is_ray]
      exact hs
    exact ⟨a*shift,hx.symm ▸ H.scale a⟩


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def faceWeights (a b : ℝ) : Fin 3 → ℝ := ![a,b,1-a-b]
def faceDirection (a b : ℝ) : Fin 3 → ℝ := ![a,b,-a-b]

def faceCentered (u : Fin 3 → ℝ) (i : Fin 3) : ℝ := 3*u i-1
def faceQuadratic (u : Fin 3 → ℝ) : ℝ := ∑ i,(faceCentered u i)^2
def faceQuadraticSlope (u du : Fin 3 → ℝ) : ℝ := 6*(∑ i,faceCentered u i*du i)

noncomputable def cubicFaceBudget (c1 c3 c2 : ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  1/3+(c1+c3*faceQuadratic u)*faceCentered u i+c2*((faceCentered u i)^2-faceQuadratic u/3)

noncomputable def cubicFaceSlope (c1 c3 c2 : ℝ) (u du : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (c1+c3*faceQuadratic u)*(3*du i)+c3*faceQuadraticSlope u du*faceCentered u i+
    c2*(6*faceCentered u i*du i-faceQuadraticSlope u du/3)

theorem cubicFaceBudget_mass {u : Fin 3 → ℝ} (hu : ∑ i,u i=1) (c1 c3 c2 : ℝ) :
    ∑ i,cubicFaceBudget c1 c3 c2 u i=1 := by
  have hZ : ∑ i,faceCentered u i=0 := by
    simp [Fin.sum_univ_three,faceCentered] at hu ⊢
    linarith only [hu]
  unfold cubicFaceBudget
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,hZ,mul_zero,add_zero]
  change (∑ _ : Fin 3,(1:ℝ)/3)+c2*((∑ i,(faceCentered u i)^2)-(∑ _ : Fin 3,faceQuadratic u/3))=1
  simp only [Fin.sum_univ_three,faceQuadratic]
  ring

theorem cubicFaceBudget_continuous (c1 c3 c2 : ℝ) : Continuous (cubicFaceBudget c1 c3 c2) := by
  apply continuous_pi
  intro i
  simp only [cubicFaceBudget,faceQuadratic,faceCentered]
  fun_prop

theorem hasDerivAt_cubicFaceBudget {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {s : ℝ}
    (hu : ∀ i,HasDerivAt (fun t => u t i) (du i) s) (c1 c3 c2 : ℝ) (i : Fin 3) :
    HasDerivAt (fun t => cubicFaceBudget c1 c3 c2 (u t) i)
      (cubicFaceSlope c1 c3 c2 (u s) du i) s := by
  have hZ (j : Fin 3) : HasDerivAt (fun t => faceCentered (u t) j) (3*du j) s := by
    unfold faceCentered
    exact ((hu j).const_mul 3).sub_const 1
  have hQ : HasDerivAt (fun t => faceQuadratic (u t)) (faceQuadraticSlope (u s) du) s := by
    unfold faceQuadratic faceQuadraticSlope
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum (u:=Finset.univ)
    intro j _
    convert (hZ j).pow 2 using 1 <;> first | rfl | simp <;> ring
  have h := (((hQ.const_mul c3).const_add c1).mul (hZ i)).const_add ((1:ℝ)/3)
  have h' := (((hZ i).pow 2).sub (hQ.div_const 3)).const_mul c2
  convert h.add h' using 1 <;> first | rfl | unfold cubicFaceSlope; simp; ring

noncomputable def variationR (q : ℝ) : ℝ := 1/(q-1)
noncomputable def variationP (q : ℝ) : ℝ := variationR q+1

theorem variationR_gt_one {q : ℝ} (h₁ : 1<q) (h₂ : q<2) : 1<variationR q := by
  unfold variationR
  apply (lt_div_iff₀ (sub_pos.mpr h₁)).mpr
  linarith only [h₂]

theorem variationP_eq {q : ℝ} (hq : 1<q) : q*variationR q=variationP q := by
  unfold variationP variationR
  field_simp [sub_ne_zero.mpr hq.ne']
  ring

noncomputable def firstVariationU (u : Fin 3 → ℝ) (i j : Fin 3) (t : ℝ) : ℝ := t*u i/u j
noncomputable def firstVariationV (u : Fin 3 → ℝ) (i k : Fin 3) (t : ℝ) : ℝ := (1-t)*u i/u k

noncomputable def variationMargin (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let β := cubicFaceBudget c1 c3 c2 u
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def firstVariationU_slope (u du : Fin 3 → ℝ) (i j : Fin 3) (t dt : ℝ) : ℝ :=
  (dt*u i+t*du i-firstVariationU u i j t*du j)/u j
noncomputable def firstVariationV_slope (u du : Fin 3 → ℝ) (i k : Fin 3) (t dt : ℝ) : ℝ :=
  ((-dt)*u i+(1-t)*du i-firstVariationV u i k t*du k)/u k

noncomputable def variationSlope (q c1 c3 c2 : ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let β := cubicFaceBudget c1 c3 c2 u
  let dβ := cubicFaceSlope c1 c3 c2 u du
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

noncomputable def faceMarginWith (q : ℝ) (β : Fin 3 → ℝ) (i j k : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

noncomputable def faceSlopeWith (q : ℝ) (β dβ : Fin 3 → ℝ) (i j k : Fin 3)
    (u du : Fin 3 → ℝ) (t dt : ℝ) : ℝ :=
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  let X := U^(variationR q)+V^(variationR q)-1
  let φ := signedMoment q X
  let fU := variationP q*(β j*U-φ)*U^(variationR q-1)
  let fV := variationP q*(β k*V-φ)*V^(variationR q-1)
  dβ i+dβ j*U^(variationP q)+dβ k*V^(variationP q)+
    fU*firstVariationU_slope u du i j t dt+fV*firstVariationV_slope u du i k t dt

theorem hasDerivAt_faceMarginWith {q : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    {β : ℝ → Fin 3 → ℝ} {dβ : Fin 3 → ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hβ : ∀ i, HasDerivAt (fun t' => β t' i) (dβ i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => faceMarginWith q (β z) i j k (u z) (t z))
      (faceSlopeWith q (β s) dβ i j k (u s) du (t s) dt) s := by
  let r := variationR q
  let p := variationP q
  let U (z : ℝ) := firstVariationU (u z) i j (t z)
  let V (z : ℝ) := firstVariationV (u z) i k (t z)
  let dU := firstVariationU_slope (u s) du i j (t s) dt
  let dV := firstVariationV_slope (u s) du i k (t s) dt
  let X (z : ℝ) := (U z)^r+(V z)^r-1
  have hj := (hWeights j).ne'
  have hk := (hWeights k).ne'
  have hDU : HasDerivAt U dU s := by
    have H := (hT.mul (hU i)).div (hU j) hj
    convert H using 1 <;> first | rfl |
      unfold dU firstVariationU_slope firstVariationU; simp only [Pi.mul_apply]; field_simp [hj] <;> ring
  have hDV : HasDerivAt V dV s := by
    have hT' := (hasDerivAt_const s (1:ℝ)).sub hT
    have H := (hT'.mul (hU i)).div (hU k) hk
    convert H using 1 <;> first | rfl |
      unfold dV firstVariationV_slope firstVariationV; simp only [Pi.mul_apply,Pi.sub_apply]; field_simp [hk] <;> ring
  have hr : 1<r := variationR_gt_one hq hq₂
  have hp : 1≤p := by change 1≤r+1; linarith only [hr]
  have hpEq : q*r=p := variationP_eq hq
  have U₀ : 0≤U s := div_nonneg (mul_nonneg ht0 (hWeights i).le) (hWeights j).le
  have V₀ : 0≤V s := div_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (hWeights i).le) (hWeights k).le
  have lift {f : ℝ → ℝ} {df e : ℝ} (h : HasDerivAt f df s) (he : 1≤e) :
      HasDerivAt (fun z => (f z)^e) (e*(f s)^(e-1)*df) s :=
    (Real.hasDerivAt_rpow_const (p:=e) (Or.inr he)).comp s h
  have hX := ((lift hDU hr.le).add (lift hDV hr.le)).sub_const 1
  have hMX := (hasDerivAt_moment hq (X s)).comp s hX
  have hfull := (((hβ i).add ((hβ j).mul (lift hDU hp))).add ((hβ k).mul (lift hDV hp))).sub hMX
  have power {x : ℝ} (hx : 0≤x) : x^(p-1)=x*x^(r-1) := by
    have e : p-1=(1:ℝ)+(r-1) := by change r+1-1=1+(r-1); ring
    rw [e,Real.rpow_add' hx (by linarith only [hr]),Real.rpow_one]
  convert hfull using 1 <;> first | rfl | skip
  change _ = dβ i+(dβ j*(U s)^p+β s j*(p*(U s)^(p-1)*dU))+
    (dβ k*(V s)^p+β s k*(p*(V s)^(p-1)*dV))-
    q*signedMoment q (X s)*(r*(U s)^(r-1)*dU+r*(V s)^(r-1)*dV)
  rw [power U₀,power V₀]
  change dβ i+dβ j*(U s)^p+dβ k*(V s)^p+
      p*(β s j*U s-signedMoment q (X s))*(U s)^(r-1)*dU+
      p*(β s k*V s-signedMoment q (X s))*(V s)^(r-1)*dV = _
  linear_combination -((U s)^(r-1)*dU+(V s)^(r-1)*dV)*signedMoment q (X s)*hpEq.symm

theorem hasDerivAt_variationMargin {q c1 c3 c2 : ℝ} {i j k : Fin 3}
    {u : ℝ → Fin 3 → ℝ} {du : Fin 3 → ℝ} {t : ℝ → ℝ} {dt s : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hU : ∀ i, HasDerivAt (fun t' => u t' i) (du i) s)
    (hT : HasDerivAt t dt s) (hWeights : ∀ i,0<u s i) (ht0 : 0≤t s) (ht1 : t s≤1) :
    HasDerivAt (fun z => variationMargin q c1 c3 c2 i j k (u z) (t z))
      (variationSlope q c1 c3 c2 i j k (u s) du (t s) dt) s :=
  hasDerivAt_faceMarginWith hq hq₂ hU (hasDerivAt_cubicFaceBudget hU c1 c3 c2) hT hWeights ht0 ht1


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

def faceChartSecond (i : Fin 3) : Fin 3 := ![1,0,0] i
def faceChartThird (i : Fin 3) : Fin 3 := ![2,2,1] i

theorem faceChart_sum (i : Fin 3) (x : Fin 3 → ℝ) :
    ∑ l,x l=x i+x (faceChartSecond i)+x (faceChartThird i) := by
  fin_cases i <;> simp [Fin.sum_univ_three,faceChartSecond,faceChartThird,Matrix.cons_val_two] <;> ring

private theorem signedMoment_face_zero {q : ℝ} (hq : 1<q) : signedMoment q 0=0 := by
  simp [signedMoment,Real.zero_rpow (sub_ne_zero.mpr hq.ne')]

private theorem signedMoment_face_neg {q : ℝ} (hq : 1<q) (x : ℝ) :
    signedMoment q (-x)=-signedMoment q x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [signedMoment,signedMoment,if_pos (neg_nonneg.mpr h.le),if_neg (not_le.mpr h),neg_neg]
  · simp [signedMoment_face_zero hq]
  · rw [signedMoment,signedMoment,if_neg (not_le.mpr (neg_neg_of_pos h)),if_pos h.le,neg_neg]

private theorem stationary_has_negative {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ i,x i<0 := by
  by_contra! hn
  have Hp (i : Fin 3) : 0≤u i*signedMoment q (x i) := mul_nonneg (hu i).le
    (by rw [signedMoment,if_pos (hn i)]; exact Real.rpow_nonneg (hn i) _)
  apply hx
  funext i
  have hIsZero : u i*signedMoment q (x i)=0 := by
    have H := Finset.single_le_sum (f:=fun j => u j*signedMoment q (x j))
      (fun j _ => Hp j) (Finset.mem_univ i)
    rw [he] at H
    exact le_antisymm H (Hp i)
  have hi := (mul_eq_zero.mp hIsZero).resolve_left (hu i).ne'
  exact (signedMoment_strictMono hq).injective (hi.trans (signedMoment_face_zero hq).symm)

private theorem stationary_has_positive {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ i,0<x i := by
  have hn : -x≠0 := by simpa using hx
  have hs : (∑ i,u i*signedMoment q ((-x) i))=0 := by
    simp only [Pi.neg_apply,signedMoment_face_neg hq,mul_neg,Finset.sum_neg_distrib,he,neg_zero]
  obtain ⟨i,hi⟩ := stationary_has_negative hq hu hn hs
  exact ⟨i,neg_neg_iff_pos.mp hi⟩

private theorem stationary_face_signs {q : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0) :
    ∃ (negate : Bool) (i : Fin 3), let y := if negate then -x else x
      y i<0 ∧ 0≤y (faceChartSecond i) ∧ 0≤y (faceChartThird i) := by
  obtain ⟨j,hj⟩ := stationary_has_negative hq hu hx he
  obtain ⟨k,hk⟩ := stationary_has_positive hq hu hx he
  have hp : 0<x 0 ∨ 0<x 1 ∨ 0<x 2 := by
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr hk)
  by_cases h0 : x 0<0
  · by_cases h1 : x 1<0
    · have h2 : 0<x 2 := by rcases hp with hp | hp | hp <;> linarith only [hp,h0,h1]
      exact ⟨true,2,neg_neg_of_pos h2,neg_nonneg.mpr h0.le,neg_nonneg.mpr h1.le⟩
    · by_cases h2 : x 2<0
      · have h1' : 0<x 1 := by rcases hp with hp | hp | hp <;> linarith only [hp,h0,h2]
        exact ⟨true,1,neg_neg_of_pos h1',neg_nonneg.mpr h0.le,neg_nonneg.mpr h2.le⟩
      · exact ⟨false,0,h0,le_of_not_gt h1,le_of_not_gt h2⟩
  · by_cases h1 : x 1<0
    · by_cases h2 : x 2<0
      · have h0' : 0<x 0 := by rcases hp with hp | hp | hp <;> linarith only [hp,h1,h2]
        exact ⟨true,0,neg_neg_of_pos h0',neg_nonneg.mpr h1.le,neg_nonneg.mpr h2.le⟩
      · exact ⟨false,1,h1,le_of_not_gt h0,le_of_not_gt h2⟩
    · have h2 : x 2<0 := by fin_cases j <;> first | exact hj | contradiction
      exact ⟨false,2,h2,le_of_not_gt h0,le_of_not_gt h1⟩

/-- First-variation margin on a stationary sign chart with an arbitrary budget witness. -/
noncomputable def faceChartMargin (q : ℝ) (β : Fin 3 → ℝ) (i : Fin 3)
    (u : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let j := faceChartSecond i
  let k := faceChartThird i
  let U := firstVariationU u i j t
  let V := firstVariationV u i k t
  β i+β j*U^(variationP q)+β k*V^(variationP q)-moment q (U^(variationR q)+V^(variationR q)-1)

private theorem variationMargin_on_face_ray {q : ℝ} {β u x : Fin 3 → ℝ} {i : Fin 3}
    (hq : 1<q) (hu : ∀ l,0<u l)
    (he : (∑ l,u l*signedMoment q (x l))=0) (hi : x i<0)
    (hj : 0≤x (faceChartSecond i)) (hk : 0≤x (faceChartThird i))
    (hMargin : ∀ t∈Icc (0:ℝ) 1,0<faceChartMargin q β i u t) :
    moment q (∑ l,x l)<∑ l,β l*moment q (x l) := by
  let j := faceChartSecond i
  let k := faceChartThird i
  let d := -x i
  have hd : 0<d := neg_pos.mpr hi
  have hD : 0<d^(q-1) := Real.rpow_pos_of_pos hd _
  have hE (l : Fin 3) (hl : 0≤x l) : signedMoment q (x l)=d^(q-1)*(x l/d)^(q-1) := by
    rw [signedMoment,if_pos hl,←Real.mul_rpow hd.le (div_nonneg hl hd.le)]
    rw [mul_div_cancel₀ (x l) hd.ne']
  have hI : signedMoment q (x i)= -(d^(q-1)) := by rw [signedMoment,if_neg (not_le.mpr hi)]
  have hBase : u j*(x j/d)^(q-1)+u k*(x k/d)^(q-1)=u i := by
    have H := he
    rw [faceChart_sum i,hI,hE j hj,hE k hk] at H
    apply mul_left_cancel₀ hD.ne'
    linear_combination H
  let t := u j*(x j/d)^(q-1)/u i
  have hT : t∈Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg (mul_nonneg (hu j).le (Real.rpow_nonneg (div_nonneg hj hd.le) _)) (hu i).le,
      (div_le_one (hu i)).mpr ?_⟩
    have H := mul_nonneg (hu k).le (Real.rpow_nonneg (div_nonneg hk hd.le) (q-1))
    linarith only [hBase,H]
  have hU : firstVariationU u i j t=(x j/d)^(q-1) := by
    unfold firstVariationU t
    field_simp [(hu i).ne',(hu j).ne']
  have hV : firstVariationV u i k t=(x k/d)^(q-1) := by
    unfold firstVariationV t
    field_simp [(hu i).ne',(hu k).ne']
    linarith only [hBase]
  have hInv : (q-1)*variationR q=1 := by
    unfold variationR
    field_simp [sub_ne_zero.mpr hq.ne']
  have hRecover (l : Fin 3) (hl : 0≤x l) :
      ((x l/d)^(q-1))^(variationR q)=x l/d := by
    rw [←Real.rpow_mul (div_nonneg hl hd.le),hInv,Real.rpow_one]
  have hLift (v : ℝ) (hv : 0≤v) : v^(variationP q)=(v^(variationR q))^q := by
    rw [←Real.rpow_mul hv,mul_comm,variationP_eq hq]
  have hScale (s : ℝ) : moment q (d*s)=d^q*moment q s := by
    simp only [moment,abs_mul,abs_of_pos hd,Real.mul_rpow hd.le (abs_nonneg s)]
  have hRatioMoment (l : Fin 3) (hl : 0≤x l) :
      d^q*((x l/d)^(q-1))^(variationP q)=moment q (x l) := by
    rw [hLift _ (Real.rpow_nonneg (div_nonneg hl hd.le) _),hRecover l hl,
      ←abs_of_nonneg (div_nonneg hl hd.le)]
    change d^q*moment q (x l/d)=moment q (x l)
    rw [←hScale,mul_div_cancel₀ _ hd.ne']
  have hM := hMargin t hT
  unfold faceChartMargin at hM
  dsimp only at hM
  rw [hU,hV,hRecover j hj,hRecover k hk] at hM
  have H := mul_pos (Real.rpow_pos_of_pos hd q) hM
  have hTerm (l : Fin 3) (hl : 0≤x l) :
      d^q*(β l*((x l/d)^(q-1))^(variationP q)) =
        β l*moment q (x l) := by
    rw [←mul_assoc,mul_comm (d^q) (β l),mul_assoc,hRatioMoment l hl]
  rw [mul_sub,mul_add,mul_add,hTerm j hj,hTerm k hk,←hScale] at H
  have hsum : d*(x j/d+x k/d-1)=∑ l,x l := by
    rw [mul_sub,mul_add,mul_div_cancel₀ (x j) hd.ne',mul_div_cancel₀ (x k) hd.ne',mul_one,faceChart_sum i]
    dsimp only [d]
    ring
  rw [hsum] at H
  have hxI : moment q (x i)=d^q := by unfold moment d; rw [abs_of_neg hi]
  rw [faceChart_sum i (fun l => β l*moment q (x l)),hxI]
  simpa only [mul_comm (d^q) (β i)] using sub_pos.mp H

theorem first_variation_of_charts {q : ℝ} {β u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0)
    (hChart : ∀ (i : Fin 3) (t : ℝ),t∈Icc (0:ℝ) 1 →
      0<faceChartMargin q β i u t) :
    moment q (∑ i,x i)<∑ i,β i*moment q (x i) := by
  obtain ⟨negate,i,hi,hj,hk⟩ := stationary_face_signs hq hu hx he
  cases negate
  · exact variationMargin_on_face_ray hq hu he hi hj hk (hChart i)
  · have hs : (∑ i,u i*signedMoment q ((-x) i))=0 := by
      simp only [Pi.neg_apply,signedMoment_face_neg hq,mul_neg,Finset.sum_neg_distrib,he,neg_zero]
    have H := variationMargin_on_face_ray hq hu hs hi hj hk (hChart i)
    simpa only [Pi.neg_apply,Finset.sum_neg_distrib,moment_even] using H

theorem cubic_first_variation_of_charts {q c1 c3 c2 : ℝ} {u x : Fin 3 → ℝ}
    (hq : 1<q) (hu : ∀ i,0<u i) (hx : x≠0) (he : (∑ i,u i*signedMoment q (x i))=0)
    (hChart : ∀ (i : Fin 3) (t : ℝ),t∈Icc (0:ℝ) 1 →
      0<variationMargin q c1 c3 c2 i (faceChartSecond i) (faceChartThird i) u t) :
    moment q (∑ i,x i)<∑ i,cubicFaceBudget c1 c3 c2 u i*moment q (x i) :=
  first_variation_of_charts hq hu hx he hChart


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace FaceIntervals

local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point

def sum (I : Fin 3 → C) : C := I 0+I 1+I 2

theorem sum_bounds {I : Fin 3 → C} {x : Fin 3 → ℝ} (h : ∀ i,(I i).Bounds (x i)) :
    (sum I).Bounds (∑ i,x i) := by
  rw [Fin.sum_univ_three]
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (h 0) (h 1)) (h 2)

def weights (a b : C) : Fin 3 → C := ![a,b,c 1-a-b]

theorem weights_bounds {I J : C} {a b : ℝ} (ha : I.Bounds a) (hb : J.Bounds b) :
    ∀ i,(weights I J i).Bounds (faceWeights a b i) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact CheckedInterval.sub_bounds (CheckedInterval.sub_bounds h1 ha) hb

def centered (u : Fin 3 → C) (i : Fin 3) : C := c 3*u i-c 1
def variance (u : Fin 3 → C) : C := sum (fun i => (centered u i).square)
def varianceSlope (u du : Fin 3 → C) : C := c 6 * sum (fun i => centered u i*du i)

theorem centered_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i)) (i : Fin 3) :
    (centered I i).Bounds (faceCentered u i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  exact CheckedInterval.sub_bounds (CheckedInterval.mul_bounds h3 (hu i)) h1

theorem variance_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i)) :
    (variance I).Bounds (faceQuadratic u) := sum_bounds fun i => CheckedInterval.square_bounds (centered_bounds hu i)

theorem varianceSlope_bounds {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    (hu : ∀ i,(I i).Bounds (u i)) (hdu : ∀ i,(J i).Bounds (du i)) :
    (varianceSlope I J).Bounds (faceQuadraticSlope u du) := by
  have h6 : (c 6).Bounds (6:ℝ) := by simpa using CheckedInterval.point_bounds 6
  exact CheckedInterval.mul_bounds h6 (sum_bounds (fun i => CheckedInterval.mul_bounds (centered_bounds hu i) (hdu i)))

def beta (c1 c3 c2 : ℚ) (u : Fin 3 → C) (i : Fin 3) : C :=
  c (1/3)+(c c1+c c3*variance u)*centered u i+c c2*((centered u i).square-variance u/c 3)

def betaSlope (c1 c3 c2 : ℚ) (u du : Fin 3 → C) (i : Fin 3) : C :=
  (c c1+c c3*variance u)*(c 3*du i)+c c3*varianceSlope u du*centered u i+
    c c2*(c 6*centered u i*du i-varianceSlope u du/c 3)

theorem beta_bounds {I : Fin 3 → C} {u : Fin 3 → ℝ} (hu : ∀ i,(I i).Bounds (u i))
    (c1 c3 c2 : ℚ) (i : Fin 3) :
    (beta c1 c3 c2 I i).Bounds (cubicFaceBudget (c1:ℝ) c3 c2 u i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have hThird : (c (1/3)).Bounds ((1:ℝ)/3) := by simpa using CheckedInterval.point_bounds (1/3)
  have hz := centered_bounds hu i
  have hs := variance_bounds hu
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds hThird (CheckedInterval.mul_bounds (CheckedInterval.add_bounds (CheckedInterval.point_bounds c1)
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hs)) hz)) (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c2)
      (CheckedInterval.sub_bounds (CheckedInterval.square_bounds hz) (CheckedInterval.div_bounds hs h3)))

theorem betaSlope_bounds {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    (hu : ∀ i,(I i).Bounds (u i)) (hdu : ∀ i,(J i).Bounds (du i)) (c1 c3 c2 : ℚ) (i : Fin 3) :
    (betaSlope c1 c3 c2 I J i).Bounds (cubicFaceSlope (c1:ℝ) c3 c2 u du i) := by
  have h3 : (c 3).Bounds (3:ℝ) := by simpa using CheckedInterval.point_bounds 3
  have h6 : (c 6).Bounds (6:ℝ) := by simpa using CheckedInterval.point_bounds 6
  have hz := centered_bounds hu i
  have hs := variance_bounds hu
  have hds := varianceSlope_bounds hu hdu
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds (CheckedInterval.add_bounds (CheckedInterval.point_bounds c1)
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hs)) (CheckedInterval.mul_bounds h3 (hdu i)))
      (CheckedInterval.mul_bounds (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c3) hds) hz))
    (CheckedInterval.mul_bounds (CheckedInterval.point_bounds c2)
      (CheckedInterval.sub_bounds (CheckedInterval.mul_bounds (CheckedInterval.mul_bounds h6 hz) (hdu i)) (CheckedInterval.div_bounds hds h3)))

structure Grids (n : ℕ) where
  q : ExponentGrid n
  r : ExponentGrid n
  p : ExponentGrid n
  rsub : ExponentGrid n
  qsub : ExponentGrid n
  pRange : RatInterval

structure Grids.Sound {n : ℕ} (G : Grids n) (hn : 0<n) (q : ℝ) : Prop where
  qBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.q hn a).Bounds (x^q)
  rBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.r hn a).Bounds (x^(variationR q))
  pBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.p hn a).Bounds (x^(variationP q))
  rsubBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.rsub hn a).Bounds (x^(variationR q-1))
  qsubBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.signed G.qsub hn a).Bounds (signedMoment q x)
  pValue : G.pRange.Contains (variationP q)

def lowRatio (i j : Fin 3) (u : Fin 3 → C) (t : C) : C := t*u i/u j
def highRatio (i k : Fin 3) (u : Fin 3 → C) (t : C) : C := (c 1-t)*u i/u k

def margin {n : ℕ} (G : Grids n) (hn : 0<n) (c1 c3 c2 : ℚ) (i j k : Fin 3)
    (u : Fin 3 → C) (t : C) : C :=
  let U := lowRatio i j u t
  let V := highRatio i k u t
  let UP := CheckedInterval.power G.p hn U
  let VP := CheckedInterval.power G.p hn V
  let X := CheckedInterval.power G.r hn U+CheckedInterval.power G.r hn V-c 1
  let β := beta c1 c3 c2 u
  β i+β j*UP+β k*VP-CheckedInterval.power G.q hn X.absolute

theorem margin_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (c1 c3 c2 : ℚ) (i j k : Fin 3) {I : Fin 3 → C} {u : Fin 3 → ℝ} {T : C} {t : ℝ}
    (hu : ∀ a,(I a).Bounds (u a)) (ht : T.Bounds t) :
    (margin G hn c1 c3 c2 i j k I T).Bounds (variationMargin q c1 c3 c2 i j k u t) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  have hU := CheckedInterval.div_bounds (CheckedInterval.mul_bounds ht (hu i)) (hu j)
  have hV := CheckedInterval.div_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h1 ht) (hu i)) (hu k)
  have hX := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hU) (hG.rBound hV)) h1
  exact CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (beta_bounds hu c1 c3 c2 i)
    (CheckedInterval.mul_bounds (beta_bounds hu c1 c3 c2 j) (hG.pBound hU)))
      (CheckedInterval.mul_bounds (beta_bounds hu c1 c3 c2 k) (hG.pBound hV))) (hG.qBound (CheckedInterval.absolute_bounds hX))

def slope {n : ℕ} (G : Grids n) (hn : 0<n) (c1 c3 c2 : ℚ) (i j k : Fin 3)
    (u du : Fin 3 → C) (t dt : C) : C :=
  let U := lowRatio i j u t
  let V := highRatio i k u t
  let X := CheckedInterval.power G.r hn U+CheckedInterval.power G.r hn V-c 1
  let φ := CheckedInterval.signed G.qsub hn X
  let β := beta c1 c3 c2 u
  let dβ := betaSlope c1 c3 c2 u du
  let P := CheckedInterval.input G.pRange
  let fU := P*(β j*U-φ)*CheckedInterval.power G.rsub hn U
  let fV := P*(β k*V-φ)*CheckedInterval.power G.rsub hn V
  let dU := (dt*u i+t*du i-U*du j)/u j
  let dV := ((c 0-dt)*u i+(c 1-t)*du i-V*du k)/u k
  dβ i+dβ j*CheckedInterval.power G.p hn U+dβ k*CheckedInterval.power G.p hn V+fU*dU+fV*dV

theorem slope_bounds {n : ℕ} {G : Grids n} {hn : 0<n} {q : ℝ} (hG : G.Sound hn q)
    (c1 c3 c2 : ℚ) (i j k : Fin 3) {I J : Fin 3 → C} {u du : Fin 3 → ℝ}
    {T D : C} {t dt : ℝ} (hu : ∀ a,(I a).Bounds (u a)) (hdu : ∀ a,(J a).Bounds (du a))
    (ht : T.Bounds t) (hdt : D.Bounds dt) :
    (slope G hn c1 c3 c2 i j k I J T D).Bounds (variationSlope q c1 c3 c2 i j k u du t dt) := by
  have h1 : (c 1).Bounds (1:ℝ) := by simpa using CheckedInterval.point_bounds 1
  have h0 : (c 0).Bounds (0:ℝ) := by simpa using CheckedInterval.point_bounds 0
  have hU := CheckedInterval.div_bounds (CheckedInterval.mul_bounds ht (hu i)) (hu j)
  have hTm := CheckedInterval.sub_bounds h1 ht
  have hV := CheckedInterval.div_bounds (CheckedInterval.mul_bounds hTm (hu i)) (hu k)
  have hX := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hU) (hG.rBound hV)) h1
  have hφ := hG.qsubBound hX
  have hP := CheckedInterval.input_bounds hG.pValue
  have hfU := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hP (CheckedInterval.sub_bounds
    (CheckedInterval.mul_bounds (beta_bounds hu c1 c3 c2 j) hU) hφ)) (hG.rsubBound hU)
  have hfV := CheckedInterval.mul_bounds (CheckedInterval.mul_bounds hP (CheckedInterval.sub_bounds
    (CheckedInterval.mul_bounds (beta_bounds hu c1 c3 c2 k) hV) hφ)) (hG.rsubBound hV)
  have hdU := CheckedInterval.div_bounds (CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds hdt (hu i))
    (CheckedInterval.mul_bounds ht (hdu i))) (CheckedInterval.mul_bounds hU (hdu j))) (hu j)
  have hdV := CheckedInterval.div_bounds (CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h0 hdt) (hu i))
    (CheckedInterval.mul_bounds hTm (hdu i))) (CheckedInterval.mul_bounds hV (hdu k))) (hu k)
  simp only [zero_sub] at hdV
  have db (a : Fin 3) := betaSlope_bounds hu hdu c1 c3 c2 a
  exact CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (db i) (CheckedInterval.mul_bounds (db j) (hG.pBound hU)))
    (CheckedInterval.mul_bounds (db k) (hG.pBound hV))) (CheckedInterval.mul_bounds hfU hdU)) (CheckedInterval.mul_bounds hfV hdV)

end FaceIntervals

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
def faceBoxMidpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2

abbrev FaceBox := Fin 3 → RatInterval

def FaceBox.Contains (b : FaceBox) (v : Fin 3 → ℝ) : Prop := ∀ i,(b i).Contains (v i)

def FaceBox.split (b : FaceBox) (i : Fin 3) (right : Bool) : FaceBox :=
  Function.update b i (if right then ⟨faceBoxMidpoint (b i),(b i).hi⟩ else ⟨(b i).lo,faceBoxMidpoint (b i)⟩)

theorem FaceBox.split_covers {b : FaceBox} {v : Fin 3 → ℝ} (hv : b.Contains v) (i : Fin 3) :
    ∃ side, (b.split i side).Contains v := by
  rcases le_total (v i) (faceBoxMidpoint (b i):ℝ) with h | h
  · refine ⟨false,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show ((b i).lo:ℝ)≤v i ∧ v i≤(faceBoxMidpoint (b i):ℝ) from ⟨(hv i).1,h⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j
  · refine ⟨true,fun j => ?_⟩
    by_cases he : j=i
    · subst j
      simpa [FaceBox.split,RatInterval.Contains] using (show (faceBoxMidpoint (b i):ℝ)≤v i ∧ v i≤((b i).hi:ℝ) from ⟨h,(hv i).2⟩)
    · simpa [FaceBox.split,Function.update_of_ne he] using hv j
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold.FaceIntervals
def qLower : ℚ := 780239/492276
def qUpper : ℚ := 301994/190537
def rLower : ℚ := 1/(qUpper-1)
def rUpper : ℚ := 1/(qLower-1)

end HlawkaSchatten.Threshold.FaceIntervals
end

section
namespace HlawkaSchatten.Threshold

open FaceIntervals

set_option maxRecDepth 15000

set_option maxHeartbeats 15000000

private def gridData_q (i : ℕ) : ℕ × ℕ :=
  let record := (774499441039046825872754855237679985843844622748079406239405855950869922301849854315462809523645322592090923645932407056512832610967388542266967816718100799707894958499566565333804676848891890892913212726164925020636587689256907535763656362290954624861763460165125479444767683406214196079929990791132686547704623055248265171956121692202430898856620706816017130307355301719516955502845514971884299173520886888934877343448167404843596971983264629398798068022584942410275074716746753981801855556456620212509045792627822920755529978626681768623262919821216646989830310194110408473471852362512162808724322892870665767408240904987029353564499936243114589734786281500876827967555695259911451464027720419902613148069456200809518409898732407851273979149346621242555248961017981033466610201831742025839395402443863992068892725122357399261268392204826210954120441818522018253915455114980422912797916346806790462822224725711659452878125065392952506539999152203963457703267260418561536942851840854681946869348409767218740112366186519142741229981917595130344529747006808923129044739507372800220077474108409224777930063071758306082249333751745035439510746937293872376869585077994735407684616604990157239550883495148129242262949414761326994670750523424876285198517992937173129823813040892238616409616555055422757950252626697651117406919354462698433778183408165576271365119507155854126052908611670652106755705321609197236803756177777112508160719971208855929701462097005758624537208847872601354666190819291099139654813116901674715417037812697023739393187078588669760555196748025923321302600090310993032246852481538489806839216375378807592973609871767762680327941010654532544692140100109973475175695830040366347623867485786605696483535722379924892796299130065950766844394933113169143198391548670657838233868225163507603654527840915489317990353786118151668643650338357079865602274206979829053011333140046230964326128948938199149941976252216941970744681791162420837716111934809114565367168203582952459585166219634802890936455303474639420113750284359187791443504122382744949858200024741137678148539956484432718161917571588374133325553518501719449014537855071635562655096843106591802957459366332828693500795877068528806066615387256376009799984000657958657812351016852310818786395527662315800964443556004821149038809599621869644274171681762671123770230758607019916875984326020744923153285492938689579043508326975869878634098650165664931571578183029715998099525958602030250200098925170560112869570378618794223219694549979673741558652164649779181249400402345317372737258735655313285685306507725318945718396803525832979246372216824928261936459976001117179894357931531568637253243420363561138035695595967151599272677043536553480527438323263472884479844593987879380874716042883829491095684518270209429796535808363195406511693126882713833516891683315866181513499497821167236503761423123347266950859553621489136958532711636426344975200740730000489965961370674070972486956337163526005483671610731095845330904017859225589313931144291348561823811199159050262093813265681614754641464281785906496160839551917391474197398534532889734344407479715935192519437798732386531404839855244867785251134139992567813403784104820212740172582991682226987913340515460255359356325829122787187597289450390394262228646170596470540542912797023510304792625940306285975771521882607302192106358741633152982062125405205716462468027223268080021054637134423892341366829384669689437060612009606903101723917593922820416458340166273530598977233046472576114688:ℕ) / 2^(90*i)
  (record%35184372088832,record/35184372088832%35184372088832)

private def gridScales_q (i : ℕ) : ℕ × ℕ :=
  let record := (153536021890795009228498302400775951553147754282201986509491022244387805803761236379188925246865724533714877734517557603135110428048627280679840104600450296044796768153168962073591489485077404916424123508844319860297170597279063734769504681517778781628350572065382793918784506957019144511206604733300378382687028534119362727983191467505584202390215436770511374366233972136161850870816862302954145609259903378168603135762027575375933255005508419307955102058263577166198863349542201456381823171019589277727729159960583928325696549604875916910994814339558119601722901732657222260664660531073833423827086059797543389197786949935973795370824144553202055524373072906158484476480731777288879216397832211221527845353489282795641645026360276623110029924378098171369600656625426098616715804420915810028178718322177346027091848313145196166028999861061793587550273963098861213105036475424314277569565745543526886415471425395700549530191068680178881290929467139583727994480123938005217563139892681555262939889440848924913881619028752608504776539435771864769947088891579538245919118726141444962546116073778662842036460427855708910386659284667552993356577247770763815311583671521530543458858806391347155069638422069791297108673901855285621174116751912830631391404240130388746638644017277100853381832944765304300351345774938281749066737807091162472678015078179340822881261712769347324202490556351114722740717141552303278593855584037644642439424514917761786924144927871750838407292241910765783604004314333373931633383511925446543917017642392293248843859787473067692675434344809107676254759959979186215397556855575426132448102512323884578755090238004703612174045651580913279920789412444015177862329842922409467159556378995169097990851579167229504170682166894395019472084723895143927814296251198288275449550468716268002067368239489079341073382289878478016473695095442986981077457908295378223285116656778890349444228763337311302655110424836559756170070277132132323100507428360661890323067389778283144209186042752030198663473129708485059900606960387827020572121076578094839086441467986647714311547619900754891639672920100345418145438125957392670027797053543653461279340216261727243497274153018808896859122161930872874137650660441108402378667018392034593424343768011940203528471711582548372912361523436313084503372886499543691397071491215687695267968504759520351499988498421613528977514734697095703541437561520383636266294458285549759757909270111808140721223886249672677935522130929734331445769397810195320444585779511926302497966162997493567178501219403759654011951061782661958036407000095455073670090124765844767546390833481599099807983688175621812988667827987826404792961564076506024282054571662068243050430939870731708177993647922231940560327608201941251516490120101785051225168279567604044562648006656:ℕ) / 2^(138*i)
  (record%590295810358705651712,record/590295810358705651712%590295810358705651712)

def faceGrid_q : ExponentGrid 128 := ⟨⟨fun i => gridData_q i.val⟩,fun i => gridScales_q i.val⟩

theorem faceGrid_q_valid : faceGrid_q.Valid qLower qUpper := by decide +kernel

private def gridData_r (i : ℕ) : ℕ × ℕ :=
  let record := (844333519006750779697510900049734590945311490653162414284510514768924492285046479905770014765903079234339592118728313653944102871647062708453360764423594701360810773098628774731808082784125760078527455399158261942703923497615839796439403464174530298048349905416128944434825634868006163213778436753302147953690580266665130101333107484550285718987807148409764061792238401313374275318096260643592820565640142531934197264794087217958432498695169345411471577546714506084466025619376908498173414955240746294196360144701413867127151073974071924911414883478817329661445491860328585326343463601186270195599817207244439212602630470834262576242397681949139845570506663483289989157966714802277892491900770272116995501325936073419182650866700664296401057105724416280117627416628870038205143767718852972352237831708428852642752675606871281103870730599030806629648103121770476025665768726077717991203448599315419235482286288712689653281093632567895018527062302949735501425755039170836856084420099367781987561557495790239991214802098296932612387843759565984041900058576827649623195999956608990003735149406608436847292311939756737421010281768716699822729126392226254755628558334182928566263382296878830713040824886548018672663949103433211731492149179356491778145503221888877606618869835221367310855240157624564393887899322948260893665057275874845853754454732284311965946473592115973118369025464758936180518568132066971222039441382226177400997432418839069548275613978262901416943070281675575763239417390222420425930411029637512784090174852029176786431641417093035567120478862469535451207229502854207108151612325019346494712004819766451107543039734880818441995355486923437827710655845666260910554581644824180499153992315292291238269468324624435046989986715495887719920129513811573261902903862892188614142990551557663070026472068093006027282123047126627140337219367865958819979260854697418649623422813631247990212772926035015839633678337694165026364676305489954695937843490544103468662055025812418086996253985995438749331540551031190838144429195882719180389714628966641664244344572080541817113305109368214744951607941874526858614512917393467078932430542085314157448843953924375300600054498904838488794344787931801796128310238258948910997158628812546550889110378034383578751895287315539572780079587203727503376436993919764452326039486944206273671115255753189585027111078964333008419028564238501267642862922130024064693315341857956507562749545725995457609454698106310550135601191421370914881411200989868714520878007372685925013135841923979155536288681592441166093350655755693649474451622954222965869225947875730729831133879963540816146214402546515410632481465813218836276926549081568202853344904495978955192062837197645856523914750149259797829291289975434063140872330585867578963506041822657549317360343180870798287999338269492556056414032218500293127526172737106134280112180275829355851596940744813959903060170420450398890052128841674785120191243392060445968248839451619404275216320135763226076720914845529966463310558742807436555857896005594739069372675076203904183813196379473910805334467369858028065126396172592429383035448274323294308620757962091517109484182442861949026115458013006581123221905110890450405200634290820226987393968795166924408929940519109345461500331915764492601718535370281234800666369903883165376574772471262841123184255435493429020493362437408083514149917020693926467283916784947207654190040260301455351379365854123057419589620492248049064698833335543745534520197056974796130248170479698485248:ℕ) / 2^(90*i)
  (record%35184372088832,record/35184372088832%35184372088832)

private def gridScales_r (i : ℕ) : ℕ × ℕ :=
  let record := (72456254651037419024106067740609564393927430775755336990942361256755274382995124562460348542070412988449475427449333450456461102176024567050068275166582974560623178252608687008567406940240499653115888131449041333820932323048687303362986625814447318713821577350986005303090736026357640075040458708066198639996916195467746658945905204921144197403808060954958208420877621375624668875234177282800016942460473890171374663223249358148963499335455364217036750041250291791586634124375938299580848118510729162431067808616618158182986236752690554225080466676605690756462000708624343506069055541607982642646032998816310636336541685492729119696101510124947660036404025200918737094615984548362754202541277472835715349210966220429089842511841527340415278351683911906548039161010698806094369457908013789691701890590120422468589888316921356780514164717344551490402329491989885740924971056929683257165015728054615823368321457836598336570432822545701530893860619494237681410214521047328766292836845125556490871625054930021304848830503842484265584375457375835402505501135555034802314981339961400274112544035202321595025863976618687130720667725887548534458486965217048476748240566562905466463502289724858959688943226256169909187733414880134608155132444735539618549617971840661456907781265891407888751213854408244988056181940241081287789976334882590197116524750850851218634702919387268738343099077344355910738540602299322358326535758138966306691551161782655667877826093038723049990844867538661053340525755289551164342445641230730262466553311372756251397839870108950962012695917365770176733949093591138985947540250981759351705642511049163206888071655201045502219528999784080058812454697193261208056103247244109666695128808836750400569687070571721376020583628225041282358801632450740411480715975271584287915136184745846863489796476341758982814090779119432666758623096522723808995207021131069997407764059843006646610459978280036502028063079773437163707609135357289649849955624811309404751761150199255397192450359000192033754277296029127130463627723835437434792807412419688540971681280591333351271485656129170390251220323341013815962149095659894589401183177965274903760526127548903089623905140398020626366676221666775320806845236602792651780558093615003533800625849935225223003842454597895704252106954697790804678531602449378695283229039344655646031162780758122226056098512910688118693081139846532628704161973760602627677957090632898195548892790304853657177315429445981920278242023535604852768395379613226017625272491514217217578877281311144433342979973958702654884522219069130475378307556466618643116765205513845895043099991717467201460406963709305490212402142660496368474063795239820710737920401060590896585332670201711546191716517360590405263522901761980593210051766966472071455628361379530177623162272437814980179146660188941163922095499188359634519324049241136283229953688949558870016:ℕ) / 2^(142*i)
  (record%2361183241434822606848,record/2361183241434822606848%2361183241434822606848)

def faceGrid_r : ExponentGrid 128 := ⟨⟨fun i => gridData_r i.val⟩,fun i => gridScales_r i.val⟩

theorem faceGrid_r_valid : faceGrid_r.Valid rLower rUpper := by decide +kernel

private def gridData_p (i : ℕ) : ℕ × ℕ :=
  let record := (391068568715536048985484474396509656113731136354717465627324242148109105039410725172833039823933288316983076853040900678862768279754678239208259507423117495134366345317239380453662928115485393918938210835033409765643901559782658943807459624542431720413587880416870354892281155092197317105449676735233250362417426166508191437441812150935186905987323942733703322910027657986387598321033841535876339678378773762483307542510397815095530166718143762725680401896665309740406907884837212021805813181229761704288589883557234971157698212419965429444088804316067314723093456971613843439043290027294071199196305179489506815522214000062933657402545277369084161635022562222415357900831096584582570680841504850840790081601435503023400508390538228420446418840478501351824488661475076662643265830365347168871159892488786650150579618202158145472066611261897002942754934863597723933384905685249959508472969212540923670696857041539704044140185692094507507562354353834911367251792787545978239233308394939469809413790938972200551227440833881840469841181330074760852066450193723734295881484002035158851453293690830156739284799152559861687271831495935960300085557489142096007225027324990318727021100731915316439201250576589699142139302569214690605791732293445306565000424709901687457395351592724056726291460317843768487610515917505301131865594119044622194639372432491211698043366734430914170138928372232086713669020488720737588590299138678666741557321575761228037679082643350411764451342665198215322214468242674897791908974851424628417394133934732336270384714965178526485043512729318822253712508107641953939423026342382106438823153642883746200997516085670031655770152410196340287197264015535071181184252525459777532688065254447381168979777608454475608658048400697761565943211694857293686374863750749239990863310705920117116846335417639235382315453103189264287802139063753440717402078598827324864564043459541589309558593988906871957503268878106730034592744439588205539902994810897017658432502616253005308293698114200077472798840543014860340978486946413603164589317453503649113588046100289938299413800164095993488377606352584623673179810161729491281985847499133368726928985869096179026302928770399749946834759433732889407964011127439327284108063442129887667757127614487870423599138687210973884249572085431266888140799326523179477520660122306092928305990864703202885881872756022289110672549095538205824589785244864255132629096873933455533059941605942146970480027887871428738900823358397254538878109110764731722835236268074571835535520859632455707104467640682770301043142015524107872612840573570123600011802918551607451864915540181996631516817068572691481602241114646924970865592928161328308154790963512205018034184126956942066614079365074580202635011014854510694155604412875339825804791898504009436480685230171214944940344606343751174646135201915684923888015900125427076437719247440668947346612382166592220232840640707164800936843332476285181602149823879677880112291508351014155105023535830365991156080734958677682160055851058203991392699129767414061473403595770279406493741001523594532372777564462087241284390265209329677786710227342731238782305238056725047089348524477327158334405548667265254080434648603461027411901840566961001871517874645365568623912996803697036878379491732520403220283331070179458994449135473185436693295109959285229610842894809731707662452374894466149786518981703017591939957945157560504134173627751688721026936880636996669750207104757657809929011824543548044445736667414471502838490762286102925054525487882370583234555372461975164595026813524712567054976616114066209427857408:ℕ) / 2^(92*i)
  (record%70368744177664,record/70368744177664%70368744177664)

private def gridScales_p (i : ℕ) : ℕ × ℕ :=
  let record := (185518226816393346722064181806710514877196479611722095842144045961618027052396946610068679982792303274218395030112220794653129772913329480113239088661558149603591323751635290876411455282648983858673519203301672227526253958042176781814967148961562159786527987810738359835722081660233091603478086177857737973045441108733289741852256281764085748712260235401253131784730377345448888458613665821682832114041711765901547415337392963503688725811188658976368249495478994609692775536213643332990630097048957769335689507927913978747105189055559430356222731912390535466987979095074203698696313876615137380296525863967415718747892652084719360106824311648313390652039746514492385644008069675305998932854066411319188375213453148824111602932503257794278037152939142333106774473736941200912227605922071100643256908352576399677334352158068560274528919614723562041289389218442428106257813196894673718950606335042389431942678115825882394811621673529331017735953309064973309542423517322794497579710738616951350658123436047363679047359061523137655134573806057186573909268179308743846625324029080177018314212832686598463782355350631229098236366694158769418183360165973428573007849478786882507307851474512431144141827119907385958263322257349442799242707151896372024250639102752833154932807279619275089699996268982133561851811295041562585123621891731554612311789449487013617428864434497393074857218272885230617098723303566638915456266950141996773343748889180442140675557825372017907696392420314936457393071272157027562366301977649580930056252340832992054166235513531763830970251936930213111129025877106283417052317454694973376737977146626773339661929405379251328930249244284968014427343051190216487697959248213022382297615003937886820796715852880839865625497668905030943892305235374452466569489778440537962655282154681496416280951475810261392267526763704296221696918610300787620217907342403355277523825143713462448972493486637647380842897868473794094824467453549346932412628807905860177833043476057024557473362511575646704718128321504664759306633011538272450767576224767027934419829096008639459231796896229328080776800615887620549052877529201639481833527231728652730933321061033183129026422467431031175842605689506626974341583391582613127055026524337503105213668066470473578267740229821135872411766687986616380325877092268779504828568088006584824937628980524311183277203843419268970090331049412997662809202341971971920607655551653400502265238083193462813302203841315066892501235409005751772906482989165701510350663453999742144567419618347618620652015488120501497869410801962235025127174696695925723449211518585805798580917243869209745847185996734931879193103085159468870882683746800559947016105819402227336928172174455036111883093181175096965368536471671861728593057049382645493982233109140486927114011852456967592531303460912830711891887325712635437798726306573256860133269597660270751730360588249257141021928303698998173172413869120209012616127725011694073776397323152308042901295473795668903381084242826972550955874444728376885047703081886779500797012387244273935316825907224450498144834363178739958946445213058542648023402754174870662090318494750852499346613742962681580912040416820534922844054699413786943817501296558153664148603689365557192259322567441431185111127664687661769184371416560514428494960802980269481503924455440519939704900192184328960354754393251630423332571191859511641499244066338454014318887442400622470182590987806817707976226171842829640830867706425873920311296086907579413993004920938069193832617159375716352:ℕ) / 2^(174*i)
  (record%154742504910672534362390528,record/154742504910672534362390528%154742504910672534362390528)

def faceGrid_p : ExponentGrid 128 := ⟨⟨fun i => gridData_p i.val⟩,fun i => gridScales_p i.val⟩

theorem faceGrid_p_valid : faceGrid_p.Valid (rLower+1) (rUpper+1) := by decide +kernel


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
theorem zero_budget_rotate {q k : ℝ} (w : Fin 4 → ℝ)
    (H : ScalarBudget q (![w 3,w 0,w 1,w 2]) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hs,H⟩ := H
  refine ⟨![a 2,a 1,a 0],fun i => ?_,?_,?_⟩
  · fin_cases i <;> first | exact ha 2 | exact ha 1 | exact ha 0
  · simp only [Fin.sum_univ_three] at hs ⊢
    change a 2+a 1+a 0≤k
    linarith only [hs]
  · intro x
    let y : Fin 3 → ℝ := ![x 2,-x 1,-x 0]
    obtain ⟨h,hh⟩ := H y
    refine ⟨h,?_⟩
    have h0 : signCenters (y 0) (y 1) (y 2) 0=signCenters (x 0) (x 1) (x 2) 3 := by
      change x 2+-x 1+-x 0= -x 0-x 1+x 2
      ring
    have h1 : signCenters (y 0) (y 1) (y 2) 1=signCenters (x 0) (x 1) (x 2) 0 := by
      change x 2- -x 1- -x 0=x 0+x 1+x 2
      ring
    have h2 : signCenters (y 0) (y 1) (y 2) 2=signCenters (x 0) (x 1) (x 2) 1 := by
      change -x 2+-x 1- -x 0=x 0-x 1-x 2
      ring
    have h3 : signCenters (y 0) (y 1) (y 2) 3=signCenters (x 0) (x 1) (x 2) 2 := by
      change -x 2- -x 1+-x 0= -x 0+x 1-x 2
      ring
    let f (i : Fin 4) := moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,h0,h1,h2,h3] at hh ⊢
    change w 3*f 3+w 0*f 0+w 1*f 1+w 2*f 2≤
      a 0*moment q (x 2)+a 1*moment q (-x 1)+a 2*moment q (-x 0) at hh
    change w 0*f 0+w 1*f 1+w 2*f 2+w 3*f 3≤
      a 2*moment q (x 0)+a 1*moment q (x 1)+a 0*moment q (x 2)
    simp only [moment_even] at hh
    linarith only [hh]
end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

private theorem seam_power_line (a b r t : ℝ) (hr : 1≤r) :
    HasDerivAt (fun s : ℝ => (a+b*s)^r) (r*(a+b*t)^(r-1)*b) t := by
  have h : HasDerivAt (fun s : ℝ => a+b*s) b t := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  exact (Real.hasDerivAt_rpow_const (Or.inr hr)).comp t h

theorem seam_power_taylor_upper {r R x : ℝ} (hr : 2≤r) (hR : 1≤R) (hx : 0≤x) (hXR : x≤R) :
    x^r≤1+r*(x-1)+(r*(r-1)*R^(r-2)/2)*(x-1)^2 := by
  let d := x-1
  let z (s : ℝ) := 1+d*s
  let f (s : ℝ) := -(z s)^r
  let df (s : ℝ) := -(r*(z s)^(r-1)*d)
  let ddf (s : ℝ) := -(r*(r-1)*d^2*(z s)^(r-2))
  have hr' : 1≤r-1 := by linarith only [hr]
  have hF (s : ℝ) (_hs : s∈Icc (0:ℝ) 1) : HasDerivAt f (df s) s :=
    (seam_power_line 1 d r s (by linarith only [hr])).neg
  have hD (s : ℝ) (_hs : s∈Icc (0:ℝ) 1) : HasDerivAt df (ddf s) s := by
    have H := (((seam_power_line 1 d (r-1) s hr').const_mul r).mul_const d).neg
    convert H using 1 <;> try rfl
    rw [show r-1-1=r-2 by ring]
    dsimp [ddf,z]
    ring
  have hCurvature (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      -(r*(r-1)*d^2*R^(r-2))≤ddf s := by
    have hz : z s=(1-s)*1+s*x := by dsimp [z,d]; ring
    have hZ₀ : 0≤z s := by
      rw [hz]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) zero_le_one) (mul_nonneg hs.1 hx)
    have hZ₁ : z s≤R := by
      rw [hz]
      have h1 := mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hs.2)
      have h2 := mul_le_mul_of_nonneg_left hXR hs.1
      linarith only [h1,h2]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hZ₀ hZ₁ (by linarith only [hr]))
      (by positivity))
  have h := taylor_lower_of_derivatives hF hD hCurvature
  have hz₀ : z 0=1 := by simp [z]
  have hz₁ : z 1=x := by simp [z,d]
  simp only [f,df,hz₀,hz₁,Real.one_rpow,mul_one] at h
  dsimp [d] at h
  linarith only [h]

theorem seam_power_tangent {p x : ℝ} (hp : 1≤p) (hx : 0≤x) (hx₁ : x≤1) :
    1-p*(1-x)≤x^p := by
  rcases hx₁.eq_or_lt with rfl | hlt
  · simp
  have H := (convexOn_rpow hp).slope_le_of_hasDerivAt (show x∈Ici (0:ℝ) from hx)
    (show (1:ℝ)∈Ici 0 by norm_num) hlt (Real.hasDerivAt_rpow_const (p:=p) (Or.inr hp))
  rw [slope_def_field,Real.one_rpow,Real.one_rpow,mul_one] at H
  have h := (div_le_iff₀ (sub_pos.mpr hlt)).mp H
  linarith only [h]

theorem seam_cross_difference_upper {q a b : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : a≤1) (hb : b≤1) (hpos : 0<a+b-1) :
    (a+b-1)^q+1-a^q-b^q≤q*(q-1)*(a+b-1)^(q-2)*(1-a)*(1-b) := by
  let F (s : ℝ) := (b+(a-1)*s)^q-(1+(a-1)*s)^q
  let F' (s : ℝ) := q*(b+(a-1)*s)^(q-1)*(a-1)-q*(1+(a-1)*s)^(q-1)*(a-1)
  have hD (s : ℝ) : HasDerivAt F (F' s) s :=
    (seam_power_line b (a-1) q s hq.le).sub (seam_power_line 1 (a-1) q s hq.le)
  obtain ⟨t,ht,hMean⟩ := exists_hasDerivAt_eq_slope F F' (show (0:ℝ)<1 by norm_num)
    (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => hD s)
  have hLow : a+b-1≤b+(a-1)*t := by
    have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ht.2.le)
    linarith only [h]
  have hOrder : b+(a-1)*t≤1+(a-1)*t := by linarith only [hb]
  have h := rpow_sub_upper hq hq₂ hpos hLow hOrder
  have H := mul_le_mul_of_nonneg_left h (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr ha))
  simp only [F, F', sub_zero, div_one, mul_one, mul_zero, add_zero, Real.one_rpow] at hMean
  rw [show b+(a-1)=a+b-1 by ring,show 1+(a-1)=a by ring] at hMean
  linear_combination H - hMean

private theorem seam_concave_increment {r a x : ℝ} (hr : 0≤r) (hr₁ : r≤1)
    (ha : 1≤a) (hx : 0≤x) (hx₁ : x≤1) :
    a^r-1≤(a-1+x)^r-x^r := by
  rcases (hx₁.trans ha).eq_or_lt with he | he
  · have e : a=1 := le_antisymm (he ▸ hx₁) ha
    simp [e,Real.one_rpow]
  let t := (1-x)/(a-x)
  have ht₀ : 0≤t := div_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr he.le)
  have ht₁ : t≤1 := (div_le_one (sub_pos.mpr he)).mpr (by linarith only [ha])
  have h1 : (1-t)*x+t*a=1 := by
    dsimp [t]
    field_simp [sub_ne_zero.mpr he.ne']
    ring
  have h2 : t*x+(1-t)*a=a-1+x := by linarith only [h1]
  have hc := (Real.concaveOn_rpow hr hr₁).2 (show x∈Ici (0:ℝ) from hx)
    (show a∈Ici (0:ℝ) from zero_le_one.trans ha)
  have H := hc (sub_nonneg.mpr ht₁) ht₀ (show 1-t+t=1 by ring)
  have J := hc ht₀ (sub_nonneg.mpr ht₁) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,h1,Real.one_rpow] at H
  simp only [smul_eq_mul,h2] at J
  linarith only [H,J]

theorem seam_cross_difference_lower_of_order {q a b : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 1≤a) (hb : 0≤b) (hb₁ : b≤1) :
    q*(1-b)*(a^(q-1)-1)≤a^q+b^q-1-(a+b-1)^q := by
  let F (s : ℝ) := (a+(b-1)*s)^q-(1+(b-1)*s)^q
  let F' (s : ℝ) := q*(a+(b-1)*s)^(q-1)*(b-1)-q*(1+(b-1)*s)^(q-1)*(b-1)
  have hD (s : ℝ) : HasDerivAt F (F' s) s :=
    (seam_power_line a (b-1) q s hq.le).sub (seam_power_line 1 (b-1) q s hq.le)
  obtain ⟨t,ht,hMean⟩ := exists_hasDerivAt_eq_slope F F' (show (0:ℝ)<1 by norm_num)
    (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => hD s)
  let x := 1+(b-1)*t
  have hx₀ : 0≤x := by
    have H := mul_nonneg (sub_nonneg.mpr hb₁) (sub_nonneg.mpr ht.2.le)
    dsimp [x]
    linarith only [H,hb]
  have hx₁ : x≤1 := by
    have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb₁) ht.1.le
    dsimp [x]
    linarith only [H]
  have h := seam_concave_increment (sub_nonneg.mpr hq.le) (by linarith only [hq₂]) ha hx₀ hx₁
  have hReorder : a-1+x=a+(b-1)*t := by dsimp [x]; ring
  rw [hReorder] at h
  have H := mul_le_mul_of_nonneg_left h (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hb₁))
  simp only [F,F',sub_zero,div_one,mul_one,mul_zero,add_zero,Real.one_rpow] at hMean
  rw [show a+(b-1)=a+b-1 by ring,show 1+(b-1)=b by ring] at hMean
  dsimp only [x] at H
  linear_combination H - hMean


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 6000000

private theorem seam_reciprocal_jensen {a b x y : ℝ} (ha : 0≤a) (hb : 0≤b) (h : a+b=1)
    (hx : 0<x) (hy : 0<y) : 1/(a*x+b*y)≤a/x+b/y := by
  have ht : 0<a*x+b*y := by
    rcases ha.eq_or_lt with ha | ha
    · have e : b=1 := by linarith only [ha,h]
      simpa [←ha,e] using hy
    · positivity
  have e : (a/x+b/y-1/(a*x+b*y))*(x*y*(a*x+b*y))=a*b*(x-y)^2 := by
    field_simp [hx.ne',hy.ne',ht.ne']
    linear_combination (a+b+1)*x*y*h
  have H : 0≤(a/x+b/y-1/(a*x+b*y))*(x*y*(a*x+b*y)) := by rw [e]; positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left H (by positivity))

private theorem seam_ratio_convex {c d : ℝ} (hc : 0≤c) (hd : 0≤d) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun x => c/x+d/(1-x)) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy a b ha hb h
  simp only [smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (seam_reciprocal_jensen ha hb h hx.1 hy.1) hc
  have h2 := mul_le_mul_of_nonneg_left (seam_reciprocal_jensen ha hb h
    (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)) hd
  rw [show a*(1-x)+b*(1-y)=1-(a*x+b*y) by linarith only [h]] at h2
  simp only [mul_add,mul_one_div] at h1 h2
  linear_combination h1+h2

private theorem seam_fraction_convex {t : ℝ} (ht : t∈Ioo (0:ℝ) 1) :
    ConvexOn ℝ univ (fun e => e^2/t+(1-e)^2/(1-t)) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb h
  simp only [smul_eq_mul]
  have hs : ∀ x y : ℝ, (a*x+b*y)^2≤a*x^2+b*y^2 := by
    intro x y
    have e : a*x^2+b*y^2-(a*x+b*y)^2=a*b*(x-y)^2 := by
      linear_combination -(a*x^2+b*y^2)*h
    rw [←sub_nonneg,e]
    positivity
  have hx := div_le_div_of_nonneg_right (hs x y) ht.1.le
  have hy := div_le_div_of_nonneg_right (hs (1-x) (1-y)) (sub_nonneg.mpr ht.2.le)
  rw [show a*(1-x)+b*(1-y)=1-(a*x+b*y) by linarith only [h]] at hy
  convert add_le_add hx hy using 1 <;> ring

private noncomputable def seamBinLeft : Fin 6 → ℝ := ![0,1/4,1/2,5/8,3/4,7/8]
private noncomputable def seamBinRight : Fin 6 → ℝ := ![1/4,1/2,5/8,3/4,7/8,1]
private noncomputable def seamBinBase : Fin 6 → ℝ := ![2225/3114,857/1557,2917/6228,401/1038,1895/6228,2/9]
private noncomputable def seamBinPower : Fin 6 → ℝ := ![29/25,129/100,69/50,149/100,33/20,47/25]
private noncomputable def seamBinProduct : Fin 6 → ℝ := ![3/16,1/4,1/4,15/64,3/16,7/64]
private noncomputable def seamDeficitLimit : Fin 6 → ℝ := ![2,10000/4671,14275/4671,2200/519,26575/4671,200/27]

private theorem seam_paired_bin {e : ℝ} (he : e∈Icc (0:ℝ) 1) :
    ∃ i : Fin 6,e∈Icc (seamBinLeft i) (seamBinRight i) := by
  by_cases h1 : e≤1/4
  · exact ⟨0,he.1,h1⟩
  by_cases h2 : e≤1/2
  · exact ⟨1,(lt_of_not_ge h1).le,h2⟩
  by_cases h3 : e≤5/8
  · exact ⟨2,(lt_of_not_ge h2).le,h3⟩
  by_cases h4 : e≤3/4
  · exact ⟨3,(lt_of_not_ge h3).le,h4⟩
  by_cases h5 : e≤7/8
  · exact ⟨4,(lt_of_not_ge h4).le,h5⟩
  exact ⟨5,(lt_of_not_ge h5).le,he.2⟩

private theorem seam_rpow_inverse_bound {b c : ℝ} (hb : 0<b) (hc : 0≤c) (h : 1≤b^5*c^12) :
    b^((-5:ℝ)/12)≤c := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hb.le _) hc (by decide : (12:ℕ)≠0)).mp
  rw [←Real.rpow_natCast,←Real.rpow_mul hb.le,show (-5:ℝ)/12*(12:ℕ)=-5 by norm_num,Real.rpow_neg hb.le]
  rw [show b^(5:ℝ)=b^5 by exact_mod_cast Real.rpow_natCast b 5]
  exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by simpa only [mul_comm] using h)

theorem seam_paired_bin_constants {e t : ℝ} (he : e∈Icc (0:ℝ) 1)
    (ht : t∈Icc (27/200:ℝ) (1/2)) :
    ∃ b c v z : ℝ, 0<b ∧ b≤1 ∧ 0≤c ∧ 0≤v ∧
      b≤1-(7/4)*(3/50)*(e/t+(1-e)/(1-t)) ∧ b^((-5:ℝ)/12)≤c ∧
      e*(1-e)≤z ∧ e^2/t+(1-e)^2/(1-t)≤v ∧
      c*z/((27/200)*(173/200))<4*(1-(7/8)*(3/50)*v) := by
  obtain ⟨i,hi⟩ := seam_paired_bin he
  let b := seamBinBase i
  let c := seamBinPower i
  let z := seamBinProduct i
  let v := seamDeficitLimit i
  have hT₀ : (27/200:ℝ)∈Ioo 0 1 := by norm_num
  have hT₁ : (1/2:ℝ)∈Ioo 0 1 := by norm_num
  have hT : t∈Ioo (0:ℝ) 1 := ⟨hT₀.1.trans_le ht.1,ht.2.trans_lt hT₁.2⟩
  have hb : 0<b := by fin_cases i <;> norm_num [b,seamBinBase,Matrix.cons_val_two,Matrix.cons_val_three]
  have hb₁ : b≤1 := by fin_cases i <;> norm_num [b,seamBinBase,Matrix.cons_val_two,Matrix.cons_val_three]
  have hc : 0≤c := by fin_cases i <;> norm_num [c,seamBinPower,Matrix.cons_val_two,Matrix.cons_val_three]
  have hv : 0≤v := by fin_cases i <;> norm_num [v,seamDeficitLimit,Matrix.cons_val_two,Matrix.cons_val_three]
  have hPow : b^((-5:ℝ)/12)≤c := by
    apply seam_rpow_inverse_bound hb hc
    fin_cases i <;> norm_num [b,c,seamBinBase,seamBinPower,Matrix.cons_val_two,Matrix.cons_val_three]
  have hZ : e*(1-e)≤z := by
    rcases hi with ⟨hl,hr⟩
    fin_cases i <;> norm_num [z,seamBinProduct,seamBinLeft,seamBinRight,Matrix.cons_val_two,
      Matrix.cons_val_three] at hl hr ⊢
    · nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0≤3/4-e by linarith only [hr])]
    · nlinarith [sq_nonneg (e-1/2)]
    · nlinarith [sq_nonneg (e-1/2)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤e-3/8 by linarith only [hl])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤e-1/4 by linarith only [hl])]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤e-1/8 by linarith only [hl])]
  have hLin := (seam_ratio_convex he.1 (sub_nonneg.mpr he.2)).le_max_of_mem_Icc hT₀ hT₁ ht
  have hS : b≤1-(7/4)*(3/50)*(e/t+(1-e)/(1-t)) := by
    apply le_trans _ (sub_le_sub_left (mul_le_mul_of_nonneg_left hLin (by norm_num)) 1)
    simp only [max_def]
    split
    · rw [show e/(1/2:ℝ)+(1-e)/(1-1/2)=2 by ring]
      fin_cases i <;> norm_num [b,seamBinBase,Matrix.cons_val_two,Matrix.cons_val_three]
    · have hR := hi.2
      fin_cases i <;> norm_num [b,seamBinBase,seamBinRight,Matrix.cons_val_two,Matrix.cons_val_three] at hR ⊢ <;>
        linarith only [hR]
  have hSq := (seam_ratio_convex (sq_nonneg e) (sq_nonneg (1-e))).le_max_of_mem_Icc hT₀ hT₁ ht
  have hV : e^2/t+(1-e)^2/(1-t)≤v := by
    apply hSq.trans (max_le ?_ ?_)
    · have h := (seam_fraction_convex hT₀).le_max_of_mem_Icc (mem_univ _) (mem_univ _) hi
      apply h.trans (max_le ?_ ?_) <;> fin_cases i <;>
        norm_num [v,seamDeficitLimit,seamBinLeft,seamBinRight,Matrix.cons_val_two,Matrix.cons_val_three]
    · have h := (seam_fraction_convex hT₁).le_max_of_mem_Icc (mem_univ _) (mem_univ _) hi
      apply h.trans (max_le ?_ ?_) <;> fin_cases i <;>
        norm_num [v,seamDeficitLimit,seamBinLeft,seamBinRight,Matrix.cons_val_two,Matrix.cons_val_three]
  refine ⟨b,c,v,z,hb,hb₁,hc,hv,hS,hPow,hZ,hV,?_⟩
  fin_cases i <;> norm_num [c,v,z,seamBinPower,seamDeficitLimit,seamBinProduct,
    Matrix.cons_val_two,Matrix.cons_val_three]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 7000000

noncomputable def seamFaceTransfer (h : ℝ) : ℝ := 16*h/(4-2*h)

theorem seamFaceTransfer_bounds {h : ℝ} (hh : h∈Ioc (0:ℝ) (3/50)) :
    4*h≤seamFaceTransfer h ∧ seamFaceTransfer h≤24/97 := by
  have hp : 0<4-2*h := by linarith only [hh.2]
  constructor
  · apply (le_div_iff₀ hp).mpr
    nlinarith [sq_nonneg h]
  · apply (div_le_iff₀ hp).mpr
    linarith only [hh.2]

theorem seamBelowOne_deficit {p q h τ x y : ℝ}
    (hp : 1<p) (hp₂ : p≤7/4) (hq : 19/12≤q) (hq₂ : q≤2) (hpq : q*p=p+1)
    (hh : h∈Ioc (0:ℝ) (3/50)) (ht : τ∈Icc (27/200:ℝ) (1/2))
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (he : τ*x+(1-τ)*y=1-h) :
    moment q (x^p+y^p-1)+1-x^(p+1)-y^(p+1) <
      seamFaceTransfer h*(1-τ*x^(p+1)-(1-τ)*y^(p+1)) := by
  let A := 1-x
  let B := 1-y
  let e := τ*A/h
  have hτ : 0<τ := by linarith only [ht.1]
  have hτ₁ : 0<1-τ := by linarith only [ht.2]
  have hA : 0≤A := sub_nonneg.mpr hx.2
  have hB : 0≤B := sub_nonneg.mpr hy.2
  have hPath : τ*A+(1-τ)*B=h := by dsimp [A,B]; nlinarith only [he]
  have hE : e∈Icc (0:ℝ) 1 := ⟨div_nonneg (mul_nonneg hτ.le hA) hh.1.le,
    (div_le_one hh.1).mpr (by nlinarith only [hPath,mul_nonneg hτ₁.le hB])⟩
  obtain ⟨b,c,v,z,hb,hb₁,hc,hv,hbnd,hcp,hprod,hvnd,hstrict⟩ := seam_paired_bin_constants hE ht
  have hAR : A=h*(e/τ) := by dsimp [e]; field_simp [hh.1.ne',hτ.ne']
  have hBR : B=h*((1-e)/(1-τ)) := by
    dsimp [e]
    field_simp [hh.1.ne',hτ₁.ne']
    linear_combination hPath
  have hRatio : 0≤e/τ+(1-e)/(1-τ) := by
    exact add_nonneg (div_nonneg hE.1 hτ.le) (div_nonneg (sub_nonneg.mpr hE.2) hτ₁.le)
  have hP : 0≤p := by linarith only [hp]
  have hq₁ : 1<q := by linarith only [hq]
  have hAB : p*(A+B)≤(7/4)*(3/50)*(e/τ+(1-e)/(1-τ)) := by
    rw [hAR,hBR,←mul_add,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hRatio
    exact mul_le_mul hp₂ hh.2 hh.1.le (by norm_num)
  have hBase : b≤x^p+y^p-1 := by
    have hX := seam_power_tangent hp.le hx.1 hx.2
    have hY := seam_power_tangent hp.le hy.1 hy.2
    change 1-p*A≤x^p at hX
    change 1-p*B≤y^p at hY
    nlinarith only [hX,hY,hbnd,hAB]
  have hBase₀ := hb.trans_le hBase
  have hPower : (x^p+y^p-1)^(q-2)≤c := by
    have H := Real.rpow_le_rpow_of_nonpos hb hBase (sub_nonpos.mpr hq₂)
    have J := Real.rpow_le_rpow_of_exponent_ge hb hb₁ (show (-5:ℝ)/12≤q-2 by linarith only [hq])
    exact H.trans (J.trans hcp)
  have hpX : x^p≤1 := Real.rpow_le_one hx.1 hx.2 hP
  have hpY : y^p≤1 := Real.rpow_le_one hy.1 hy.2 hP
  have hCross := seam_cross_difference_upper hq₁ hq₂ hpX hpY hBase₀
  have hAx : 1-x^p≤p*A := by
    have := seam_power_tangent hp.le hx.1 hx.2
    change 1-p*A≤x^p at this
    linarith only [this]
  have hBy : 1-y^p≤p*B := by
    have := seam_power_tangent hp.le hy.1 hy.2
    change 1-p*B≤y^p at this
    linarith only [this]
  have hS : 0≤q*(q-1) := mul_nonneg (zero_lt_one.trans hq₁).le (sub_nonneg.mpr hq₁.le)
  have hRaw :
      (x^p+y^p-1)^q+1-(x^p)^q-(y^p)^q≤(p+1)*c*(A*B) := by
    apply hCross.trans
    have hC := mul_le_mul_of_nonneg_left hPower hS
    have hXY := mul_le_mul hAx hBy (sub_nonneg.mpr hpY) (mul_nonneg hP hA)
    have H := mul_le_mul hC hXY (mul_nonneg (sub_nonneg.mpr hpX) (sub_nonneg.mpr hpY))
      (mul_nonneg hS hc)
    have hu : q*(q-1)*p*p=p+1 := by
      have hp' : (q-1)*p=1 := by linarith only [hpq]
      calc
        _ = (q*p)*((q-1)*p) := by ring
        _ = _ := by rw [hpq,hp',mul_one]
    nlinarith only [H,show q*(q-1)*c*(p*A*(p*B))=(p+1)*c*(A*B) by
      calc
        _ = (q*(q-1)*p*p)*c*(A*B) := by ring
        _ = _ := by rw [hu]]
  have hFrac : (27/200)*(173/200)≤τ*(1-τ) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤173/200-τ by linarith only [ht.2])]
  have hz : 0≤z := (mul_nonneg hE.1 (sub_nonneg.mpr hE.2)).trans hprod
  have hABprod : A*B≤h^2*(z/((27/200)*(173/200))) := by
    have H : A*B=h^2*(e*(1-e)/(τ*(1-τ))) := by
      rw [hAR,hBR]
      field_simp [hτ.ne',hτ₁.ne']
    rw [H]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg h)
    exact (div_le_div_of_nonneg_right hprod (mul_nonneg hτ.le hτ₁.le)).trans
      (div_le_div_of_nonneg_left hz (by norm_num) hFrac)
  have hUpper : (x^p+y^p-1)^q+1-(x^p)^q-(y^p)^q≤
      (p+1)*h^2*(c*z/((27/200)*(173/200))) := by
    apply hRaw.trans
    have H := mul_le_mul_of_nonneg_left hABprod (mul_nonneg (by positivity : (0:ℝ)≤p+1) hc)
    linear_combination H
  have hVar : τ*A^2+(1-τ)*B^2≤h^2*v := by
    have H : τ*A^2+(1-τ)*B^2=h^2*(e^2/τ+(1-e)^2/(1-τ)) := by
      rw [hAR,hBR]
      field_simp [hτ.ne',hτ₁.ne']
    exact H.le.trans (mul_le_mul_of_nonneg_left hvnd (sq_nonneg h))
  have hSharp : 1-τ*x^(p+1)-(1-τ)*y^(p+1)≥
      (p+1)*h*(1-(7/8)*(3/50)*v) := by
    have hAt (a : ℝ) (ha : a∈Icc (0:ℝ) 1) :
        a^(p+1)≤1-(p+1)*(1-a)+(p+1)*(7/8)*(1-a)^2 := by
      have H := seam_power_taylor_upper (r:=p+1) (R:=1) (by linarith only [hp]) le_rfl ha.1 ha.2
      rw [Real.one_rpow,mul_one] at H
      have hC : (p+1)*(p+1-1)/2≤(p+1)*(7/8) := by
        have J := mul_nonneg (show 0≤p+1 by positivity) (show 0≤7/4-p by linarith only [hp₂])
        nlinarith only [J]
      nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg (1-a))]
    have A' := mul_le_mul_of_nonneg_left (hAt x hx) hτ.le
    have B' := mul_le_mul_of_nonneg_left (hAt y hy) hτ₁.le
    change τ*x^(p+1)≤τ*(1-(p+1)*A+(p+1)*(7/8)*A^2) at A'
    change (1-τ)*y^(p+1)≤(1-τ)*(1-(p+1)*B+(p+1)*(7/8)*B^2) at B'
    have G := mul_le_mul_of_nonneg_left hVar (show 0≤(p+1)*(7/8) by positivity)
    have W := mul_le_mul_of_nonneg_right hh.2 (mul_nonneg hh.1.le hv)
    have L := mul_le_mul_of_nonneg_left W (show 0≤(p+1)*(7/8) by positivity)
    have M := congrArg ((p+1)* ·) hPath
    nlinarith only [A',B',G,L,M]
  have hNonneg : 0≤1-(7/8)*(3/50)*v := by
    have H := div_nonneg (mul_nonneg hc hz) (by norm_num : (0:ℝ)≤(27/200)*(173/200))
    linarith only [hstrict,H]
  have hLower : (p+1)*h^2*(4*(1-(7/8)*(3/50)*v))≤
      seamFaceTransfer h*(1-τ*x^(p+1)-(1-τ)*y^(p+1)) := by
    have h₀ := hh.1
    have H := mul_le_mul (seamFaceTransfer_bounds hh).1 hSharp
      (mul_nonneg (by positivity : (0:ℝ)≤(p+1)*h) hNonneg)
      (le_trans (by positivity : 0≤4*h) (seamFaceTransfer_bounds hh).1)
    nlinarith only [H]
  have ep (u : ℝ) (hu : 0≤u) : (u^p)^q=u^(p+1) := by rw [←Real.rpow_mul hu,mul_comm p q,hpq]
  rw [moment,abs_of_pos hBase₀]
  rw [ep x hx.1,ep y hy.1] at hUpper
  have hFin := mul_lt_mul_of_pos_left hstrict (mul_pos (by positivity : 0<p+1) (sq_pos_of_pos hh.1))
  exact hUpper.trans_lt (hFin.trans_le hLower)


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 7000000

private theorem seam_three_quarters {a c : ℝ} (ha : 0≤a) (hc : 0≤c) (h : a^3≤c^4) :
    a^((3:ℝ)/4)≤c := by
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg ha _) hc (by decide : (4:ℕ)≠0)).mp
  rw [←Real.rpow_natCast,←Real.rpow_mul ha,show (3:ℝ)/4*(4:ℕ)=3 by norm_num]
  rwa [show a^(3:ℝ)=a^3 by exact_mod_cast Real.rpow_natCast a 3]

private theorem seam_far_signed_power {p q x τ : ℝ} (hp₂ : p≤7/4) (hq : 19/12≤q)
    (hx : x∈Icc (2:ℝ) 8) (ht : τ∈Icc (27/200:ℝ) (173/200)) :
    (24/97)*x*(x^(p-1)+(p-1)) < q/(1-τ)*(x-1) := by
  have hτ : 0<1-τ := by linarith only [ht.2]
  have hQ : (19/12)/(173/200)≤q/(1-τ) := by
    apply (le_div_iff₀ hτ).mpr
    linarith only [hq,ht.1]
  have box (lo hi c : ℝ) (hl : 1≤lo) (hlo : lo≤x) (hhi : x≤hi)
      (hc : 0≤c-3/4) (hvalue : hi^3≤(c-3/4)^4)
      (hconst : 24/97*c < ((19/12)/(173/200))*((lo-1)/lo)) :
      (24/97)*x*(x^(p-1)+(p-1)) < q/(1-τ)*(x-1) := by
    have hx1 := hl.trans hlo
    have H := (Real.rpow_le_rpow_of_exponent_le hx1 (show p-1≤3/4 by linarith only [hp₂])).trans
      (Real.rpow_le_rpow (zero_le_one.trans hx1) hhi (by norm_num))
    have W := H.trans (seam_three_quarters (zero_le_one.trans (hx1.trans hhi)) hc hvalue)
    have hC : x^(p-1)+(p-1)≤c := by linarith only [W,hp₂]
    have hCoef : ((lo-1)/lo)*x≤x-1 := by
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ (zero_lt_one.trans_le hl)).mpr (by linear_combination hlo)
    have hp₀ : 0<x := zero_lt_one.trans_le hx1
    have U := mul_le_mul_of_nonneg_left hC (show 0≤(24/97)*x by positivity)
    have V := mul_lt_mul_of_pos_right hconst hp₀
    have X := mul_le_mul_of_nonneg_left hCoef (show 0≤(19/12)/(173/200) by norm_num)
    have Y := mul_le_mul_of_nonneg_right hQ (show 0≤x-1 by linarith only [hx1])
    linear_combination U+V+X+Y
  by_cases h3 : x≤3
  · exact box 2 3 (31/10) (by norm_num) hx.1 h3 (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : x≤5
  · exact box 3 5 (41/10) (by norm_num) (lt_of_not_ge h3).le h5 (by norm_num) (by norm_num) (by norm_num)
  exact box 5 8 (111/20) (by norm_num) (lt_of_not_ge h5).le hx.2 (by norm_num) (by norm_num) (by norm_num)

private theorem seam_power_taylor_small {p a : ℝ} (hp : 1<p) (hp₂ : p≤7/4) (ha : 0≤a) (ha₂ : a≤2) :
    a^(p+1)≤1+(p+1)*(a-1)+(p+1)*(3/2)*(a-1)^2 := by
  have H := seam_power_taylor_upper (r:=p+1) (R:=2) (by linarith only [hp]) (by norm_num) ha ha₂
  rw [show p+1-2=p-1 by ring,show p+1-1=p by ring] at H
  have hT : (2:ℝ)^(p-1)≤12/7 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (show p-1≤3/4 by linarith only [hp₂])).trans (seam_three_quarters (by norm_num) (by norm_num) (by norm_num))
  have J : p*(2:ℝ)^(p-1)≤3 := by
    simpa only [show (7/4:ℝ)*(12/7)=3 by norm_num] using
      mul_le_mul hp₂ hT (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)≤7/4)
  have K := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left J (show 0≤(p+1)/2 by positivity)) (sq_nonneg (a-1))
  linear_combination H+K

theorem seamSplitOne_deficit {p q h τ x y : ℝ}
    (hp : 1<p) (hp₂ : p≤7/4) (hq : 19/12≤q) (hq₂ : q≤2) (hpq : q*p=p+1)
    (hh : h∈Ioc (0:ℝ) (3/50)) (ht : τ∈Icc (27/200:ℝ) (173/200))
    (hx : 1≤x) (hy : y∈Icc (0:ℝ) 1) (he : τ*x+(1-τ)*y=1-h) :
    moment q (x^p+y^p-1)+1-x^(p+1)-y^(p+1) <
      seamFaceTransfer h*(1-τ*x^(p+1)-(1-τ)*y^(p+1)) := by
  have hq₁ : 1<q := by linarith only [hq]
  have hq₀ := zero_lt_one.trans hq₁
  have hτ : 0<τ := by linarith only [ht.1]
  have hτ₁ : 0<1-τ := by linarith only [ht.2]
  have hK₀ : 0<seamFaceTransfer h := (mul_pos (by norm_num : (0:ℝ)<4) hh.1).trans_le
    (seamFaceTransfer_bounds hh).1
  have hK := (seamFaceTransfer_bounds hh).2
  have hx₀ := zero_le_one.trans hx
  have hX : 1≤x^p := by
    simpa using (Real.rpow_le_rpow zero_le_one hx (by linarith only [hp] : 0≤p))
  have hY : y^p≤1 := Real.rpow_le_one hy.1 hy.2 (by linarith only [hp])
  have e (u : ℝ) (hu : 0≤u) : (u^p)^q=u^(p+1) := by rw [←Real.rpow_mul hu,mul_comm p q,hpq]
  have hR₀ : 0≤x^p+y^p-1 := by linarith only [hX,Real.rpow_nonneg hy.1 p]
  rw [moment,abs_of_nonneg hR₀]
  rcases hx.eq_or_lt with rfl | hx₁
  · have hYlt : y<1 := by
      by_contra! hYlt
      have H := mul_nonneg hτ₁.le (sub_nonneg.mpr hYlt)
      nlinarith only [he,hh.1,H]
    have H : y^(p+1)<1 := by
      simpa using (Real.rpow_lt_rpow hy.1 hYlt (by linarith only [hp] : 0<p+1))
    simp only [Real.one_rpow,add_sub_cancel_left,mul_one]
    rw [e y hy.1]
    have W := mul_pos hτ₁ (sub_pos.mpr H)
    have V := mul_pos hK₀ W
    nlinarith only [V]
  let v := τ/(1-τ)*(x-1)
  let y₀ := 1-v
  have hv : 0≤v := mul_nonneg (div_nonneg hτ.le hτ₁.le) (sub_nonneg.mpr hx)
  have hvE : (1-τ)*v=τ*(x-1) := by dsimp [v]; field_simp [hτ₁.ne']
  have hy₀e : τ*x+(1-τ)*y₀=1 := by dsimp [y₀]; nlinarith only [hvE]
  have hpy : y≤y₀ := by
    apply le_of_mul_le_mul_left _ hτ₁
    linarith only [hh.1,he,hy₀e]
  have hy₀low := hy.1.trans hpy
  have hy₀high : y₀≤1 := by dsimp [y₀]; linarith only [hv]
  have hW : τ*x^(p+1)+(1-τ)*y^(p+1)-1≤τ*x^(p+1)+(1-τ)*y₀^(p+1)-1 := by
    have H := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy.1 hpy (by linarith only [hp] : 0≤p+1)) hτ₁.le
    linarith only [H]
  have hYL : y^p≤y := Real.rpow_le_self_of_le_one hy.1 hy.2 hp.le
  have hV : v≤1-y^p := by dsimp [y₀] at hpy; linarith only [hpy,hYL]
  have hG : q*v*(x-1)≤x^(p+1)+y^(p+1)-1-(x^p+y^p-1)^q := by
    have H := seam_cross_difference_lower_of_order hq₁ hq₂ hX (Real.rpow_nonneg hy.1 p) hY
    have hInv : p*(q-1)=1 := by linarith only [hpq]
    rw [←Real.rpow_mul hx₀,hInv,Real.rpow_one,e x hx₀,e y hy.1] at H
    have W := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV hq₀.le) (sub_nonneg.mpr hx)
    exact W.trans H
  suffices hOpt : seamFaceTransfer h*(τ*x^(p+1)+(1-τ)*y₀^(p+1)-1)<q*v*(x-1) by
    have H := (mul_le_mul_of_nonneg_left hW hK₀.le).trans_lt (hOpt.trans_le hG)
    nlinarith only [H]
  by_cases hx₂ : x≤2
  · have W := mul_le_mul_of_nonneg_left (seam_power_taylor_small hp hp₂ hx₀ hx₂) hτ.le
    have Z := mul_le_mul_of_nonneg_left (seam_power_taylor_small hp hp₂
      hy₀low (hy₀high.trans (by norm_num))) hτ₁.le
    have hVar : τ*(x-1)^2+(1-τ)*(y₀-1)^2=v*(x-1) := by
      dsimp [y₀,v]
      field_simp [hτ₁.ne'] <;> ring
    have hLin : τ*(x-1)+(1-τ)*(y₀-1)=0 := by nlinarith only [hy₀e]
    have hQuad : τ*x^(p+1)+(1-τ)*y₀^(p+1)-1≤(p+1)*(3/2)*v*(x-1) := by
      have V := congrArg ((p+1)*(3/2)* ·) hVar
      have J := congrArg ((p+1)* ·) hLin
      nlinarith only [W,Z,V,J]
    have hC : seamFaceTransfer h*p*(3/2)<1 := by
      have H := mul_le_mul hK hp₂ (show 0≤p by positivity) (by norm_num : (0:ℝ)≤24/97)
      linarith only [H]
    have hSmall : seamFaceTransfer h*(p+1)*(3/2)<q := by
      have H := mul_lt_mul_of_pos_left hC hq₀
      linear_combination H - seamFaceTransfer h*(3/2)*hpq
    have hMul : 0<v*(x-1) := by dsimp [v]; positivity
    have H := mul_le_mul_of_nonneg_left hQuad hK₀.le
    have J := mul_lt_mul_of_pos_right hSmall hMul
    nlinarith only [H,J]
  · have hFar : x∈Icc (2:ℝ) 8 := by
      have H := mul_le_mul_of_nonneg_right ht.1 hx₀
      have W := mul_nonneg hτ₁.le hy₀low
      exact ⟨(lt_of_not_ge hx₂).le,by linarith only [H,W,hy₀e]⟩
    have hR := seam_far_signed_power hp₂ hq hFar ht
    have hYL : y₀^(p+1)≤y₀ := Real.rpow_le_self_of_le_one hy₀low hy₀high (by linarith only [hp])
    have hPower : x^(p+1)=x*x^p := by rw [add_comm p 1,Real.rpow_add' hx₀ (by linarith only [hp]),Real.rpow_one]
    have hQuad : τ*x^(p+1)+(1-τ)*y₀^(p+1)-1≤τ*x*(x^p-1) := by
      have H := mul_le_mul_of_nonneg_left hYL hτ₁.le
      rw [hPower]
      nlinarith only [H,hy₀e]
    have hJ := rpow_sub_upper hp (hp₂.trans (by norm_num)) (by norm_num : (0:ℝ)<1) le_rfl hx
    rw [Real.one_rpow,Real.one_rpow,mul_one] at hJ
    have hSplit : x^p=x*x^(p-1) := by
      calc
        x^p=x^(1+(p-1)) := by rw [show 1+(p-1)=p by ring]
        _=x*x^(p-1) := by rw [Real.rpow_add' hx₀ (by linarith only [hp]),Real.rpow_one]
    have hS : x^p-1≤(x-1)*(x^(p-1)+(p-1)) := by
      rw [hSplit]
      nlinarith only [hJ]
    have hL := mul_le_mul_of_nonneg_left hQuad hK₀.le
    have hM := mul_le_mul_of_nonneg_left hS (show 0≤seamFaceTransfer h*τ*x by positivity)
    have hB := mul_le_mul_of_nonneg_right hK
      (show 0≤τ*x*(x-1)*(x^(p-1)+(p-1)) by positivity)
    have hF := mul_lt_mul_of_pos_left hR (show 0<τ*(x-1) by positivity)
    dsimp [v]
    linear_combination hL+hM+hB+hF


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4500000

def seamFaceRatios (h τ : ℝ) : Fin 3 → ℝ := ![1-h,1-τ,τ]

noncomputable def seamFaceBeta (h τ : ℝ) : Fin 3 → ℝ :=
  let K := seamFaceTransfer h
  ![K-1,1-K*(1-τ),1-K*τ]

theorem seam_near_half_chart_zero {h τ t : ℝ} (hh : h∈Ioc (0:ℝ) (3/50))
    (hτ : τ∈Icc (27/200:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) 1) :
    0<faceChartMargin criticalQ (seamFaceBeta h τ) 0 (seamFaceRatios h τ) t := by
  let q := criticalQ
  let p := variationR q
  let x := (1-t)*(1-h)/τ
  let y := t*(1-h)/(1-τ)
  have hqC := criticalQ_tight_rational_bounds
  have hq : 19/12≤q := (by norm_num : (19/12:ℝ)≤((780239/492276:ℚ):ℝ)).trans hqC.1
  have hq₂ : q<2 := hqC.2.trans_lt (by norm_num)
  have hq₁ : 1<q := by linarith only [hq]
  have hp : 1<p := variationR_gt_one hq₁ hq₂
  have hp₂ : p≤7/4 := by
    exact (div_le_iff₀ (sub_pos.mpr hq₁)).mpr (by linarith only [hq])
  have hpq : q*p=p+1 := variationP_eq hq₁
  have hT : 0<τ := by linarith only [hτ.1]
  have hT' : 0<1-τ := by linarith only [hτ.2]
  have hH : 0≤1-h := by linarith only [hh.2]
  have hx : 0≤x := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hH) hT.le
  have hy : 0≤y := div_nonneg (mul_nonneg ht.1 hH) hT'.le
  have hMean : τ*x+(1-τ)*y=1-h := by
    dsimp only [x,y]
    field_simp [hT.ne',hT'.ne'] <;> ring
  have hBoth : x≤1 ∨ y≤1 := by
    by_contra! hBoth
    have a := mul_pos hT (sub_pos.mpr hBoth.1)
    have b := mul_pos hT' (sub_pos.mpr hBoth.2)
    nlinarith only [a,b,hMean,hh.1]
  have hDefect : moment q (x^p+y^p-1)+1-x^(p+1)-y^(p+1) <
      seamFaceTransfer h*(1-τ*x^(p+1)-(1-τ)*y^(p+1)) := by
    rcases le_or_gt x 1 with hx₁ | hx₁
    · rcases le_or_gt y 1 with hy₁ | hy₁
      · exact seamBelowOne_deficit hp hp₂ hq hq₂.le hpq hh hτ ⟨hx,hx₁⟩ ⟨hy,hy₁⟩ hMean
      · have hU : 1-τ∈Icc (27/200:ℝ) (173/200) := ⟨by linarith only [hτ.2],by linarith only [hτ.1]⟩
        have hS : (1-τ)*y+(1-(1-τ))*x=1-h := by linear_combination hMean
        have H := seamSplitOne_deficit hp hp₂ hq hq₂.le hpq hh hU hy₁.le ⟨hx,hx₁⟩ hS
        rw [add_comm (y^p),show 1-(1-τ)=τ by ring] at H
        nlinarith only [H]
    · have hY := hBoth.resolve_left (not_le.mpr hx₁)
      have hU : τ∈Icc (27/200:ℝ) (173/200) := ⟨hτ.1,by linarith only [hτ.2]⟩
      exact seamSplitOne_deficit hp hp₂ hq hq₂.le hpq hh hU hx₁.le ⟨hy,hY⟩ hMean
  change 0<seamFaceTransfer h-1+(1-seamFaceTransfer h*(1-τ))*y^(p+1)+
    (1-seamFaceTransfer h*τ)*x^(p+1)-moment q (y^p+x^p-1)
  rw [add_comm (y^p)]
  nlinarith only [hDefect]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 7000000

private theorem middle_chart_polynomial {x y : ℝ} (hx : x∈Ico (0:ℝ) 1)
    (hy : 0≤y) (hline : 1-2*x≤y) :
    0<(1-x)*(x*((1-24/97)*x-24/97))+y*(y-(24/97)*(1-x)) := by
  let k : ℝ := 24/97
  have hX := sub_pos.mpr hx.2
  change 0<(1-x)*(x*((1-k)*x-k))+y*(y-k*(1-x))
  by_cases h4 : 2/5≤x
  · have A : x*((1-k)*x-k)≥(2/5)*((1-k)*(2/5)-k) := by
      apply mul_le_mul h4 _ (by norm_num [k]) (by linarith only [h4])
      dsimp [k]
      linarith only [h4]
    have B : k^2*(1-x)/4≤k^2*(3/5)/4 := by
      dsimp [k]
      linarith only [h4]
    have C : 0<x*((1-k)*x-k)-k^2*(1-x)/4 := by
      dsimp [k] at A B ⊢
      linarith only [A,B]
    have J := mul_pos hX C
    calc
      0 < (1-x)*(x*((1-k)*x-k)-k^2*(1-x)/4)+(y-k*(1-x)/2)^2 :=
        add_pos_of_pos_of_nonneg J (sq_nonneg _)
      _ = _ := by ring
  have h4u : x≤2/5 := (lt_of_not_ge h4).le
  by_cases h1 : x≤1/4
  · have H : (1-x)*(x*((1-k)*x-k))≥-k/4 := by
      have A := mul_nonneg (show 0≤1-k by norm_num [k]) (sq_nonneg x)
      have B := mul_nonneg hX.le A
      have C := mul_nonneg (show 0≤k by norm_num [k]) (sq_nonneg x)
      dsimp [k] at B C ⊢
      nlinarith only [B,C,h1]
    have hy₀ : 1/2≤y := by linarith only [hline,h1]
    have J : y*(y-k*(1-x))≥(1/2)*(1/2-k) := by
      apply mul_le_mul hy₀ _ (by norm_num [k]) hy
      dsimp [k]
      nlinarith only [hy₀,hx.1]
    dsimp [k] at H J ⊢
    linarith only [H,J]
  have h1l : 1/4≤x := (lt_of_not_ge h1).le
  by_cases h3 : x≤1/3
  · have H : (1-x)*(x*((1-k)*x-k))≥(1/3)*((1-k)*(1/4)-k) := by
      have hx' : (1-x)*x≤1/3 := by nlinarith only [h3,sq_nonneg x]
      have hG : (1-k)*(1/4)-k≤(1-k)*x-k := by dsimp [k]; linarith only [h1l]
      have O := mul_le_mul_of_nonneg_left hG (mul_nonneg hX.le hx.1)
      have P := mul_le_mul_of_nonpos_right hx' (show (1-k)*(1/4)-k≤0 by norm_num [k])
      linear_combination P+O
    have hy₀ : 1/3≤y := by linarith only [hline,h3]
    have J : y*(y-k*(1-x))≥(1/3)*(1/3-(3/4)*k) := by
      apply mul_le_mul hy₀ _ (by norm_num [k]) hy
      dsimp [k]
      linarith only [hy₀,h1l]
    dsimp [k] at H J ⊢
    linarith only [H,J]
  have h3l : 1/3≤x := (lt_of_not_ge h3).le
  have H : 0≤(1-x)*(x*((1-k)*x-k)) :=
    mul_nonneg hX.le (mul_nonneg hx.1 (by dsimp [k]; linarith only [h3l]))
  have hy₀ : 1/5≤y := by linarith only [hline,h4u]
  have J : 0<y*(y-k*(1-x)) := mul_pos (by linarith only [hy₀])
    (by dsimp [k]; linarith only [hy₀,h3l])
  linarith only [H,J]

private theorem middle_chart_small_sum {p q h τ x y : ℝ} (hp : 1<p) (hp₂ : p≤2) (hq : 1<q)
    (hh : h∈Ioc (0:ℝ) (3/50)) (ht : τ∈Icc (27/200:ℝ) (1/2))
    (hx : 0≤x) (hy : 0≤y) (he : (1-h)*x+τ*y=1-τ) (hSum : x^p+y^p≤1) :
    moment q (x^p+y^p-1) <
      1-seamFaceTransfer h*(1-τ)+(seamFaceTransfer h-1)*x^(p+1)+
      (1-seamFaceTransfer h*τ)*y^(p+1) := by
  let K := seamFaceTransfer h
  let k : ℝ := 24/97
  have hK₀ : 0<K := (mul_pos (by norm_num : (0:ℝ)<4) hh.1).trans_le (seamFaceTransfer_bounds hh).1
  have hK : K≤k := (seamFaceTransfer_bounds hh).2
  have ht1 : 0≤τ := by linarith only [ht.1]
  have hp0 : 0<p := by linarith only [hp]
  have hX : x<1 := by
    by_contra! h1
    have A := mul_nonneg (show 0≤1-h by linarith only [hh.2]) (sub_nonneg.mpr h1)
    have B := mul_nonneg ht1 hy
    nlinarith only [A,B,he,hh.2,ht.1]
  have hY : y≤1 := by
    have H : y^p≤1 := (le_add_of_nonneg_left (Real.rpow_nonneg hx p)).trans hSum
    exact (Real.rpow_le_rpow_iff hy zero_le_one hp0).mp (by simpa using H)
  have hXsq : x^2≤x^p := by
    rcases hx.eq_or_lt with rfl | hx0
    · simp [Real.zero_rpow hp0.ne']
    rw [←show x^(2:ℝ)=x^2 by exact_mod_cast Real.rpow_natCast x 2]
    exact Real.rpow_le_rpow_of_exponent_ge hx0 hX.le hp₂
  have hYsq : y^2≤y^p := by
    rcases hy.eq_or_lt with rfl | hy0
    · simp [Real.zero_rpow hp0.ne']
    rw [←show y^(2:ℝ)=y^2 by exact_mod_cast Real.rpow_natCast y 2]
    exact Real.rpow_le_rpow_of_exponent_ge hy0 hY hp₂
  have hX3 : x^3≤1-τ := by
    have H : (47/50)*x≤1-τ := by
      have B := mul_le_mul_of_nonneg_right (show (47/50:ℝ)≤1-h by linarith only [hh.2]) hx
      have C := mul_nonneg ht1 hy
      linarith only [B,C,he]
    have hLE : x≤(1-τ)/(47/50) := (le_div_iff₀ (by norm_num : (0:ℝ)<47/50)).mpr
      (by linarith only [H])
    have hU : 0≤1-τ := by linarith only [ht.2]
    have S := pow_le_pow_left₀ hx hLE 3
    have T := pow_le_pow_left₀ hU (show 1-τ≤173/200 by linarith only [ht.1]) 2
    have M := mul_le_mul_of_nonneg_right T hU
    calc
      x^3≤((1-τ)/(47/50))^3 := S
      _≤1-τ := by
        have N := mul_nonneg hU (show (0:ℝ)≤(47/50)^3-(173/200)^2 by norm_num)
        rw [div_pow,div_le_iff₀ (by norm_num : (0:ℝ)<(47/50)^3)]
        nlinarith only [M,N]
  have hLine : 1-2*x≤y := by
    have A := mul_nonneg hh.1.le hx
    have B := mul_le_mul_of_nonneg_right ht.2 (by linarith only [hy] : 0≤1+y)
    nlinarith only [A,B,he]
  have hTau : (1-x)≤τ*(1+y) := by
    have A := mul_nonneg hh.1.le hx
    nlinarith only [he,A]
  have hTau2 : 1-τ≤x+(1-x)*y := by
    have hg : 0<1+y := by positivity
    have h₁ : 1-τ≤(x+y)/(1+y) := (le_div_iff₀ hg).mpr (by nlinarith only [hTau])
    apply h₁.trans ((div_le_iff₀ hg).mpr ?_)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hX.le) (sq_nonneg y)]
  have hPol := middle_chart_polynomial ⟨hx,hX⟩ hy hLine
  have qx : x^(p+1)=x*x^p := by
    rw [add_comm p 1,Real.rpow_add' hx (by linarith only [hp]),Real.rpow_one]
  have hm₀ : 0≤1-(x^p+y^p) := sub_nonneg.mpr hSum
  have hm₁ : 1-(x^p+y^p)≤1 := by
    linarith only [Real.rpow_nonneg hx p,Real.rpow_nonneg hy p]
  have hM := Real.rpow_le_self_of_le_one hm₀ hm₁ hq.le
  have hA : 0≤1-x+K*x := add_nonneg (sub_nonneg.mpr hX.le) (mul_nonneg hK₀.le hx)
  have hB := mul_le_mul_of_nonneg_left hXsq hA
  have hC : 0≤(1-K*τ)*y^(p+1) := by
    have X := mul_le_mul hK ht.2 ht1 (by norm_num [k] : 0≤k)
    exact mul_nonneg (by dsimp [k] at X; linarith only [X]) (Real.rpow_nonneg hy _)
  have hD := mul_le_mul_of_nonpos_right hK (show x^3-(1-τ)≤0 by linarith only [hX3])
  have hE := mul_le_mul_of_nonneg_left hTau2 (show 0≤k by norm_num [k])
  rw [moment,abs_of_nonpos (sub_nonpos.mpr hSum),neg_sub,qx]
  change (1-(x^p+y^p))^q < 1-K*(1-τ)+(K-1)*(x*x^p)+(1-K*τ)*y^(p+1)
  dsimp [k] at hD hE hPol
  nlinarith only [hM,hB,hYsq,hC,hD,hE,hPol]

private theorem middle_chart_large_sum {p q h τ x y : ℝ} (hp : 1<p) (hp₂ : p≤7/4) (hq : 1<q)
    (hpq : q*p=p+1) (hh : h∈Ioc (0:ℝ) (3/50)) (ht : τ∈Icc (27/200:ℝ) (1/2))
    (hx : 0≤x) (hy : 0≤y) (he : (1-h)*x+τ*y=1-τ) (hSum : 1≤x^p+y^p) :
    moment q (x^p+y^p-1) <
      1-seamFaceTransfer h*(1-τ)+(seamFaceTransfer h-1)*x^(p+1)+
      (1-seamFaceTransfer h*τ)*y^(p+1) := by
  let K := seamFaceTransfer h
  let z := x^p+y^p-1
  have hp0 : 0≤p := by linarith only [hp]
  have hK₀ : 0<K := (mul_pos (by norm_num : (0:ℝ)<4) hh.1).trans_le (seamFaceTransfer_bounds hh).1
  have hK := (seamFaceTransfer_bounds hh).2
  have hK₁ : K≤1 := hK.trans (by norm_num)
  have hτ : 0<τ := by linarith only [ht.1]
  have hm : 0≤1-h := by linarith only [hh.2]
  have hx₁ : x≤1 := by
    by_contra! H
    have A := mul_nonneg hm (sub_nonneg.mpr H.le)
    have B := mul_nonneg hτ.le hy
    nlinarith only [A,B,he,hh.2,ht.1]
  have hy₁ : y≤173/27 := by
    have A := mul_le_mul_of_nonneg_right ht.1 hy
    have B := mul_nonneg hm hx
    linarith only [A,B,he,ht.1]
  have hpC : (173/27:ℝ)^((3:ℝ)/4)≤97/24 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num : (0:ℝ)≤97/24)
      (by decide : (4:ℕ)≠0)).mp
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : (0:ℝ)≤173/27),
      show (3:ℝ)/4*(4:ℕ)=3 by norm_num,show (173/27:ℝ)^(3:ℝ)=(173/27)^3 by exact_mod_cast Real.rpow_natCast (173/27:ℝ) 3]
    norm_num
  have hyC : y^(p-1)≤97/24 := (Real.rpow_le_rpow hy hy₁ (by linarith only [hp])).trans
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (show p-1≤3/4 by linarith only [hp₂])).trans hpC)
  have hY : K*τ*y^p≤τ*y := by
    have H : K*y^(p-1)≤1 := by
      have C := mul_le_mul hK hyC (Real.rpow_nonneg hy _) (by norm_num : (0:ℝ)≤24/97)
      nlinarith only [C]
    have J := mul_le_mul_of_nonneg_right H (mul_nonneg hτ.le hy)
    have hPy : y^p=y*y^(p-1) := by
      calc
        _=y^(1+(p-1)) := by rw [show 1+(p-1)=p by ring]
        _=_ := by rw [Real.rpow_add' hy (by linarith only [hp]),Real.rpow_one]
    rw [hPy]
    nlinarith only [J]
  have hX : x^p≤x := Real.rpow_le_self_of_le_one hx hx₁ hp.le
  have hDiff : K*τ*y^p≤1-x^p := by
    have h1 := mul_le_mul_of_nonneg_left hx₁ hh.1.le
    nlinarith only [hY,hX,h1,hh.2,ht.1,he]
  have hz : 0≤z := sub_nonneg.mpr hSum
  have hz1 : z≤y^p := by dsimp [z]; linarith only [hX,hx₁]
  have hCoeff : z≤(1-K*τ)*y^p := by dsimp [z]; nlinarith only [hDiff]
  have hMoment : moment q z≤(1-K*τ)*y^(p+1) := by
    have H := Real.rpow_le_rpow hz hz1 (sub_nonneg.mpr hq.le)
    have hInv : p*(q-1)=1 := by linarith only [hpq]
    rw [←Real.rpow_mul hy,hInv,Real.rpow_one] at H
    have J := mul_le_mul H hCoeff hz hy
    have hP : y^(p+1)=y*y^p := by
      rw [add_comm p 1,Real.rpow_add' hy (by linarith only [hp]),Real.rpow_one]
    rw [moment,abs_of_nonneg hz,show q=(q-1)+1 by ring,Real.rpow_add' hz (by linarith only [hq]),
      Real.rpow_one,hP]
    nlinarith only [J]
  have hXP : x^(p+1)≤1 := Real.rpow_le_one hx hx₁ (by linarith only [hp])
  have W := mul_nonneg (sub_nonneg.mpr hK₁) (sub_nonneg.mpr hXP)
  have G := mul_pos hK₀ hτ
  change moment q z < 1-K*(1-τ)+(K-1)*x^(p+1)+(1-K*τ)*y^(p+1)
  nlinarith only [hMoment,W,G]

theorem seam_near_half_chart_one {h τ t : ℝ} (hh : h∈Ioc (0:ℝ) (3/50))
    (hτ : τ∈Icc (27/200:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) 1) :
    0<faceChartMargin criticalQ (seamFaceBeta h τ) 1 (seamFaceRatios h τ) t := by
  let q := criticalQ
  let p := variationR q
  let x := t*(1-τ)/(1-h)
  let y := (1-t)*(1-τ)/τ
  have hqC := criticalQ_tight_rational_bounds
  have hq' : 19/12≤q := (by norm_num : (19/12:ℝ)≤((780239/492276:ℚ):ℝ)).trans hqC.1
  have hq₂ : q<2 := hqC.2.trans_lt (by norm_num)
  have hq : 1<q := by linarith only [hq']
  have hp : 1<p := variationR_gt_one hq hq₂
  have hp₂ : p≤7/4 := (div_le_iff₀ (sub_pos.mpr hq)).mpr (by linarith only [hq'])
  have hpq : q*p=p+1 := variationP_eq hq
  have ha : 0<1-h := by linarith only [hh.2]
  have hb : 0<1-τ := by linarith only [hτ.2]
  have hc : 0<τ := by linarith only [hτ.1]
  have hx : 0≤x := div_nonneg (mul_nonneg ht.1 hb.le) ha.le
  have hy : 0≤y := div_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hb.le) hc.le
  have he : (1-h)*x+τ*y=1-τ := by
    dsimp [x,y]
    field_simp [ha.ne',hc.ne'] <;> ring
  change 0<1-seamFaceTransfer h*(1-τ)+(seamFaceTransfer h-1)*x^(p+1)+
    (1-seamFaceTransfer h*τ)*y^(p+1)-moment q (x^p+y^p-1)
  apply sub_pos.mpr
  rcases le_total (x^p+y^p) 1 with H | H
  · exact middle_chart_small_sum hp (hp₂.trans (by norm_num)) hq hh hτ hx hy he H
  · exact middle_chart_large_sum hp hp₂ hq hpq hh hτ hx hy he H


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace SeamFaceIntervals

local notation "C" => CheckedInterval
local notation "c" => CheckedInterval.point

def ratios (h τ : C) : Fin 3 → C := ![c 1-h,c 1-τ,τ]

theorem ratios_bounds {H T : C} {h τ : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) :
    ∀ i,(ratios H T i).Bounds (seamFaceRatios h τ i) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  intro i
  fin_cases i
  · exact CheckedInterval.sub_bounds h1 hH
  · exact CheckedInterval.sub_bounds h1 hT
  · exact hT

def transfer (h : C) : C := c 16*h/(c 4-c 2*h)

theorem transfer_bounds {H : C} {h : ℝ} (hH : H.Bounds h) :
    (transfer H).Bounds (seamFaceTransfer h) := by
  have h2 : (c 2).Bounds (2:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 2
  have h4 : (c 4).Bounds (4:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 4
  have h16 : (c 16).Bounds (16:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 16
  exact CheckedInterval.div_bounds (CheckedInterval.mul_bounds h16 hH)
    (CheckedInterval.sub_bounds h4 (CheckedInterval.mul_bounds h2 hH))

def budget (h τ : C) : Fin 3 → C :=
  let K := transfer h
  ![K-c 1,c 1-K*(c 1-τ),c 1-K*τ]

theorem budget_bounds {H T : C} {h τ : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) :
    ∀ i,(budget H T i).Bounds (seamFaceBeta h τ i) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  have hK := transfer_bounds hH
  intro i
  fin_cases i
  · exact CheckedInterval.sub_bounds hK h1
  · exact CheckedInterval.sub_bounds h1 (CheckedInterval.mul_bounds hK (CheckedInterval.sub_bounds h1 hT))
  · exact CheckedInterval.sub_bounds h1 (CheckedInterval.mul_bounds hK hT)

structure Grids where
  q : ExponentGrid 128
  r : ExponentGrid 128
  p : ExponentGrid 128

structure Grids.Sound (G : Grids) (q : ℝ) : Prop where
  qBound : ∀ {a : C} {x : ℝ}, a.Bounds x → (CheckedInterval.power G.q (by decide) a).Bounds (x^q)
  rBound : ∀ {a : C} {x : ℝ}, a.Bounds x →
    (CheckedInterval.power G.r (by decide) a).Bounds (x^(variationR q))
  pBound : ∀ {a : C} {x : ℝ}, a.Bounds x →
    (CheckedInterval.power G.p (by decide) a).Bounds (x^(variationP q))

def criticalGrids : Grids := ⟨faceGrid_q,faceGrid_r,faceGrid_p⟩

open FaceIntervals in
theorem criticalGrids_sound : criticalGrids.Sound criticalQ := by
  have hqb : (qLower:ℝ)≤criticalQ ∧ criticalQ≤qUpper := criticalQ_tight_rational_bounds
  have hL : (0:ℝ)<(qLower:ℝ)-1 := by norm_num [qLower]
  have hQ : 0<criticalQ-1 := hL.trans_le (sub_le_sub_right hqb.1 1)
  have hrb : (rLower:ℝ)≤variationR criticalQ ∧ variationR criticalQ≤(rUpper:ℝ) := by
    unfold rLower rUpper variationR
    push_cast
    exact ⟨one_div_le_one_div_of_le hQ (sub_le_sub_right hqb.2 1),
      one_div_le_one_div_of_le hL (sub_le_sub_right hqb.1 1)⟩
  have lp : ((rLower+1:ℚ):ℝ)≤variationP criticalQ := by
    simpa only [Rat.cast_add,Rat.cast_one,variationP] using add_le_add_left hrb.1 1
  have up : variationP criticalQ≤((rUpper+1:ℚ):ℝ) := by
    simpa only [Rat.cast_add,Rat.cast_one,variationP] using add_le_add_left hrb.2 1
  exact ⟨fun h => CheckedInterval.power_bounds (by decide) faceGrid_q_valid (by norm_num [qLower])
      hqb.1 hqb.2 (hqb.2.trans (by norm_num [qUpper])) h,
    fun h => CheckedInterval.power_bounds (by decide) faceGrid_r_valid (by norm_num [rLower,qUpper])
      hrb.1 hrb.2 (hrb.2.trans (by norm_num [rUpper,qLower])) h,
    fun h => CheckedInterval.power_bounds (by decide) faceGrid_p_valid (by norm_num [rLower,qUpper])
      lp up (up.trans (by norm_num [rUpper,qLower])) h⟩

def margin (G : Grids) (i : Fin 3) (h τ t : C) : C :=
  let u := ratios h τ
  let j := faceChartSecond i
  let k := faceChartThird i
  let U := FaceIntervals.lowRatio i j u t
  let V := FaceIntervals.highRatio i k u t
  let X := CheckedInterval.power G.r (by decide) U+CheckedInterval.power G.r (by decide) V-c 1
  let β := budget h τ
  β i+β j*CheckedInterval.power G.p (by decide) U+β k*CheckedInterval.power G.p (by decide) V-
    CheckedInterval.power G.q (by decide) X.absolute

theorem margin_bounds {G : Grids} {q : ℝ} (hG : G.Sound q)
    (i : Fin 3) {H T S : C} {h τ t : ℝ} (hH : H.Bounds h) (hT : T.Bounds τ) (hS : S.Bounds t) :
    (margin G i H T S).Bounds (faceChartMargin q (seamFaceBeta h τ) i (seamFaceRatios h τ) t) := by
  have h1 : (c 1).Bounds (1:ℝ) := by exact_mod_cast CheckedInterval.point_bounds 1
  let j := faceChartSecond i
  let k := faceChartThird i
  have hu := ratios_bounds hH hT
  have hU := CheckedInterval.div_bounds (CheckedInterval.mul_bounds hS (hu i)) (hu j)
  have hV := CheckedInterval.div_bounds (CheckedInterval.mul_bounds (CheckedInterval.sub_bounds h1 hS) (hu i)) (hu k)
  have hX := CheckedInterval.sub_bounds (CheckedInterval.add_bounds (hG.rBound hU) (hG.rBound hV)) h1
  have hβ := budget_bounds hH hT
  exact CheckedInterval.sub_bounds (CheckedInterval.add_bounds (CheckedInterval.add_bounds (hβ i)
    (CheckedInterval.mul_bounds (hβ j) (hG.pBound hU))) (CheckedInterval.mul_bounds (hβ k) (hG.pBound hV)))
    (hG.qBound (CheckedInterval.absolute_bounds hX))

def evaluate (i : Fin 3) (b : FaceBox) : C :=
  margin criticalGrids i (CheckedInterval.input (b 0)) (CheckedInterval.input (b 1))
    (CheckedInterval.input (b 2))

def Positive (i : Fin 3) (b : FaceBox) : Prop :=
  (evaluate i b).ok=true ∧ 0<(evaluate i b).range.lo

instance (i : Fin 3) (b : FaceBox) : Decidable (Positive i b) := by unfold Positive; infer_instance

theorem positive_sound {i : Fin 3} {b : FaceBox} (hb : Positive i b) {v : Fin 3 → ℝ} (hv : b.Contains v) :
    0<faceChartMargin criticalQ (seamFaceBeta (v 0) (v 1)) i (seamFaceRatios (v 0) (v 1)) (v 2) := by
  have h := margin_bounds criticalGrids_sound i (CheckedInterval.input_bounds (hv 0))
    (CheckedInterval.input_bounds (hv 1)) (CheckedInterval.input_bounds (hv 2))
  exact (show (0:ℝ)<(evaluate i b).range.lo by exact_mod_cast hb.2).trans_le (h hb.1).1

inductive Tree where
  | direct
  | split (i : Fin 3) (left right : Tree)

def Tree.Valid (i : Fin 3) (b : FaceBox) : Tree → Prop
  | .direct => Positive i b
  | .split axis left right => Valid i (b.split axis false) left ∧ Valid i (b.split axis true) right

instance Tree.validDecidable (i : Fin 3) (b : FaceBox) (tree : Tree) : Decidable (tree.Valid i b) :=
  match tree with
  | .direct => inferInstanceAs (Decidable (Positive i b))
  | .split axis left right =>
    @instDecidableAnd _ _ (Tree.validDecidable i (b.split axis false) left) (Tree.validDecidable i (b.split axis true) right)

theorem Tree.sound {i : Fin 3} {b : FaceBox} {tree : Tree} (h : tree.Valid i b)
    {v : Fin 3 → ℝ} (hv : b.Contains v) :
    0<faceChartMargin criticalQ (seamFaceBeta (v 0) (v 1)) i (seamFaceRatios (v 0) (v 1)) (v 2) := by
  induction tree generalizing b with
  | direct => exact positive_sound h hv
  | split axis left right hl hr =>
      obtain ⟨side,hs⟩ := FaceBox.split_covers hv axis
      cases side
      · exact hl h.1 hs
      · exact hr h.2 hs


end SeamFaceIntervals

end HlawkaSchatten.Threshold
end

section
open Set
namespace HlawkaSchatten.Threshold
open SeamFaceIntervals
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 15000000

private def seamChartRoot : FaceBox := ![⟨(0:ℚ),(3/50:ℚ)⟩, ⟨(27/200:ℚ),(1/2:ℚ)⟩, ⟨(0:ℚ),(1:ℚ)⟩]
private def seamChart2__0_box : FaceBox := seamChartRoot.split 1 false
private def seamChart2_0_0_box : FaceBox := seamChart2__0_box.split 1 false
private def seamChart2_00_0_box : FaceBox := seamChart2_0_0_box.split 2 false
private def seamChart2_000_0_box : FaceBox := seamChart2_00_0_box.split 1 false
private def seamChart2_0000_0_box : FaceBox := seamChart2_000_0_box.split 2 false
private def seamChart2_00000 : Tree := .split 1 (.direct) (.direct)
private theorem seamChart2_00000_valid : seamChart2_00000.Valid 2 seamChart2_0000_0_box := by decide +kernel
private def seamChart2_0000_1_box : FaceBox := seamChart2_000_0_box.split 2 true
private def seamChart2_00001_0_box : FaceBox := seamChart2_0000_1_box.split 1 false
private def seamChart2_000010_0_box : FaceBox := seamChart2_00001_0_box.split 0 false
private def seamChart2_0000100 : Tree := .direct
private theorem seamChart2_0000100_valid : seamChart2_0000100.Valid 2 seamChart2_000010_0_box := by decide +kernel
private def seamChart2_000010_1_box : FaceBox := seamChart2_00001_0_box.split 0 true
private def seamChart2_0000101_0_box : FaceBox := seamChart2_000010_1_box.split 2 false
private def seamChart2_00001010 : Tree := .split 0 (.direct) (.split 1 (.split 2 (.direct) (.direct)) (.direct))
private theorem seamChart2_00001010_valid : seamChart2_00001010.Valid 2 seamChart2_0000101_0_box := by decide +kernel
private def seamChart2_0000101_1_box : FaceBox := seamChart2_000010_1_box.split 2 true
private def seamChart2_00001011_0_box : FaceBox := seamChart2_0000101_1_box.split 0 false
private def seamChart2_000010110 : Tree := .direct
private theorem seamChart2_000010110_valid : seamChart2_000010110.Valid 2 seamChart2_00001011_0_box := by decide +kernel
private def seamChart2_00001011_1_box : FaceBox := seamChart2_0000101_1_box.split 0 true
private def seamChart2_000010111_0_box : FaceBox := seamChart2_00001011_1_box.split 1 false
private def seamChart2_0000101110 : Tree := .split 0 (.split 2 (.direct) (.direct)) (.split 2 (.split 1 (.direct) (.direct)) (.split 1 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.direct)))
private theorem seamChart2_0000101110_valid : seamChart2_0000101110.Valid 2 seamChart2_000010111_0_box := by decide +kernel
private def seamChart2_000010111_1_box : FaceBox := seamChart2_00001011_1_box.split 1 true
private def seamChart2_0000101111 : Tree := .split 0 (.direct) (.split 2 (.direct) (.split 1 (.direct) (.direct)))
private theorem seamChart2_0000101111_valid : seamChart2_0000101111.Valid 2 seamChart2_000010111_1_box := by decide +kernel
private def seamChart2_000010111 : Tree := .split 1 seamChart2_0000101110 seamChart2_0000101111
private theorem seamChart2_000010111_valid : seamChart2_000010111.Valid 2 seamChart2_00001011_1_box := ⟨seamChart2_0000101110_valid,seamChart2_0000101111_valid⟩
private def seamChart2_00001011 : Tree := .split 0 seamChart2_000010110 seamChart2_000010111
private theorem seamChart2_00001011_valid : seamChart2_00001011.Valid 2 seamChart2_0000101_1_box := ⟨seamChart2_000010110_valid,seamChart2_000010111_valid⟩
private def seamChart2_0000101 : Tree := .split 2 seamChart2_00001010 seamChart2_00001011
private theorem seamChart2_0000101_valid : seamChart2_0000101.Valid 2 seamChart2_000010_1_box := ⟨seamChart2_00001010_valid,seamChart2_00001011_valid⟩
private def seamChart2_000010 : Tree := .split 0 seamChart2_0000100 seamChart2_0000101
private theorem seamChart2_000010_valid : seamChart2_000010.Valid 2 seamChart2_00001_0_box := ⟨seamChart2_0000100_valid,seamChart2_0000101_valid⟩
private def seamChart2_00001_1_box : FaceBox := seamChart2_0000_1_box.split 1 true
private def seamChart2_000011 : Tree := .split 0 (.direct) (.split 2 (.direct) (.split 0 (.direct) (.split 1 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.direct))))
private theorem seamChart2_000011_valid : seamChart2_000011.Valid 2 seamChart2_00001_1_box := by decide +kernel
private def seamChart2_00001 : Tree := .split 1 seamChart2_000010 seamChart2_000011
private theorem seamChart2_00001_valid : seamChart2_00001.Valid 2 seamChart2_0000_1_box := ⟨seamChart2_000010_valid,seamChart2_000011_valid⟩
private def seamChart2_0000 : Tree := .split 2 seamChart2_00000 seamChart2_00001
private theorem seamChart2_0000_valid : seamChart2_0000.Valid 2 seamChart2_000_0_box := ⟨seamChart2_00000_valid,seamChart2_00001_valid⟩
private def seamChart2_000_1_box : FaceBox := seamChart2_00_0_box.split 1 true
private def seamChart2_0001 : Tree := .split 2 (.direct) (.split 1 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.split 2 (.direct) (.direct)))
private theorem seamChart2_0001_valid : seamChart2_0001.Valid 2 seamChart2_000_1_box := by decide +kernel
private def seamChart2_000 : Tree := .split 1 seamChart2_0000 seamChart2_0001
private theorem seamChart2_000_valid : seamChart2_000.Valid 2 seamChart2_00_0_box := ⟨seamChart2_0000_valid,seamChart2_0001_valid⟩
private def seamChart2_00_1_box : FaceBox := seamChart2_0_0_box.split 2 true
private def seamChart2_001_0_box : FaceBox := seamChart2_00_1_box.split 1 false
private def seamChart2_0010_0_box : FaceBox := seamChart2_001_0_box.split 2 false
private def seamChart2_00100_0_box : FaceBox := seamChart2_0010_0_box.split 0 false
private def seamChart2_001000 : Tree := .split 1 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.direct)
private theorem seamChart2_001000_valid : seamChart2_001000.Valid 2 seamChart2_00100_0_box := by decide +kernel
private def seamChart2_00100_1_box : FaceBox := seamChart2_0010_0_box.split 0 true
private def seamChart2_001001_0_box : FaceBox := seamChart2_00100_1_box.split 1 false
private def seamChart2_0010010_0_box : FaceBox := seamChart2_001001_0_box.split 0 false
private def seamChart2_00100100 : Tree := .split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))
private theorem seamChart2_00100100_valid : seamChart2_00100100.Valid 2 seamChart2_0010010_0_box := by decide +kernel
private def seamChart2_0010010_1_box : FaceBox := seamChart2_001001_0_box.split 0 true
private def seamChart2_00100101_0_box : FaceBox := seamChart2_0010010_1_box.split 1 false
private def seamChart2_001001010_0_box : FaceBox := seamChart2_00100101_0_box.split 2 false
private def seamChart2_0010010100_0_box : FaceBox := seamChart2_001001010_0_box.split 0 false
private def seamChart2_00100101000 : Tree := .split 1 (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 0 (.direct) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101000_valid : seamChart2_00100101000.Valid 2 seamChart2_0010010100_0_box := by decide +kernel
private def seamChart2_0010010100_1_box : FaceBox := seamChart2_001001010_0_box.split 0 true
private def seamChart2_00100101001_0_box : FaceBox := seamChart2_0010010100_1_box.split 1 false
private def seamChart2_001001010010_0_box : FaceBox := seamChart2_00100101001_0_box.split 0 false
private def seamChart2_0010010100100 : Tree := .split 2 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.split 0 (.direct) (.split 1 (.direct) (.direct)))
private theorem seamChart2_0010010100100_valid : seamChart2_0010010100100.Valid 2 seamChart2_001001010010_0_box := by decide +kernel
private def seamChart2_001001010010_1_box : FaceBox := seamChart2_00100101001_0_box.split 0 true
private def seamChart2_0010010100101_0_box : FaceBox := seamChart2_001001010010_1_box.split 2 false
private def seamChart2_00100101001010 : Tree := .split 0 (.split 1 (.split 2 (.direct) (.direct)) (.direct)) (.split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101001010_valid : seamChart2_00100101001010.Valid 2 seamChart2_0010010100101_0_box := by decide +kernel
private def seamChart2_0010010100101_1_box : FaceBox := seamChart2_001001010010_1_box.split 2 true
private def seamChart2_00100101001011_0_box : FaceBox := seamChart2_0010010100101_1_box.split 0 false
private def seamChart2_001001010010110_0_box : FaceBox := seamChart2_00100101001011_0_box.split 1 false
private def seamChart2_0010010100101100_0_box : FaceBox := seamChart2_001001010010110_0_box.split 0 false
private def seamChart2_00100101001011000 : Tree := .split 1 (.direct) (.direct)
private theorem seamChart2_00100101001011000_valid : seamChart2_00100101001011000.Valid 2 seamChart2_0010010100101100_0_box := by decide +kernel
private def seamChart2_0010010100101100_1_box : FaceBox := seamChart2_001001010010110_0_box.split 0 true
private def seamChart2_00100101001011001 : Tree := .split 1 (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 0 (.direct) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101001011001_valid : seamChart2_00100101001011001.Valid 2 seamChart2_0010010100101100_1_box := by decide +kernel
private def seamChart2_0010010100101100 : Tree := .split 0 seamChart2_00100101001011000 seamChart2_00100101001011001
private theorem seamChart2_0010010100101100_valid : seamChart2_0010010100101100.Valid 2 seamChart2_001001010010110_0_box := ⟨seamChart2_00100101001011000_valid,seamChart2_00100101001011001_valid⟩
private def seamChart2_001001010010110_1_box : FaceBox := seamChart2_00100101001011_0_box.split 1 true
private def seamChart2_0010010100101101 : Tree := .split 0 (.direct) (.split 1 (.direct) (.direct))
private theorem seamChart2_0010010100101101_valid : seamChart2_0010010100101101.Valid 2 seamChart2_001001010010110_1_box := by decide +kernel
private def seamChart2_001001010010110 : Tree := .split 1 seamChart2_0010010100101100 seamChart2_0010010100101101
private theorem seamChart2_001001010010110_valid : seamChart2_001001010010110.Valid 2 seamChart2_00100101001011_0_box := ⟨seamChart2_0010010100101100_valid,seamChart2_0010010100101101_valid⟩
private def seamChart2_00100101001011_1_box : FaceBox := seamChart2_0010010100101_1_box.split 0 true
private def seamChart2_001001010010111_0_box : FaceBox := seamChart2_00100101001011_1_box.split 1 false
private def seamChart2_0010010100101110_0_box : FaceBox := seamChart2_001001010010111_0_box.split 0 false
private def seamChart2_00100101001011100 : Tree := .split 1 (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101001011100_valid : seamChart2_00100101001011100.Valid 2 seamChart2_0010010100101110_0_box := by decide +kernel
private def seamChart2_0010010100101110_1_box : FaceBox := seamChart2_001001010010111_0_box.split 0 true
private def seamChart2_00100101001011101 : Tree := .split 1 (.split 2 (.direct) (.direct)) (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101001011101_valid : seamChart2_00100101001011101.Valid 2 seamChart2_0010010100101110_1_box := by decide +kernel
private def seamChart2_0010010100101110 : Tree := .split 0 seamChart2_00100101001011100 seamChart2_00100101001011101
private theorem seamChart2_0010010100101110_valid : seamChart2_0010010100101110.Valid 2 seamChart2_001001010010111_0_box := ⟨seamChart2_00100101001011100_valid,seamChart2_00100101001011101_valid⟩
private def seamChart2_001001010010111_1_box : FaceBox := seamChart2_00100101001011_1_box.split 1 true
private def seamChart2_0010010100101111_0_box : FaceBox := seamChart2_001001010010111_1_box.split 0 false
private def seamChart2_00100101001011110 : Tree := .split 1 (.split 2 (.direct) (.direct)) (.direct)
private theorem seamChart2_00100101001011110_valid : seamChart2_00100101001011110.Valid 2 seamChart2_0010010100101111_0_box := by decide +kernel
private def seamChart2_0010010100101111_1_box : FaceBox := seamChart2_001001010010111_1_box.split 0 true
private def seamChart2_00100101001011111 : Tree := .split 1 (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 2 (.direct) (.direct))
private theorem seamChart2_00100101001011111_valid : seamChart2_00100101001011111.Valid 2 seamChart2_0010010100101111_1_box := by decide +kernel
private def seamChart2_0010010100101111 : Tree := .split 0 seamChart2_00100101001011110 seamChart2_00100101001011111
private theorem seamChart2_0010010100101111_valid : seamChart2_0010010100101111.Valid 2 seamChart2_001001010010111_1_box := ⟨seamChart2_00100101001011110_valid,seamChart2_00100101001011111_valid⟩
private def seamChart2_001001010010111 : Tree := .split 1 seamChart2_0010010100101110 seamChart2_0010010100101111
private theorem seamChart2_001001010010111_valid : seamChart2_001001010010111.Valid 2 seamChart2_00100101001011_1_box := ⟨seamChart2_0010010100101110_valid,seamChart2_0010010100101111_valid⟩
private def seamChart2_00100101001011 : Tree := .split 0 seamChart2_001001010010110 seamChart2_001001010010111
private theorem seamChart2_00100101001011_valid : seamChart2_00100101001011.Valid 2 seamChart2_0010010100101_1_box := ⟨seamChart2_001001010010110_valid,seamChart2_001001010010111_valid⟩
private def seamChart2_0010010100101 : Tree := .split 2 seamChart2_00100101001010 seamChart2_00100101001011
private theorem seamChart2_0010010100101_valid : seamChart2_0010010100101.Valid 2 seamChart2_001001010010_1_box := ⟨seamChart2_00100101001010_valid,seamChart2_00100101001011_valid⟩
private def seamChart2_001001010010 : Tree := .split 0 seamChart2_0010010100100 seamChart2_0010010100101
private theorem seamChart2_001001010010_valid : seamChart2_001001010010.Valid 2 seamChart2_00100101001_0_box := ⟨seamChart2_0010010100100_valid,seamChart2_0010010100101_valid⟩
private def seamChart2_00100101001_1_box : FaceBox := seamChart2_0010010100_1_box.split 1 true
private def seamChart2_001001010011_0_box : FaceBox := seamChart2_00100101001_1_box.split 0 false
private def seamChart2_0010010100110 : Tree := .split 2 (.direct) (.direct)
private theorem seamChart2_0010010100110_valid : seamChart2_0010010100110.Valid 2 seamChart2_001001010011_0_box := by decide +kernel
private def seamChart2_001001010011_1_box : FaceBox := seamChart2_00100101001_1_box.split 0 true
private def seamChart2_0010010100111_0_box : FaceBox := seamChart2_001001010011_1_box.split 2 false
private def seamChart2_00100101001110 : Tree := .split 0 (.direct) (.split 1 (.split 2 (.direct) (.direct)) (.direct))
private theorem seamChart2_00100101001110_valid : seamChart2_00100101001110.Valid 2 seamChart2_0010010100111_0_box := by decide +kernel
private def seamChart2_0010010100111_1_box : FaceBox := seamChart2_001001010011_1_box.split 2 true
private def seamChart2_00100101001111_0_box : FaceBox := seamChart2_0010010100111_1_box.split 0 false
private def seamChart2_001001010011110 : Tree := .split 1 (.direct) (.direct)
private theorem seamChart2_001001010011110_valid : seamChart2_001001010011110.Valid 2 seamChart2_00100101001111_0_box := by decide +kernel
private def seamChart2_00100101001111_1_box : FaceBox := seamChart2_0010010100111_1_box.split 0 true
private def seamChart2_001001010011111 : Tree := .split 1 (.split 0 (.split 1 (.direct) (.direct)) (.split 1 (.split 2 (.direct) (.direct)) (.direct))) (.split 0 (.direct) (.split 1 (.direct) (.direct)))
private theorem seamChart2_001001010011111_valid : seamChart2_001001010011111.Valid 2 seamChart2_00100101001111_1_box := by decide +kernel
private def seamChart2_00100101001111 : Tree := .split 0 seamChart2_001001010011110 seamChart2_001001010011111
private theorem seamChart2_00100101001111_valid : seamChart2_00100101001111.Valid 2 seamChart2_0010010100111_1_box := ⟨seamChart2_001001010011110_valid,seamChart2_001001010011111_valid⟩
private def seamChart2_0010010100111 : Tree := .split 2 seamChart2_00100101001110 seamChart2_00100101001111
private theorem seamChart2_0010010100111_valid : seamChart2_0010010100111.Valid 2 seamChart2_001001010011_1_box := ⟨seamChart2_00100101001110_valid,seamChart2_00100101001111_valid⟩
private def seamChart2_001001010011 : Tree := .split 0 seamChart2_0010010100110 seamChart2_0010010100111
private theorem seamChart2_001001010011_valid : seamChart2_001001010011.Valid 2 seamChart2_00100101001_1_box := ⟨seamChart2_0010010100110_valid,seamChart2_0010010100111_valid⟩
private def seamChart2_00100101001 : Tree := .split 1 seamChart2_001001010010 seamChart2_001001010011
private theorem seamChart2_00100101001_valid : seamChart2_00100101001.Valid 2 seamChart2_0010010100_1_box := ⟨seamChart2_001001010010_valid,seamChart2_001001010011_valid⟩
private def seamChart2_0010010100 : Tree := .split 0 seamChart2_00100101000 seamChart2_00100101001
private theorem seamChart2_0010010100_valid : seamChart2_0010010100.Valid 2 seamChart2_001001010_0_box := ⟨seamChart2_00100101000_valid,seamChart2_00100101001_valid⟩
private def seamChart2_001001010_1_box : FaceBox := seamChart2_00100101_0_box.split 2 true
private def seamChart2_0010010101_0_box : FaceBox := seamChart2_001001010_1_box.split 0 false
private def seamChart2_00100101010 : Tree := .split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))
private theorem seamChart2_00100101010_valid : seamChart2_00100101010.Valid 2 seamChart2_0010010101_0_box := by decide +kernel
private def seamChart2_0010010101_1_box : FaceBox := seamChart2_001001010_1_box.split 0 true
private def seamChart2_00100101011_0_box : FaceBox := seamChart2_0010010101_1_box.split 2 false
private def seamChart2_001001010110_0_box : FaceBox := seamChart2_00100101011_0_box.split 0 false
private def seamChart2_0010010101100 : Tree := .split 1 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.direct)
private theorem seamChart2_0010010101100_valid : seamChart2_0010010101100.Valid 2 seamChart2_001001010110_0_box := by decide +kernel
private def seamChart2_001001010110_1_box : FaceBox := seamChart2_00100101011_0_box.split 0 true
private def seamChart2_0010010101101_0_box : FaceBox := seamChart2_001001010110_1_box.split 1 false
private def seamChart2_00100101011010 : Tree := .split 0 (.split 1 (.split 2 (.direct) (.direct)) (.direct)) (.split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00100101011010_valid : seamChart2_00100101011010.Valid 2 seamChart2_0010010101101_0_box := by decide +kernel
private def seamChart2_0010010101101_1_box : FaceBox := seamChart2_001001010110_1_box.split 1 true
private def seamChart2_00100101011011 : Tree := .split 0 (.direct) (.split 1 (.split 2 (.direct) (.direct)) (.direct))
private theorem seamChart2_00100101011011_valid : seamChart2_00100101011011.Valid 2 seamChart2_0010010101101_1_box := by decide +kernel
private def seamChart2_0010010101101 : Tree := .split 1 seamChart2_00100101011010 seamChart2_00100101011011
private theorem seamChart2_0010010101101_valid : seamChart2_0010010101101.Valid 2 seamChart2_001001010110_1_box := ⟨seamChart2_00100101011010_valid,seamChart2_00100101011011_valid⟩
private def seamChart2_001001010110 : Tree := .split 0 seamChart2_0010010101100 seamChart2_0010010101101
private theorem seamChart2_001001010110_valid : seamChart2_001001010110.Valid 2 seamChart2_00100101011_0_box := ⟨seamChart2_0010010101100_valid,seamChart2_0010010101101_valid⟩
private def seamChart2_00100101011_1_box : FaceBox := seamChart2_0010010101_1_box.split 2 true
private def seamChart2_001001010111 : Tree := .split 0 (.split 1 (.direct) (.direct)) (.split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_001001010111_valid : seamChart2_001001010111.Valid 2 seamChart2_00100101011_1_box := by decide +kernel
private def seamChart2_00100101011 : Tree := .split 2 seamChart2_001001010110 seamChart2_001001010111
private theorem seamChart2_00100101011_valid : seamChart2_00100101011.Valid 2 seamChart2_0010010101_1_box := ⟨seamChart2_001001010110_valid,seamChart2_001001010111_valid⟩
private def seamChart2_0010010101 : Tree := .split 0 seamChart2_00100101010 seamChart2_00100101011
private theorem seamChart2_0010010101_valid : seamChart2_0010010101.Valid 2 seamChart2_001001010_1_box := ⟨seamChart2_00100101010_valid,seamChart2_00100101011_valid⟩
private def seamChart2_001001010 : Tree := .split 2 seamChart2_0010010100 seamChart2_0010010101
private theorem seamChart2_001001010_valid : seamChart2_001001010.Valid 2 seamChart2_00100101_0_box := ⟨seamChart2_0010010100_valid,seamChart2_0010010101_valid⟩
private def seamChart2_00100101_1_box : FaceBox := seamChart2_0010010_1_box.split 1 true
private def seamChart2_001001011_0_box : FaceBox := seamChart2_00100101_1_box.split 2 false
private def seamChart2_0010010110_0_box : FaceBox := seamChart2_001001011_0_box.split 0 false
private def seamChart2_00100101100 : Tree := .split 1 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.direct)
private theorem seamChart2_00100101100_valid : seamChart2_00100101100.Valid 2 seamChart2_0010010110_0_box := by decide +kernel
private def seamChart2_0010010110_1_box : FaceBox := seamChart2_001001011_0_box.split 0 true
private def seamChart2_00100101101_0_box : FaceBox := seamChart2_0010010110_1_box.split 1 false
private def seamChart2_001001011010 : Tree := .split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.split 0 (.direct) (.split 1 (.direct) (.direct))))
private theorem seamChart2_001001011010_valid : seamChart2_001001011010.Valid 2 seamChart2_00100101101_0_box := by decide +kernel
private def seamChart2_00100101101_1_box : FaceBox := seamChart2_0010010110_1_box.split 1 true
private def seamChart2_001001011011 : Tree := .split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))
private theorem seamChart2_001001011011_valid : seamChart2_001001011011.Valid 2 seamChart2_00100101101_1_box := by decide +kernel
private def seamChart2_00100101101 : Tree := .split 1 seamChart2_001001011010 seamChart2_001001011011
private theorem seamChart2_00100101101_valid : seamChart2_00100101101.Valid 2 seamChart2_0010010110_1_box := ⟨seamChart2_001001011010_valid,seamChart2_001001011011_valid⟩
private def seamChart2_0010010110 : Tree := .split 0 seamChart2_00100101100 seamChart2_00100101101
private theorem seamChart2_0010010110_valid : seamChart2_0010010110.Valid 2 seamChart2_001001011_0_box := ⟨seamChart2_00100101100_valid,seamChart2_00100101101_valid⟩
private def seamChart2_001001011_1_box : FaceBox := seamChart2_00100101_1_box.split 2 true
private def seamChart2_0010010111_0_box : FaceBox := seamChart2_001001011_1_box.split 0 false
private def seamChart2_00100101110 : Tree := .split 1 (.direct) (.direct)
private theorem seamChart2_00100101110_valid : seamChart2_00100101110.Valid 2 seamChart2_0010010111_0_box := by decide +kernel
private def seamChart2_0010010111_1_box : FaceBox := seamChart2_001001011_1_box.split 0 true
private def seamChart2_00100101111 : Tree := .split 2 (.split 0 (.direct) (.split 1 (.split 0 (.direct) (.direct)) (.direct))) (.split 0 (.direct) (.split 1 (.direct) (.direct)))
private theorem seamChart2_00100101111_valid : seamChart2_00100101111.Valid 2 seamChart2_0010010111_1_box := by decide +kernel
private def seamChart2_0010010111 : Tree := .split 0 seamChart2_00100101110 seamChart2_00100101111
private theorem seamChart2_0010010111_valid : seamChart2_0010010111.Valid 2 seamChart2_001001011_1_box := ⟨seamChart2_00100101110_valid,seamChart2_00100101111_valid⟩
private def seamChart2_001001011 : Tree := .split 2 seamChart2_0010010110 seamChart2_0010010111
private theorem seamChart2_001001011_valid : seamChart2_001001011.Valid 2 seamChart2_00100101_1_box := ⟨seamChart2_0010010110_valid,seamChart2_0010010111_valid⟩
private def seamChart2_00100101 : Tree := .split 1 seamChart2_001001010 seamChart2_001001011
private theorem seamChart2_00100101_valid : seamChart2_00100101.Valid 2 seamChart2_0010010_1_box := ⟨seamChart2_001001010_valid,seamChart2_001001011_valid⟩
private def seamChart2_0010010 : Tree := .split 0 seamChart2_00100100 seamChart2_00100101
private theorem seamChart2_0010010_valid : seamChart2_0010010.Valid 2 seamChart2_001001_0_box := ⟨seamChart2_00100100_valid,seamChart2_00100101_valid⟩
private def seamChart2_001001_1_box : FaceBox := seamChart2_00100_1_box.split 1 true
private def seamChart2_0010011_0_box : FaceBox := seamChart2_001001_1_box.split 0 false
private def seamChart2_00100110 : Tree := .split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))
private theorem seamChart2_00100110_valid : seamChart2_00100110.Valid 2 seamChart2_0010011_0_box := by decide +kernel
private def seamChart2_0010011_1_box : FaceBox := seamChart2_001001_1_box.split 0 true
private def seamChart2_00100111_0_box : FaceBox := seamChart2_0010011_1_box.split 1 false
private def seamChart2_001001110_0_box : FaceBox := seamChart2_00100111_0_box.split 2 false
private def seamChart2_0010011100 : Tree := .split 0 (.direct) (.split 1 (.split 0 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 2 (.direct) (.direct)))
private theorem seamChart2_0010011100_valid : seamChart2_0010011100.Valid 2 seamChart2_001001110_0_box := by decide +kernel
private def seamChart2_001001110_1_box : FaceBox := seamChart2_00100111_0_box.split 2 true
private def seamChart2_0010011101 : Tree := .split 0 (.direct) (.split 2 (.direct) (.direct))
private theorem seamChart2_0010011101_valid : seamChart2_0010011101.Valid 2 seamChart2_001001110_1_box := by decide +kernel
private def seamChart2_001001110 : Tree := .split 2 seamChart2_0010011100 seamChart2_0010011101
private theorem seamChart2_001001110_valid : seamChart2_001001110.Valid 2 seamChart2_00100111_0_box := ⟨seamChart2_0010011100_valid,seamChart2_0010011101_valid⟩
private def seamChart2_00100111_1_box : FaceBox := seamChart2_0010011_1_box.split 1 true
private def seamChart2_001001111 : Tree := .split 2 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.split 0 (.direct) (.split 2 (.direct) (.direct)))
private theorem seamChart2_001001111_valid : seamChart2_001001111.Valid 2 seamChart2_00100111_1_box := by decide +kernel
private def seamChart2_00100111 : Tree := .split 1 seamChart2_001001110 seamChart2_001001111
private theorem seamChart2_00100111_valid : seamChart2_00100111.Valid 2 seamChart2_0010011_1_box := ⟨seamChart2_001001110_valid,seamChart2_001001111_valid⟩
private def seamChart2_0010011 : Tree := .split 0 seamChart2_00100110 seamChart2_00100111
private theorem seamChart2_0010011_valid : seamChart2_0010011.Valid 2 seamChart2_001001_1_box := ⟨seamChart2_00100110_valid,seamChart2_00100111_valid⟩
private def seamChart2_001001 : Tree := .split 1 seamChart2_0010010 seamChart2_0010011
private theorem seamChart2_001001_valid : seamChart2_001001.Valid 2 seamChart2_00100_1_box := ⟨seamChart2_0010010_valid,seamChart2_0010011_valid⟩
private def seamChart2_00100 : Tree := .split 0 seamChart2_001000 seamChart2_001001
private theorem seamChart2_00100_valid : seamChart2_00100.Valid 2 seamChart2_0010_0_box := ⟨seamChart2_001000_valid,seamChart2_001001_valid⟩
private def seamChart2_0010_1_box : FaceBox := seamChart2_001_0_box.split 2 true
private def seamChart2_00101_0_box : FaceBox := seamChart2_0010_1_box.split 1 false
private def seamChart2_001010_0_box : FaceBox := seamChart2_00101_0_box.split 0 false
private def seamChart2_0010100 : Tree := .direct
private theorem seamChart2_0010100_valid : seamChart2_0010100.Valid 2 seamChart2_001010_0_box := by decide +kernel
private def seamChart2_001010_1_box : FaceBox := seamChart2_00101_0_box.split 0 true
private def seamChart2_0010101_0_box : FaceBox := seamChart2_001010_1_box.split 2 false
private def seamChart2_00101010 : Tree := .split 0 (.direct) (.split 1 (.split 2 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.direct)) (.split 2 (.direct) (.direct)))
private theorem seamChart2_00101010_valid : seamChart2_00101010.Valid 2 seamChart2_0010101_0_box := by decide +kernel
private def seamChart2_0010101_1_box : FaceBox := seamChart2_001010_1_box.split 2 true
private def seamChart2_00101011 : Tree := .split 0 (.direct) (.split 2 (.split 1 (.direct) (.direct)) (.direct))
private theorem seamChart2_00101011_valid : seamChart2_00101011.Valid 2 seamChart2_0010101_1_box := by decide +kernel
private def seamChart2_0010101 : Tree := .split 2 seamChart2_00101010 seamChart2_00101011
private theorem seamChart2_0010101_valid : seamChart2_0010101.Valid 2 seamChart2_001010_1_box := ⟨seamChart2_00101010_valid,seamChart2_00101011_valid⟩
private def seamChart2_001010 : Tree := .split 0 seamChart2_0010100 seamChart2_0010101
private theorem seamChart2_001010_valid : seamChart2_001010.Valid 2 seamChart2_00101_0_box := ⟨seamChart2_0010100_valid,seamChart2_0010101_valid⟩
private def seamChart2_00101_1_box : FaceBox := seamChart2_0010_1_box.split 1 true
private def seamChart2_001011 : Tree := .split 0 (.direct) (.split 2 (.split 0 (.direct) (.split 1 (.split 2 (.direct) (.direct)) (.direct))) (.direct))
private theorem seamChart2_001011_valid : seamChart2_001011.Valid 2 seamChart2_00101_1_box := by decide +kernel
private def seamChart2_00101 : Tree := .split 1 seamChart2_001010 seamChart2_001011
private theorem seamChart2_00101_valid : seamChart2_00101.Valid 2 seamChart2_0010_1_box := ⟨seamChart2_001010_valid,seamChart2_001011_valid⟩
private def seamChart2_0010 : Tree := .split 2 seamChart2_00100 seamChart2_00101
private theorem seamChart2_0010_valid : seamChart2_0010.Valid 2 seamChart2_001_0_box := ⟨seamChart2_00100_valid,seamChart2_00101_valid⟩
private def seamChart2_001_1_box : FaceBox := seamChart2_00_1_box.split 1 true
private def seamChart2_0011_0_box : FaceBox := seamChart2_001_1_box.split 2 false
private def seamChart2_00110_0_box : FaceBox := seamChart2_0011_0_box.split 1 false
private def seamChart2_001100_0_box : FaceBox := seamChart2_00110_0_box.split 0 false
private def seamChart2_0011000 : Tree := .direct
private theorem seamChart2_0011000_valid : seamChart2_0011000.Valid 2 seamChart2_001100_0_box := by decide +kernel
private def seamChart2_001100_1_box : FaceBox := seamChart2_00110_0_box.split 0 true
private def seamChart2_0011001_0_box : FaceBox := seamChart2_001100_1_box.split 2 false
private def seamChart2_00110010 : Tree := .split 0 (.direct) (.split 1 (.split 0 (.direct) (.direct)) (.direct))
private theorem seamChart2_00110010_valid : seamChart2_00110010.Valid 2 seamChart2_0011001_0_box := by decide +kernel
private def seamChart2_0011001_1_box : FaceBox := seamChart2_001100_1_box.split 2 true
private def seamChart2_00110011 : Tree := .split 0 (.direct) (.split 1 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.direct))
private theorem seamChart2_00110011_valid : seamChart2_00110011.Valid 2 seamChart2_0011001_1_box := by decide +kernel
private def seamChart2_0011001 : Tree := .split 2 seamChart2_00110010 seamChart2_00110011
private theorem seamChart2_0011001_valid : seamChart2_0011001.Valid 2 seamChart2_001100_1_box := ⟨seamChart2_00110010_valid,seamChart2_00110011_valid⟩
private def seamChart2_001100 : Tree := .split 0 seamChart2_0011000 seamChart2_0011001
private theorem seamChart2_001100_valid : seamChart2_001100.Valid 2 seamChart2_00110_0_box := ⟨seamChart2_0011000_valid,seamChart2_0011001_valid⟩
private def seamChart2_00110_1_box : FaceBox := seamChart2_0011_0_box.split 1 true
private def seamChart2_001101 : Tree := .split 0 (.direct) (.split 2 (.direct) (.split 0 (.direct) (.direct)))
private theorem seamChart2_001101_valid : seamChart2_001101.Valid 2 seamChart2_00110_1_box := by decide +kernel
private def seamChart2_00110 : Tree := .split 1 seamChart2_001100 seamChart2_001101
private theorem seamChart2_00110_valid : seamChart2_00110.Valid 2 seamChart2_0011_0_box := ⟨seamChart2_001100_valid,seamChart2_001101_valid⟩
private def seamChart2_0011_1_box : FaceBox := seamChart2_001_1_box.split 2 true
private def seamChart2_00111 : Tree := .split 0 (.direct) (.split 2 (.split 1 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.direct)) (.split 1 (.direct) (.direct)))
private theorem seamChart2_00111_valid : seamChart2_00111.Valid 2 seamChart2_0011_1_box := by decide +kernel
private def seamChart2_0011 : Tree := .split 2 seamChart2_00110 seamChart2_00111
private theorem seamChart2_0011_valid : seamChart2_0011.Valid 2 seamChart2_001_1_box := ⟨seamChart2_00110_valid,seamChart2_00111_valid⟩
private def seamChart2_001 : Tree := .split 1 seamChart2_0010 seamChart2_0011
private theorem seamChart2_001_valid : seamChart2_001.Valid 2 seamChart2_00_1_box := ⟨seamChart2_0010_valid,seamChart2_0011_valid⟩
private def seamChart2_00 : Tree := .split 2 seamChart2_000 seamChart2_001
private theorem seamChart2_00_valid : seamChart2_00.Valid 2 seamChart2_0_0_box := ⟨seamChart2_000_valid,seamChart2_001_valid⟩
private def seamChart2_0_1_box : FaceBox := seamChart2__0_box.split 1 true
private def seamChart2_01_0_box : FaceBox := seamChart2_0_1_box.split 2 false
private def seamChart2_010 : Tree := .split 2 (.direct) (.split 1 (.direct) (.direct))
private theorem seamChart2_010_valid : seamChart2_010.Valid 2 seamChart2_01_0_box := by decide +kernel
private def seamChart2_01_1_box : FaceBox := seamChart2_0_1_box.split 2 true
private def seamChart2_011_0_box : FaceBox := seamChart2_01_1_box.split 2 false
private def seamChart2_0110 : Tree := .split 1 (.split 1 (.split 0 (.direct) (.split 2 (.direct) (.direct))) (.split 0 (.direct) (.split 2 (.direct) (.direct)))) (.split 2 (.direct) (.direct))
private theorem seamChart2_0110_valid : seamChart2_0110.Valid 2 seamChart2_011_0_box := by decide +kernel
private def seamChart2_011_1_box : FaceBox := seamChart2_01_1_box.split 2 true
private def seamChart2_0111 : Tree := .split 1 (.split 2 (.split 0 (.direct) (.split 1 (.direct) (.direct))) (.split 0 (.direct) (.direct))) (.split 2 (.split 0 (.direct) (.direct)) (.direct))
private theorem seamChart2_0111_valid : seamChart2_0111.Valid 2 seamChart2_011_1_box := by decide +kernel
private def seamChart2_011 : Tree := .split 2 seamChart2_0110 seamChart2_0111
private theorem seamChart2_011_valid : seamChart2_011.Valid 2 seamChart2_01_1_box := ⟨seamChart2_0110_valid,seamChart2_0111_valid⟩
private def seamChart2_01 : Tree := .split 2 seamChart2_010 seamChart2_011
private theorem seamChart2_01_valid : seamChart2_01.Valid 2 seamChart2_0_1_box := ⟨seamChart2_010_valid,seamChart2_011_valid⟩
private def seamChart2_0 : Tree := .split 1 seamChart2_00 seamChart2_01
private theorem seamChart2_0_valid : seamChart2_0.Valid 2 seamChart2__0_box := ⟨seamChart2_00_valid,seamChart2_01_valid⟩
private def seamChart2__1_box : FaceBox := seamChartRoot.split 1 true
private def seamChart2_1_0_box : FaceBox := seamChart2__1_box.split 2 false
private def seamChart2_10 : Tree := .split 1 (.direct) (.direct)
private theorem seamChart2_10_valid : seamChart2_10.Valid 2 seamChart2_1_0_box := by decide +kernel
private def seamChart2_1_1_box : FaceBox := seamChart2__1_box.split 2 true
private def seamChart2_11_0_box : FaceBox := seamChart2_1_1_box.split 2 false
private def seamChart2_110 : Tree := .split 1 (.split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 2 (.direct) (.direct))
private theorem seamChart2_110_valid : seamChart2_110.Valid 2 seamChart2_11_0_box := by decide +kernel
private def seamChart2_11_1_box : FaceBox := seamChart2_1_1_box.split 2 true
private def seamChart2_111 : Tree := .split 1 (.split 1 (.split 2 (.direct) (.direct)) (.split 2 (.direct) (.direct))) (.split 2 (.split 1 (.direct) (.direct)) (.split 1 (.direct) (.direct)))
private theorem seamChart2_111_valid : seamChart2_111.Valid 2 seamChart2_11_1_box := by decide +kernel
private def seamChart2_11 : Tree := .split 2 seamChart2_110 seamChart2_111
private theorem seamChart2_11_valid : seamChart2_11.Valid 2 seamChart2_1_1_box := ⟨seamChart2_110_valid,seamChart2_111_valid⟩
private def seamChart2_1 : Tree := .split 2 seamChart2_10 seamChart2_11
private theorem seamChart2_1_valid : seamChart2_1.Valid 2 seamChart2__1_box := ⟨seamChart2_10_valid,seamChart2_11_valid⟩
private def seamChart2_ : Tree := .split 1 seamChart2_0 seamChart2_1
private theorem seamChart2__valid : seamChart2_.Valid 2 seamChartRoot := ⟨seamChart2_0_valid,seamChart2_1_valid⟩
theorem seam_near_half_chart_2 {h τ t : ℝ} (hh : h∈Icc (0:ℝ) (3/50))
    (hτ : τ∈Icc (27/200:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) 1) :
    0<faceChartMargin criticalQ (seamFaceBeta h τ) 2 (seamFaceRatios h τ) t := by
  have hh' : seamChartRoot.Contains ![h,τ,t] := by
    intro j
    fin_cases j <;> norm_num [seamChartRoot,RatInterval.Contains,Matrix.cons_val_two]
    · exact hh
    · exact hτ
    · exact ht
  exact Tree.sound (i:=2) (b:=seamChartRoot) (tree:=seamChart2_) seamChart2__valid hh'


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5500000

def seamFaceRegion (lo hi : ℝ) : Set (Fin 3 → ℝ) :=
  {u | (∑ i,u i)=1 ∧ u 2≤u 1 ∧ u 1≤u 0 ∧ (87/1250:ℝ)≤u 2 ∧ lo≤u 0 ∧ u 0≤hi}

theorem seamFaceRegion_positive {lo hi : ℝ} {u : Fin 3 → ℝ} (hu : u∈seamFaceRegion lo hi) :
    ∀ i,0<u i := by
  obtain ⟨_,h2,h1,hmin,_,_⟩ := hu
  intro i
  fin_cases i
  · change 0<u 0
    linarith only [h2,h1,hmin]
  · change 0<u 1
    linarith only [h2,hmin]
  · change 0<u 2
    linarith only [hmin]

theorem seamFaceRegion_compact (lo hi : ℝ) : IsCompact (seamFaceRegion lo hi) := by
  have hc : IsClosed (seamFaceRegion lo hi) := by
    unfold seamFaceRegion
    apply (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
    exact (isClosed_le (continuous_apply 2) (continuous_apply 1)).inter
      ((isClosed_le (continuous_apply 1) (continuous_apply 0)).inter
        ((isClosed_le continuous_const (continuous_apply 2)).inter
          ((isClosed_le continuous_const (continuous_apply 0)).inter (isClosed_le (continuous_apply 0) continuous_const))))
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a:=fun _ : Fin 3 => (0:ℝ)) (b:=fun _ => 1)) hc ?_
  intro u hu
  have hp := seamFaceRegion_positive hu
  have hs := hu.1
  rw [Fin.sum_univ_three] at hs
  refine ⟨fun i => (hp i).le,fun i => ?_⟩
  fin_cases i
  · change u 0≤1
    linarith only [hs,hp 1,hp 2]
  · change u 1≤1
    linarith only [hs,hp 0,hp 2]
  · change u 2≤1
    linarith only [hs,hp 0,hp 1]

theorem seam_face_shell_of_charts {q : ℝ} (hq : 1<q)
    {U : Set (Fin 3 → ℝ)} (hU : IsCompact U) (hu : ∀ u∈U, (∑ i,u i)=1 ∧ ∀ i,0<u i)
    {β : (Fin 3 → ℝ) → Fin 3 → ℝ} (hβ : Continuous β) (hSum : ∀ u∈U,∑ i,β u i≤1)
    (hChart : ∀ u∈U, ∀ i t, t∈Icc (0:ℝ) 1 → 0<faceChartMargin q (β u) i u t) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ,
      0≤w 3 → w 3≤δ → (fun i : Fin 3 => w i.castSucc/(1-w 3))∈U → ScalarBudget q w 1 := by
  have hFirst (u : Fin 3 → ℝ) (huU : u∈U) (x : Fin 3 → ℝ) (hx : x∈halfNormalized)
      (he : (∑ i,u i*signedMoment q (x i))=0) :
      moment q (∑ i,x i)<∑ i,β u i*moment q (x i) := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx.2
    have hx0 : x≠0 := by
      intro hzero
      change x i=1 at hi
      rw [hzero] at hi
      norm_num at hi
    exact first_variation_of_charts hq (hu u huU).2 hx0 he (hChart u huU)
  obtain ⟨δ,hδ,hδ₁,H⟩ := zero_scalar_shell hq hU hu β hβ hSum hFirst
  refine ⟨δ,hδ,hδ₁,?_⟩
  intro w hr hrd hu'
  let r := w 3
  let u : Fin 3 → ℝ := fun i => w i.castSucc/(1-r)
  have hd : 0<1-r := by dsimp [r]; linarith only [hrd,hδ₁]
  have hW : halfRayWeights r u=![w 3,w 0,w 1,w 2] := by
    have h (i : Fin 3) : (1-r)*u i=w i.castSucc := mul_div_cancel₀ _ hd.ne'
    funext i
    fin_cases i
    · rfl
    · exact h 0
    · exact h 1
    · exact h 2
  apply zero_budget_rotate w
  rw [←hW]
  exact H r u hr hrd hu'

noncomputable def seamFaceDepth (u : Fin 3 → ℝ) : ℝ := 1-u 0/max (1/4) (1-u 0)
noncomputable def seamFaceSkew (u : Fin 3 → ℝ) : ℝ := u 2/max (1/4) (1-u 0)

private noncomputable def nearHalfGlobalBeta (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let h := seamFaceDepth u
  let τ := seamFaceSkew u
  let K := 16*h/max 1 (4-2*h)
  ![K-1,1-K*(1-τ),1-K*τ]

private theorem nearHalfGlobalBeta_continuous : Continuous nearHalfGlobalBeta := by
  have hden : Continuous (fun u : Fin 3 → ℝ => max (1/4) (1-u 0)) := by fun_prop
  have hden₀ (u : Fin 3 → ℝ) : max (1/4) (1-u 0)≠0 :=
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left _ _)).ne'
  have h0 : Continuous seamFaceDepth := continuous_const.sub ((continuous_apply 0).div hden hden₀)
  have hτ : Continuous seamFaceSkew := (continuous_apply 2).div hden hden₀
  have hD : Continuous (fun u : Fin 3 → ℝ => max 1 (4-2*seamFaceDepth u)) := by fun_prop
  have hD₀ (u : Fin 3 → ℝ) : max 1 (4-2*seamFaceDepth u)≠0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have hK : Continuous (fun u : Fin 3 → ℝ => 16*seamFaceDepth u/max 1 (4-2*seamFaceDepth u)) :=
    (h0.const_mul 16).div hD hD₀
  apply continuous_pi
  intro i
  fin_cases i <;> simp only [nearHalfGlobalBeta,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two] <;> fun_prop

private theorem nearHalfGlobalBeta_sum (u : Fin 3 → ℝ) : ∑ i,nearHalfGlobalBeta u i=1 := by
  rw [Fin.sum_univ_three]
  let K := 16*seamFaceDepth u/max 1 (4-2*seamFaceDepth u)
  let τ := seamFaceSkew u
  change K-1+(1-K*(1-τ))+(1-K*τ)=1
  ring

theorem near_half_face_shell {d : ℝ} (hd : 0<d)
    (lastChart : ∀ {h τ t : ℝ}, h∈Icc (0:ℝ) (3/50) → τ∈Icc (27/200:ℝ) (1/2) →
      t∈Icc (0:ℝ) 1 → 0<faceChartMargin criticalQ (seamFaceBeta h τ) 2 (seamFaceRatios h τ) t) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ, 0≤w 3 → w 3≤δ →
      (fun i : Fin 3 => w i.castSucc/(1-w 3))∈seamFaceRegion (47/97) (1/2-d) →
      ScalarBudget criticalQ w 1 := by
  have hq : 1<criticalQ := (by norm_num : (1:ℝ)<((780239/492276:ℚ):ℝ)).trans_le criticalQ_tight_rational_bounds.1
  apply seam_face_shell_of_charts hq (seamFaceRegion_compact (47/97) (1/2-d))
    (fun u hu => ⟨hu.1,seamFaceRegion_positive hu⟩) nearHalfGlobalBeta_continuous
    (fun u _ => (nearHalfGlobalBeta_sum u).le)
  intro u hu i t ht
  obtain ⟨hs,h21,h10,hmin,hlo,hhi⟩ := hu
  rw [Fin.sum_univ_three] at hs
  let m := 1-u 0
  let h := seamFaceDepth u
  let τ := seamFaceSkew u
  have hm : 0<m := by dsimp [m]; linarith only [hhi,hd]
  have hm₁ : m≤50/97 := by dsimp [m]; linarith only [hlo]
  have hM : max (1/4) (1-u 0)=m := max_eq_right (by linarith only [hhi,hd])
  have hhEq : h=1-u 0/m := by unfold h seamFaceDepth; rw [hM]
  have htEq : τ=u 2/m := by unfold τ seamFaceSkew; rw [hM]
  have hh : h∈Ioc (0:ℝ) (3/50) := by
    rw [hhEq]
    constructor
    · exact sub_pos.mpr ((div_lt_one hm).mpr (by dsimp [m]; linarith only [hhi,hd]))
    · have hd' : 47/50≤u 0/m := (le_div_iff₀ hm).mpr (by dsimp [m]; linarith only [hlo])
      linarith only [hd']
  have hτ : τ∈Icc (27/200:ℝ) (1/2) := by
    rw [htEq]
    refine ⟨(le_div_iff₀ hm).mpr (by linarith only [hmin,hm₁]),(div_le_iff₀ hm).mpr ?_⟩
    dsimp [m]
    linarith only [h21,hs]
  have hB : nearHalfGlobalBeta u=seamFaceBeta h τ := by
    have hMax : max 1 (4-2*h)=4-2*h := max_eq_right (by linarith only [hh.2])
    simpa only [nearHalfGlobalBeta,seamFaceBeta,seamFaceTransfer,h,τ,hMax]
  have hU : seamFaceRatios h τ=(fun j => u j/m) := by
    funext j
    fin_cases j
    · change 1-h=u 0/m
      rw [hhEq]
      ring
    · change 1-τ=u 1/m
      rw [htEq]
      apply (eq_div_iff hm.ne').mpr
      field_simp [hm.ne']
      dsimp [m]
      linarith only [hs]
    · exact htEq
  have hUR : ∀ t, faceChartMargin criticalQ (seamFaceBeta h τ) i (seamFaceRatios h τ) t=
      faceChartMargin criticalQ (seamFaceBeta h τ) i u t := by
    intro t
    have hup := seamFaceRegion_positive (show u∈seamFaceRegion (47/97) (1/2-d) from
      ⟨by rw [Fin.sum_univ_three]; exact hs,h21,h10,hmin,hlo,hhi⟩)
    unfold faceChartMargin firstVariationU firstVariationV
    simp only [hU]
    have H (a b : Fin 3) (s : ℝ) : s*(u a/m)/(u b/m)=s*u a/u b := by
      field_simp [hm.ne',(hup b).ne']
    simp only [H]
  rw [hB,←hUR]
  fin_cases i
  · exact seam_near_half_chart_zero hh hτ ht
  · exact seam_near_half_chart_one hh hτ ht
  · exact lastChart ⟨hh.1.le,hh.2⟩ hτ ht

theorem critical_near_half_zero_shell
    (lastChart : ∀ {h τ t : ℝ}, h∈Icc (0:ℝ) (3/50) → τ∈Icc (27/200:ℝ) (1/2) →
      t∈Icc (0:ℝ) 1 → 0<faceChartMargin criticalQ (seamFaceBeta h τ) 2 (seamFaceRatios h τ) t) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤δ →
      w 2≤w 1 → w 1≤w 0 → w 0≤1/2 →
      47/97≤w 0/(1-w 3) → 87/1250≤w 2/(1-w 3) →
      ScalarBudget criticalQ w 1 := by
  have hqB := criticalQ_tight_rational_bounds
  have hq : 1<criticalQ := (by norm_num : (1:ℝ)<((780239/492276:ℚ):ℝ)).trans_le hqB.1
  have hq₂ : criticalQ≤2 := hqB.2.trans (by norm_num)
  obtain ⟨a,ha,ha₁,HA⟩ := seam_weight_shell hq hq₂ (by norm_num : (0:ℝ)<1/10)
  obtain ⟨b,hb,hb₁,HB⟩ := near_half_face_shell (by positivity : 0<a/2) lastChart
  let δ : ℝ := min b (a/2)
  have hbδ : δ≤b := min_le_left _ _
  have haδ : δ≤a/2 := min_le_right _ _
  refine ⟨δ,lt_min hb (by positivity),hbδ.trans hb₁,?_⟩
  intro w hsum hr hrδ h21 h10 hhalf hlo hmin
  let u (i : Fin 3) := w i.castSucc/(1-w 3)
  have hm : 0<1-w 3 := by linarith only [hrδ,hbδ,hb₁]
  by_cases hCap : u 0≤1/2-a/2
  · have hsumU : ∑ i,u i=1 := by
      rw [Fin.sum_univ_three]
      change w 0/(1-w 3)+w 1/(1-w 3)+w 2/(1-w 3)=1
      rw [←add_div,←add_div]
      apply (div_eq_iff hm.ne').mpr
      rw [Fin.sum_univ_four] at hsum
      linarith only [hsum]
    exact HB w hr (hrδ.trans hbδ)
      ⟨hsumU,div_le_div_of_nonneg_right h21 hm.le,div_le_div_of_nonneg_right h10 hm.le,hmin,hlo,hCap⟩
  · have haNear : 1/2-a≤w 0 := by
      have hL := (lt_div_iff₀ hm).mp (show 1/2-a/2<w 0/(1-w 3) from lt_of_not_ge hCap)
      have hR := mul_nonneg hr ha.le
      nlinarith only [hL,hrδ,haδ,hR,ha]
    have h2 : (1/10)*(w 1+w 2)≤w 2 := by
      have H := (le_div_iff₀ hm).mp hlo
      have W := (le_div_iff₀ hm).mp hmin
      have M := mul_nonneg hm.le (by norm_num : (0:ℝ)≤87/1250-(1/10)*(50/97))
      rw [Fin.sum_univ_four] at hsum
      linarith only [H,W,M,hsum]
    exact HA w hsum hr (by linarith only [hrδ,haδ,ha]) haNear hhalf (h2.trans h21) h2


end HlawkaSchatten.Threshold
end

open HlawkaSchatten.Threshold

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∃ δ : ℝ, 0<δ ∧ δ≤1/4 ∧ ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0≤w 3 → w 3≤δ →
      w 2≤w 1 → w 1≤w 0 → w 0≤1/2 →
      47/97≤w 0/(1-w 3) → 87/1250≤w 2/(1-w 3) → B w := by
  simpa only [ScalarBudget, signCenters, moment, criticalQ] using
    critical_near_half_zero_shell seam_near_half_chart_2

#print axioms solution
