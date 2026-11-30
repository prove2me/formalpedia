-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.sharp_scalar_budget_unequal_weights
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T07:24:45.747786+00:00
-- url     : https://prove2.me/submissions/ba195c4b-6c1b-4d2e-a1ee-cfa60381d078
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d5.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_sharp_scalar_budget_interior_light_weights
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal
open HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false


section
namespace HlawkaSchatten.Threshold

open Set
set_option autoImplicit false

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

private theorem paired_mean_of_order {q a b m : ℝ} (hq : 1 ≤ q) (ham : a ≤ m) (hmb : m ≤ b) :
    moment q m + moment q (a+b-m) ≤ moment q a+moment q b := by
  by_cases he : a=b
  · subst b
    have hm : m=a := le_antisymm hmb ham
    rw [hm,show a+a-a=a by ring]
  have hab : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ham.trans hmb) he)
  let t := (m-a)/(b-a)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr ham) hab.le
  have h1 : t ≤ 1 := (div_le_iff₀ hab).mpr (by linarith only [hmb])
  have hh : t*(b-a)=m-a := by dsimp [t]; field_simp
  have ha : (1-t)*a+t*b=m := by linarith only [hh]
  have hb : t*a+(1-t)*b=a+b-m := by linarith only [hh]
  have hC := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    (sub_nonneg.mpr h1) h0 (show 1-t+t=1 by ring)
  have hD := (moment_convex hq).2 (mem_univ a) (mem_univ b)
    h0 (sub_nonneg.mpr h1) (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul, ha] at hC
  simp only [smul_eq_mul, hb] at hD
  linarith only [hC,hD]

private theorem paired_mean {q a b m : ℝ} (hq : 1 ≤ q) (hmin : min a b ≤ m) (hmax : m ≤ max a b) :
    moment q m+moment q (a+b-m) ≤ moment q a+moment q b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hmin
    rw [max_eq_right hab] at hmax
    exact paired_mean_of_order hq hmin hmax
  · rw [min_eq_right hba] at hmin
    rw [max_eq_left hba] at hmax
    have hh := paired_mean_of_order hq hmin hmax
    rw [add_comm b a,add_comm (moment q b) (moment q a)] at hh
    exact hh

theorem median_exists (a b c : ℝ) :
    ∃ m : ℝ, (min a b ≤ m ∧ m ≤ max a b) ∧
      (min a c ≤ m ∧ m ≤ max a c) ∧ (min b c ≤ m ∧ m ≤ max b c) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨b,⟨(min_le_right ..),le_max_right ..⟩,
        ⟨(min_le_left ..).trans hab,hbc.trans (le_max_right ..)⟩,
        ⟨min_le_left ..,le_max_left ..⟩⟩
    · rcases le_total a c with hac | hca
      · exact ⟨c,⟨(min_le_left ..).trans hac,hcb.trans (le_max_right ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
          ⟨(min_le_right ..).trans hca,hab.trans (le_max_left ..)⟩⟩
  · rcases le_total a c with hac | hca
    · exact ⟨a,⟨min_le_left ..,le_max_left ..⟩,⟨min_le_left ..,le_max_left ..⟩,
        ⟨(min_le_left ..).trans hba,hac.trans (le_max_right ..)⟩⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨c,⟨(min_le_right ..).trans hbc,hca.trans (le_max_left ..)⟩,
          ⟨min_le_right ..,le_max_right ..⟩,⟨min_le_right ..,le_max_right ..⟩⟩
      · exact ⟨b,⟨min_le_right ..,le_max_right ..⟩,
          ⟨(min_le_right ..).trans hcb,hba.trans (le_max_left ..)⟩,
          ⟨min_le_left ..,le_max_left ..⟩⟩

theorem half_weight_scalar_budget {q a b c w1 w2 w3 : ℝ} (hq : 1 ≤ q)
    (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w1+w2+w3=1/2) :
    ∃ h : ℝ, (1/2)*moment q ((a+b+c-h)/2) + w1*moment q ((a-b-c-h)/2)
      + w2*moment q ((-a+b-c-h)/2) + w3*moment q ((-a-b+c-h)/2) ≤
      (w2+w3)*moment q a+(w1+w3)*moment q b+(w1+w2)*moment q c := by
  obtain ⟨m,hab,hac,hbc⟩ := median_exists a b c
  refine ⟨a+b+c-2*m, ?_⟩
  rw [show (a+b+c-(a+b+c-2*m))/2=m by ring,
      show (a-b-c-(a+b+c-2*m))/2= -(b+c-m) by ring,
      show (-a+b-c-(a+b+c-2*m))/2= -(a+c-m) by ring,
      show (-a-b+c-(a+b+c-2*m))/2= -(a+b-m) by ring]
  simp only [moment_even]
  have h1 := mul_le_mul_of_nonneg_left (paired_mean hq hbc.1 hbc.2) hw1
  have h2 := mul_le_mul_of_nonneg_left (paired_mean hq hac.1 hac.2) hw2
  have h3 := mul_le_mul_of_nonneg_left (paired_mean hq hab.1 hab.2) hw3
  rw [← hsum]
  linarith only [h1,h2,h3]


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

theorem half_weight_budget {q : ℝ} (hq : 1 ≤ q) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i=1) (hhalf : w 0=1/2) :
    ScalarBudget q w 1 := by
  let α : Fin 3 → ℝ := ![w 2+w 3,w 1+w 3,w 1+w 2]
  have hs : w 1+w 2+w 3=1/2 := by
    rw [Fin.sum_univ_four,hhalf] at hsum
    linarith only [hsum]
  refine ⟨α,?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [α] <;> exact add_nonneg (hw _) (hw _)
  · rw [Fin.sum_univ_three]
    change (w 2+w 3)+(w 1+w 3)+(w 1+w 2) ≤ 1
    linarith only [hs]
  · intro x
    obtain ⟨t,ht⟩ := half_weight_scalar_budget (a := x 0) (b := x 1) (c := x 2)
      hq (hw 1) (hw 2) (hw 3) hs
    refine ⟨t,?_⟩
    simpa [signCenters,α,Fin.sum_univ_four,Fin.sum_univ_three,hhalf,
      Matrix.vecHead,Matrix.vecTail,add_assoc] using ht


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec3_two {A : Type*} (a b c : A) : (![a,b,c] : Fin 3 → A) 2=c := rfl
private theorem vec4_two {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 2=c := rfl
private theorem vec4_three {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 3=d := rfl

theorem zero_first_weight_budget {q : ℝ} {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (h0 : w 0=0) : ScalarBudget q w 1 := by
  let a : Fin 3 → ℝ := ![w 1,w 2,w 3]
  refine ⟨a,?_,?_,?_⟩
  · intro j
    fin_cases j <;> exact hw _
  · rw [Fin.sum_univ_four,h0,zero_add] at hs
    rw [Fin.sum_univ_three]
    exact hs.le
  · intro x
    refine ⟨-(x 0+x 1+x 2),?_⟩
    have h1 : ((x 0-x 1-x 2)- -(x 0+x 1+x 2))/2=x 0 := by ring
    have h2 : ((-x 0+x 1-x 2)- -(x 0+x 1+x 2))/2=x 1 := by ring
    have h3 : ((-x 0-x 1+x 2)- -(x 0+x 1+x 2))/2=x 2 := by ring
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,signCenters,a,Matrix.cons_val_zero,
      Matrix.cons_val_one,vec3_two,vec4_two,vec4_three,
      h0,zero_mul,zero_add,h1,h2,h3]
    exact le_rfl

private def walshSwap (i : Fin 4) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i

def walshEquiv (i : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun := walshSwap i
  invFun := walshSwap i
  left_inv j := by fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases i <;> fin_cases j <;> rfl

private def walshRay (i : Fin 4) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x,![x 0,-x 1,-x 2],![-x 0,x 1,-x 2],![-x 0,-x 1,x 2]] i

private theorem walsh_center (i j : Fin 4) (x : Fin 3 → ℝ) :
    signCenters (walshRay i x 0) (walshRay i x 1) (walshRay i x 2) j=
      signCenters (x 0) (x 1) (x 2) (walshEquiv i j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,walshEquiv,walshSwap,signCenters,Matrix.vecHead,Matrix.vecTail,
      vec3_two,vec4_two,vec4_three] <;> ring

private theorem walsh_moment (q : ℝ) (i : Fin 4) (j : Fin 3) (x : Fin 3 → ℝ) :
    moment q (walshRay i x j)=moment q (x j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshRay,Matrix.vecHead,Matrix.vecTail,moment_even,vec3_two] <;> rfl

theorem walsh_equiv_zero (i : Fin 4) : walshEquiv i 0=i := by
  fin_cases i <;> rfl

theorem scalarBudget_walsh {q k : ℝ} {w : Fin 4 → ℝ} (i : Fin 4)
    (h : ScalarBudget q (w ∘ walshEquiv i) k) : ScalarBudget q w k := by
  obtain ⟨a,ha,hcap,h⟩ := h
  refine ⟨a,ha,hcap,?_⟩
  intro x
  obtain ⟨t,ht⟩ := h (walshRay i x)
  refine ⟨t,?_⟩
  simp only [Function.comp_apply,walsh_center,walsh_moment] at ht
  have hsum := (walshEquiv i).sum_comp fun j =>
    w j*moment q ((signCenters (x 0) (x 1) (x 2) j-t)/2)
  rwa [hsum] at ht


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem light_half_shell_budget {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (hhalf : w 0≤1/2) :
    ScalarBudget q w (2*(1-w 0)) := by
  let s := 1-w 0
  let c := 2*s
  let v : Fin 4 → ℝ := Fin.cons (1/2) (fun i : Fin 3 => w i.succ/c)
  have hs : 0<s := by dsimp [s]; linarith only [hhalf]
  have hc : 0<c := mul_pos (by norm_num) hs
  have hv (i : Fin 4) : 0≤v i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0:ℝ)≤1/2
      norm_num
    · exact div_nonneg (hw j.succ) hc.le
  have hRest : (∑ i : Fin 3,w i.succ)=s := by
    rw [Fin.sum_univ_succ] at hW
    dsimp [s]
    linarith only [hW]
  have hvSum : ∑ i,v i=1 := by
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ,←Finset.sum_div,hRest]
    have h : s/c=1/2 := by
      apply (div_eq_iff hc.ne').mpr
      dsimp [c]
      ring
    rw [h]
    norm_num
  obtain ⟨a,ha,hacap,hRay⟩ := half_weight_budget hq hv hvSum (show v 0=1/2 from rfl)
  refine ⟨fun j => c*a j,fun j => mul_nonneg hc.le (ha j),?_,?_⟩
  · rw [←Finset.mul_sum]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hacap hc.le
  · intro x
    obtain ⟨h,H⟩ := hRay x
    refine ⟨h,?_⟩
    let F := fun i => moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)
    have w_le (i : Fin 4) : w i≤c*v i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · change w 0≤c*(1/2)
        dsimp [c,s]
        linarith only [hhalf]
      · change w j.succ≤c*(w j.succ/c)
        rw [mul_comm c,div_mul_cancel₀ _ hc.ne']
    calc
      (∑ i,w i*F i) ≤ ∑ i,(c*v i)*F i := by
        exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (w_le i)
          (Real.rpow_nonneg (abs_nonneg _) _))
      _ = c*(∑ i,v i*F i) := by simp only [Finset.mul_sum,mul_assoc]
      _ ≤ c*(∑ j,a j*moment q (x j)) := mul_le_mul_of_nonneg_left H hc.le
      _ = _ := by simp only [Finset.mul_sum,mul_assoc]

private theorem moment_three_sum {q : ℝ} (hq : 1≤q) (x : Fin 3 → ℝ) :
    moment q (x 0+x 1+x 2)≤(3:ℝ)^(q-1)*(∑ j,moment q (x j)) := by
  have he : (1:ℝ)≤q := hq
  have abs_sum : |x 0+x 1+x 2|≤∑ j,|x j| := by
    simpa only [Fin.sum_univ_three] using Finset.abs_sum_le_sum_abs x Finset.univ
  have H := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s:=Finset.univ) (f:=fun j : Fin 3 => |x j|) hq (fun i _ => abs_nonneg _)
  have G := Real.rpow_le_rpow (abs_nonneg _) abs_sum (zero_le_one.trans he)
  exact G.trans (by simpa only [moment,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using H)

private theorem light_zero_shell_first {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) :
    ScalarBudget q w (1+((3:ℝ)^q-1)*w 0) := by
  let B := w 0*(3:ℝ)^(q-1)
  let a : Fin 3 → ℝ := fun j => w j.succ+B
  have hB : 0≤B := mul_nonneg (hw 0) (Real.rpow_nonneg (by norm_num) _)
  have Hpow : (3:ℝ)*3^(q-1)=3^q := by
    have H := Real.rpow_add_one (by norm_num : (3:ℝ)≠0) (q-1)
    rw [show q-1+1=q by ring] at H
    linarith only [H]
  have hRest : (∑ j : Fin 3,w j.succ)=1-w 0 := by
    rw [Fin.sum_univ_succ] at hW
    linarith only [hW]
  refine ⟨a,fun j => add_nonneg (hw _) hB,?_,?_⟩
  · unfold a
    rw [Finset.sum_add_distrib,hRest,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have H := congrArg (fun z : ℝ => w 0*z) Hpow
    dsimp [B]
    linarith only [H]
  · intro x
    refine ⟨-(x 0+x 1+x 2),?_⟩
    have e₀ : (signCenters (x 0) (x 1) (x 2) 0- -(x 0+x 1+x 2))/2=x 0+x 1+x 2 := by
      change ((x 0+x 1+x 2)- -(x 0+x 1+x 2))/2=_
      ring
    have e₁ : (signCenters (x 0) (x 1) (x 2) 1- -(x 0+x 1+x 2))/2=x 0 := by
      change ((x 0-x 1-x 2)- -(x 0+x 1+x 2))/2=_
      ring
    have e₂ : (signCenters (x 0) (x 1) (x 2) 2- -(x 0+x 1+x 2))/2=x 1 := by
      change ((-x 0+x 1-x 2)- -(x 0+x 1+x 2))/2=_
      ring
    have e₃ : (signCenters (x 0) (x 1) (x 2) 3- -(x 0+x 1+x 2))/2=x 2 := by
      change ((-x 0-x 1+x 2)- -(x 0+x 1+x 2))/2=_
      ring
    rw [Fin.sum_univ_four,e₀,e₁,e₂,e₃,Fin.sum_univ_three]
    have H := mul_le_mul_of_nonneg_left (moment_three_sum hq x) (hw 0)
    rw [Fin.sum_univ_three] at H
    change _≤(w 1+B)*moment q (x 0)+(w 2+B)*moment q (x 1)+(w 3+B)*moment q (x 2)
    dsimp [B]
    linarith only [H]

theorem light_zero_shell_budget {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hW : ∑ i,w i=1) (i : Fin 4) :
    ScalarBudget q w (1+((3:ℝ)^q-1)*w i) := by
  apply scalarBudget_walsh i
  have hv : ∀ j,0≤(w ∘ walshEquiv i) j := fun j => hw _
  have hvSum : (∑ j,(w ∘ walshEquiv i) j)=1 := ((walshEquiv i).sum_comp w).trans hW
  simpa only [Function.comp_apply,walsh_equiv_zero] using light_zero_shell_first hq hv hvSum


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

open HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem middle_threshold_gt_one : (1:ℝ)<Real.log 3/Real.log (3/2) := by
  have h := Real.log_pos (by norm_num : (1:ℝ)<3/2)
  apply (lt_div_iff₀ h).mpr
  simpa only [one_mul] using Real.strictMonoOn_log
    (by norm_num : (3/2:ℝ)∈Set.Ioi 0) (by norm_num : (3:ℝ)∈Set.Ioi 0)
    (by norm_num : (3/2:ℝ)<3)


end HlawkaSchatten.Threshold
end

theorem solution :
    ∀ p : ℝ, Real.log 3/Real.log (3/2)≤p → p≤4 →
      ∀ w : Fin 4 → ℝ,
        (∀ i, 0≤w i) → (∑ i,w i)=1 → w 0<1/2 →
        (∀ i, i≠0 → w i≤(2*cyclicConstant p-1)^(1-p/(p-1))*w 0) →
        ¬(w 1=w 2 ∧ w 2=w 3) →
        let q := p/(p-1)
        let K := cyclicConstant p
        ∃ α : Fin 3 → ℝ, (∀ j, 0≤α j) ∧
          (∑ j,α j)≤w 0*(1/K)^q+(1-w 0)*(2-1/K)^q ∧
          ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
            let c : Fin 4 → ℝ :=
              ![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2]
            (∑ i,w i*|(c i-h)/2|^q)≤∑ j,α j*|x j|^q := by
  intro p hp hp4 w hw hW hhalf hLight hUnequal
  dsimp only
  let q := p/(p-1)
  let K := cyclicConstant p
  let cap := w 0*(1/K)^q+(1-w 0)*(2-1/K)^q
  have hp₀ := HlawkaSchatten.Threshold.middle_threshold_gt_one.trans_le hp
  have hq : 1≤q := (le_div_iff₀ (sub_pos.mpr hp₀)).mpr (by linarith)
  have weaken {b : ℝ} (H : HlawkaSchatten.Threshold.ScalarBudget q w b) (h : b≤cap) :
      HlawkaSchatten.Threshold.ScalarBudget q w cap := by
    obtain ⟨a,ha,hs,hRay⟩ := H
    exact ⟨a,ha,hs.trans h,hRay⟩
  by_cases hNear : 2*(1-w 0)≤cap
  · have H := weaken (HlawkaSchatten.Threshold.light_half_shell_budget hq hw hW hhalf.le) hNear
    simpa only [HlawkaSchatten.Threshold.ScalarBudget,HlawkaSchatten.Threshold.signCenters,
      HlawkaSchatten.Threshold.moment] using H
  by_cases hZero : ∃ i,1+((3:ℝ)^q-1)*w i≤cap
  · obtain ⟨i,hi⟩ := hZero
    have H := weaken (HlawkaSchatten.Threshold.light_zero_shell_budget hq hw hW i) hi
    simpa only [HlawkaSchatten.Threshold.ScalarBudget,HlawkaSchatten.Threshold.signCenters,
      HlawkaSchatten.Threshold.moment] using H
  exact HlawkaSchatten.DiagonalCutoff4.sharp_scalar_budget_interior_light_weights p hp hp4 w hw hW hhalf hLight hUnequal
    (lt_of_not_ge hNear) (fun i => lt_of_not_ge (fun hi => hZero ⟨i,hi⟩))

#print axioms HlawkaSchatten.Threshold.light_half_shell_budget
#print axioms HlawkaSchatten.Threshold.light_zero_shell_budget
#print axioms solution
