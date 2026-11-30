-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.scalar_budget_zero_weight_two_bound
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:24:50.181854+00:00
-- url     : https://prove2.me/submissions/8f6258e0-bc39-4674-a935-57277c77c64f

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators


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


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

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

private theorem vec3_two {A : Type*} (a b c : A) : (![a,b,c] : Fin 3 → A) 2=c := rfl
private theorem vec4_two {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 2=c := rfl
private theorem vec4_three {A : Type*} (a b c d : A) : (![a,b,c,d] : Fin 4 → A) 3=d := rfl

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
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem moment_pair_between {q lo hi m : ℝ} (hq : 1≤q) (hlo : lo≤m) (hhi : m≤hi) :
    moment q m+moment q (lo+hi-m)≤moment q lo+moment q hi := by
  rcases eq_or_lt_of_le (hlo.trans hhi) with he|he
  · subst hi
    rw [le_antisymm hhi hlo,show lo+lo-lo=lo by ring]
  let t := (m-lo)/(hi-lo)
  have hd : 0<hi-lo := sub_pos.mpr he
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hlo) hd.le
  have h1 : 0≤1-t := sub_nonneg.mpr ((div_le_iff₀ hd).mpr (by linarith only [hhi]))
  have htl : t*(hi-lo)=m-lo := by dsimp [t]; field_simp
  have hL : (1-t)*lo+t*hi=m := by linarith only [htl]
  have hR : t*lo+(1-t)*hi=lo+hi-m := by linarith only [htl]
  have A := (moment_convex hq).2 (mem_univ lo) (mem_univ hi)
    h1 ht (show 1-t+t=1 by ring)
  have B := (moment_convex hq).2 (mem_univ lo) (mem_univ hi)
    ht h1 (show t+(1-t)=1 by ring)
  simp only [smul_eq_mul,hL] at A
  simp only [smul_eq_mul,hR] at B
  linarith only [A,B]

private def ZeroSwapRay (q δ u v w a b c : ℝ) : Prop :=
  ∃ z : ℝ,
    δ*moment q (a+b+c-z)+u*moment q (a-z)+v*moment q (b-z)+w*moment q (c-z) ≤
      u*moment q a+v*moment q b+w*moment q c+δ*(moment q a+moment q b+moment q c)

private theorem zeroSwap_ab {q δ u v w a b c : ℝ}
    (H : ZeroSwapRay q δ v u w b a c) : ZeroSwapRay q δ u v w a b c := by
  obtain ⟨z,hz⟩ := H
  refine ⟨z,?_⟩
  rw [show b+a+c-z=a+b+c-z by ring] at hz
  linarith only [hz]

private theorem zeroSwap_bc {q δ u v w a b c : ℝ}
    (H : ZeroSwapRay q δ u w v a c b) : ZeroSwapRay q δ u v w a b c := by
  obtain ⟨z,hz⟩ := H
  refine ⟨z,?_⟩
  rw [show a+c+b-z=a+b+c-z by ring] at hz
  linarith only [hz]

private theorem zeroSwap_neg {q δ u v w a b c : ℝ}
    (H : ZeroSwapRay q δ u v w (-a) (-b) (-c)) : ZeroSwapRay q δ u v w a b c := by
  obtain ⟨z,hz⟩ := H
  refine ⟨-z,?_⟩
  rw [show -a + -b + -c - z= -(a+b+c - -z) by ring,
    show -a-z= -(a - -z) by ring,show -b-z= -(b - -z) by ring,
    show -c-z= -(c - -z) by ring] at hz
  simpa only [moment_even] using hz

private theorem zeroSwap_ordered {q δ u v w a b c : ℝ} (hq : 1≤q)
    (hδ : 0≤δ) (hu : 0≤u) (hw : w≤1/2) (hmass : δ+u+v+w=1)
    (hb : 0≤b) (hba : b≤a) (hcb : c≤b) : ZeroSwapRay q δ u v w a b c := by
  have ha : 0≤a := hb.trans hba
  have hq0 : 0≤q := zero_le_one.trans hq
  have NN (x : ℝ) : 0≤moment q x := Real.rpow_nonneg (abs_nonneg x) _
  have mono {x y : ℝ} (h : |x|≤|y|) : moment q x≤moment q y :=
    Real.rpow_le_rpow (abs_nonneg _) h hq0
  by_cases hc : -b≤c
  · let z := b+c
    have hmc : moment q c≤moment q b := mono (by rw [abs_of_nonneg hb]; exact abs_le.mpr ⟨hc,hcb⟩)
    have H := moment_pair_between hq (show -c≤b by linarith only [hc]) hba
    rw [show -c+a-b=a-z by dsimp [z]; ring,moment_even] at H
    have HA := mul_le_mul_of_nonneg_left H hu
    have Hm : w-u-v≤δ := by linarith only [hmass,hw]
    have HD := mul_le_mul_of_nonneg_right Hm (sub_nonneg.mpr hmc)
    have Hc := mul_nonneg hδ (NN c)
    refine ⟨z,?_⟩
    rw [show a+b+c-z=a by dsimp [z]; ring,show b-z= -c by dsimp [z]; ring,
      show c-z= -b by dsimp [z]; ring,moment_even,moment_even]
    linarith only [HA,HD,Hc]
  · refine ⟨0,?_⟩
    simp only [sub_zero]
    have hs : moment q (a+b+c)≤moment q a+moment q b+moment q c := by
      have hc' : c≤0 := by linarith only [not_le.mp hc,hb]
      rcases le_total 0 (a+b+c) with H|H
      · have HA : moment q (a+b+c)≤moment q a := mono (by
          rw [abs_of_nonneg H,abs_of_nonneg ha]; linarith only [not_le.mp hc])
        linarith only [HA,NN b,NN c]
      · have HC : moment q (a+b+c)≤moment q c := mono (by
          rw [abs_of_nonpos H,abs_of_nonpos hc']; linarith only [ha,hb])
        linarith only [HC,NN a,NN b]
    linarith only [mul_le_mul_of_nonneg_left hs hδ]

private theorem zeroSwap_positive_pair {q δ u v w a b c : ℝ} (hq : 1≤q)
    (hδ : 0≤δ) (hu : u∈Icc (0:ℝ) (1/2)) (hv : v∈Icc (0:ℝ) (1/2))
    (hw : w∈Icc (0:ℝ) (1/2)) (hmass : δ+u+v+w=1)
    (ha : 0≤a) (hb : 0≤b) : ZeroSwapRay q δ u v w a b c := by
  have ordered {s t l x y z : ℝ} (hs : s∈Icc (0:ℝ) (1/2)) (ht : t∈Icc (0:ℝ) (1/2))
      (hl : l∈Icc (0:ℝ) (1/2)) (hM : δ+s+t+l=1) (hy : 0≤y) (hyx : y≤x) :
      ZeroSwapRay q δ s t l x y z := by
    rcases le_total z y with hzy|hyz
    · exact zeroSwap_ordered hq hδ hs.1 hl.2 hM hy hyx hzy
    rcases le_total z x with hzx|hxz
    · apply zeroSwap_bc
      exact zeroSwap_ordered hq hδ hs.1 ht.2 (by linarith only [hM]) (hy.trans hyz) hzx hyz
    · apply zeroSwap_bc
      apply zeroSwap_ab
      exact zeroSwap_ordered hq hδ hl.1 ht.2 (by linarith only [hM]) (hy.trans hyx) hxz hyx
  rcases le_total b a with hba|hab
  · exact ordered hu hv hw hmass hb hba
  · apply zeroSwap_ab
    exact ordered hv hu hw (by linarith only [hmass]) ha hab

private theorem zeroSwap_ray {q δ u v w : ℝ} (hq : 1≤q)
    (hδ : 0≤δ) (hu : u∈Icc (0:ℝ) (1/2)) (hv : v∈Icc (0:ℝ) (1/2))
    (hw : w∈Icc (0:ℝ) (1/2)) (hmass : δ+u+v+w=1) (a b c : ℝ) :
    ZeroSwapRay q δ u v w a b c := by
  have pairAB {x y z : ℝ} (hx : 0≤x) (hy : 0≤y) : ZeroSwapRay q δ u v w x y z :=
    zeroSwap_positive_pair hq hδ hu hv hw hmass hx hy
  have pairAC {x y z : ℝ} (hx : 0≤x) (hz : 0≤z) : ZeroSwapRay q δ u v w x y z :=
    zeroSwap_bc (zeroSwap_positive_pair hq hδ hu hw hv (by linarith only [hmass]) hx hz)
  have pairBC {x y z : ℝ} (hy : 0≤y) (hz : 0≤z) : ZeroSwapRay q δ u v w x y z :=
    zeroSwap_ab (zeroSwap_bc (zeroSwap_positive_pair hq hδ hv hw hu (by linarith only [hmass]) hy hz))
  rcases le_total 0 a with ha|ha <;> rcases le_total 0 b with hb|hb <;>
    rcases le_total 0 c with hc|hc
  all_goals first | exact pairAB ha hb | exact pairAC ha hc | exact pairBC hb hc |
    exact zeroSwap_neg (pairAB (neg_nonneg.mpr ha) (neg_nonneg.mpr hb)) |
    exact zeroSwap_neg (pairAC (neg_nonneg.mpr ha) (neg_nonneg.mpr hc)) |
    exact zeroSwap_neg (pairBC (neg_nonneg.mpr hb) (neg_nonneg.mpr hc))

private theorem zero_swap_shell_first {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hh : ∀ i,w i≤1/2) (hW : ∑ i,w i=1) :
    ScalarBudget q w (1+2*w 0) := by
  let α : Fin 3 → ℝ := fun j => w j.succ+w 0
  rw [Fin.sum_univ_four] at hW
  refine ⟨α,fun j => add_nonneg (hw _) (hw 0),?_,?_⟩
  · rw [Fin.sum_univ_three]
    change (w 1+w 0)+(w 2+w 0)+(w 3+w 0)≤1+2*w 0
    linarith only [hW]
  · intro x
    let s := x 0+x 1+x 2
    obtain ⟨z,hz⟩ := zeroSwap_ray hq (hw 0) ⟨hw 1,hh 1⟩ ⟨hw 2,hh 2⟩ ⟨hw 3,hh 3⟩ hW
      (x 0) (x 1) (x 2)
    refine ⟨2*z-s,?_⟩
    have e₀ : (signCenters (x 0) (x 1) (x 2) 0-(2*z-s))/2=s-z := by
      change ((x 0+x 1+x 2)-(2*z-s))/2=_; dsimp [s]; ring
    have e₁ : (signCenters (x 0) (x 1) (x 2) 1-(2*z-s))/2=x 0-z := by
      change ((x 0-x 1-x 2)-(2*z-s))/2=_; dsimp [s]; ring
    have e₂ : (signCenters (x 0) (x 1) (x 2) 2-(2*z-s))/2=x 1-z := by
      change ((-x 0+x 1-x 2)-(2*z-s))/2=_; dsimp [s]; ring
    have e₃ : (signCenters (x 0) (x 1) (x 2) 3-(2*z-s))/2=x 2-z := by
      change ((-x 0-x 1+x 2)-(2*z-s))/2=_; dsimp [s]; ring
    rw [Fin.sum_univ_four,e₀,e₁,e₂,e₃,Fin.sum_univ_three]
    change w 0*moment q (x 0+x 1+x 2-z)+w 1*moment q (x 0-z)+w 2*moment q (x 1-z)+
      w 3*moment q (x 2-z) ≤ (w 1+w 0)*moment q (x 0)+(w 2+w 0)*moment q (x 1)+
      (w 3+w 0)*moment q (x 2)
    linarith only [hz]

theorem zero_swap_shell_budget {q : ℝ} (hq : 1≤q) {w : Fin 4 → ℝ}
    (hw : ∀ i,0≤w i) (hh : ∀ i,w i≤1/2) (hW : ∑ i,w i=1) (i : Fin 4) :
    ScalarBudget q w (1+2*w i) := by
  apply scalarBudget_walsh i
  have hv : ∀ j,0≤(w ∘ walshEquiv i) j := fun j => hw _
  have hh' : ∀ j,(w ∘ walshEquiv i) j≤1/2 := fun j => hh _
  have hvSum : ∑ j,(w ∘ walshEquiv i) j=1 := ((walshEquiv i).sum_comp w).trans hW
  simpa only [Function.comp_apply,walsh_equiv_zero] using zero_swap_shell_first hq hv hh' hvSum


end HlawkaSchatten.Threshold
end

theorem solution :
    ∀ q : ℝ, 1≤q → ∀ w : Fin 4 → ℝ,
      (∀ i,0≤w i) → (∀ i,w i≤1/2) → (∑ i,w i)=1 →
      ∀ i : Fin 4, ∃ α : Fin 3 → ℝ, (∀ j,0≤α j) ∧ (∑ j,α j)≤1+2*w i ∧
        ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
          (∑ j,w j*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] j-h)/2|^q) ≤
            ∑ j,α j*|x j|^q := by
  intro q hq w hw hh hW i
  exact HlawkaSchatten.Threshold.zero_swap_shell_budget hq hw hh hW i

#print axioms solution
