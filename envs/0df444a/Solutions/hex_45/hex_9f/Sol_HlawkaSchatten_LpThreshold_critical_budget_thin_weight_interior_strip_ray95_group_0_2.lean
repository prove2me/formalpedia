-- Prove2me | solution 2 for HlawkaSchatten.LpThreshold.critical_budget_thin_weight_interior_strip_ray95_group_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:43:37.576365+00:00
-- url     : https://prove2.me/submissions/6a86d43b-4a4b-49cb-b427-6a63d4786b15

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 45000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false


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

set_option autoImplicit false
set_option maxHeartbeats 3000000

def signCenters {E : Type*} [AddCommGroup E] (a b c : E) : Fin 4 → E :=
  ![a+b+c,a-b-c,-a+b-c,-a-b+c]

def ScalarBudget (q : ℝ) (w : Fin 4 → ℝ) (k : ℝ) : Prop :=
  ∃ α : Fin 3 → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j) ≤ k ∧
    ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
      (∑ i, w i * moment q ((signCenters (x 0) (x 1) (x 2) i-h)/2)) ≤
        ∑ j, α j*moment q (x j)


noncomputable def criticalQ : ℝ := Real.log 3/Real.log 2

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
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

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

theorem PowerRowCertificate.sound {b : PowerRowCertificate} {c : ℚ} {arg : RatInterval}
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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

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

theorem scalarBudget_of_charts {q : ℝ} {w : Fin 4 → ℝ} {a : Fin 3 → ℝ} {cap : ℝ}
    (hq : 0<q) (ha : ∀ j,0≤a j) (hs : ∑ j,a j≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h, RayBudget q w a (rayPoint main x y) h) :
    ScalarBudget q w cap := by
  refine ⟨a,ha,hs,?_⟩
  intro v
  by_cases h : v=0
  · subst v
    refine ⟨0,?_⟩
    have hc : signCenters (0:ℝ) 0 0=0 := by
      funext i
      fin_cases i <;> norm_num [signCenters,Matrix.cons_val_two,Matrix.cons_val_three]
    simp [hc,moment,Real.zero_rpow hq.ne']
  obtain ⟨t,main,x,y,hx,hy,he⟩ := ray_normalize v h
  obtain ⟨u,hu⟩ := charts main x y hx hy
  exact ⟨t*u,he.symm ▸ hu.scale t⟩

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2500000

structure RayRectangle where
  horizontal : RatInterval
  vertical : RatInterval

private def RatInterval.midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
private def RatInterval.half (r : RatInterval) (right : Bool) : RatInterval :=
  if right then ⟨r.midpoint,r.hi⟩ else ⟨r.lo,r.midpoint⟩

def RayRectangle.root : RayRectangle := ⟨⟨-1,1⟩,⟨-1,1⟩⟩

def RayRectangle.half (r : RayRectangle) (vertical right : Bool) : RayRectangle :=
  if vertical then ⟨r.horizontal,r.vertical.half right⟩ else ⟨r.horizontal.half right,r.vertical⟩

private theorem RatInterval.centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-(r.midpoint:ℝ)|≤(r.radius:ℝ) := by
  obtain ⟨h0,h1⟩ := hx
  rw [abs_le, RatInterval.radius, RatInterval.midpoint]
  push_cast
  constructor <;> linarith only [h0,h1]

private theorem RatInterval.half_covers {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    ∃ right, (r.half right).Contains x := by
  obtain ⟨h0,h1⟩ := hx
  rcases le_or_gt x (r.midpoint:ℝ) with h | h
  · exact ⟨false,h0,h⟩
  · exact ⟨true,h.le,h1⟩

theorem RayRectangle.half_covers {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (axis : Bool) :
    ∃ side, (r.half axis side).horizontal.Contains x ∧ (r.half axis side).vertical.Contains y := by
  cases axis
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hx
    exact ⟨side,hs,hy⟩
  · obtain ⟨side,hs⟩ := RatInterval.half_covers hy
    exact ⟨side,hx,hs⟩

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CubePower (lo hi : ℚ) where
  base : ℚ
  cert : PowerIntervalCertificate
  valid : cert.Valid base lo hi


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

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

theorem signedMoment_sub_bound {q x y : ℝ} (hq : 1<q) (hq' : q≤2) (hxy : x≤y) :
    signedMoment q y-signedMoment q x≤2^(2-q)*(y-x)^(q-1) := by
  have hs : 0≤q-1 := sub_nonneg.mpr hq.le
  have hs' : q-1≤1 := by linarith only [hq']
  have hxyn : 0≤y-x := sub_nonneg.mpr hxy
  have hC : (1:ℝ)≤(2:ℝ)^(2-q) := Real.one_le_rpow (by norm_num) (sub_nonneg.mpr hq')
  have hconst : (y-x)^(q-1)≤(2:ℝ)^(2-q)*(y-x)^(q-1) :=
    le_mul_of_one_le_left (Real.rpow_nonneg hxyn _) hC
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,if_pos (hx.trans hxy)]
    have H := Real.rpow_add_le_add_rpow hxyn hx hs hs'
    rw [sub_add_cancel] at H
    exact (sub_le_iff_le_add.mpr (by simpa [add_comm] using H)).trans hconst
  by_cases hy : 0≤y
  · rw [if_neg hx,if_pos hy,sub_neg_eq_add]
    have huv : 0≤-x := neg_nonneg.mpr (le_of_not_ge hx)
    have hhalf : (0:ℝ)≤1/2 := by norm_num
    have hJ := (Real.concaveOn_rpow hs hs').2
      (show y∈Ici 0 from hy) (show -x∈Ici 0 from huv)
      hhalf hhalf (by norm_num : (1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at hJ
    rw [show (1/2:ℝ)*y+1/2 * -x=(y-x)/2 by ring,
      Real.div_rpow hxyn (by norm_num)] at hJ
    have H : (2:ℝ)/2^(q-1)=2^(2-q) := by
      conv_lhs => lhs; rw [← Real.rpow_one (2:ℝ)]
      rw [← Real.rpow_sub (by norm_num : (0:ℝ)<2)]
      ring
    calc
      _ ≤ 2*((y-x)^(q-1)/2^(q-1)) := by linarith only [hJ]
      _ = _ := by rw [←H]; ring
  · rw [if_neg hx,if_neg hy,sub_neg_eq_add]
    have hyn : 0≤-y := neg_nonneg.mpr (le_of_not_ge hy)
    have H := Real.rpow_add_le_add_rpow hxyn hyn hs hs'
    rw [show y-x+ -y= -x by ring] at H
    exact (by linarith only [H] : -(-y)^(q-1)+(-x)^(q-1)≤(y-x)^(q-1)).trans hconst

/-- Sharp uniform Jensen-gap bound for powers between one and two. -/
theorem moment_jensen_gap {q a b θ : ℝ} (hq : 1<q) (hq' : q≤2)
    (hθ : 0≤θ) (hθ' : θ≤1) (hab : a≤b) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)
      ≤ 4*θ*(1-θ)*moment q ((b-a)/2) := by
  let L := b-a
  let m := θ*a+(1-θ)*b
  let C := θ*(1-θ)*2^(2-q)*L^q
  let f := fun t : ℝ =>
    C*t^q-θ*moment q (m-(1-θ)*L*t)-(1-θ)*moment q (m+θ*L*t)+moment q m
  have hL : 0≤L := sub_nonneg.mpr hab
  have hW : 0≤1-θ := sub_nonneg.mpr hθ'
  have hd (t : ℝ) :
      HasDerivAt f (C*(q*t^(q-1))-θ*(1-θ)*L*q*
        (signedMoment q (m+θ*L*t)-signedMoment q (m-(1-θ)*L*t))) t := by
    have h₁ : HasDerivAt (fun s : ℝ => m-(1-θ)*L*s) (-(1-θ)*L) t := by
      have H := (((hasDerivAt_id t).const_mul ((1-θ)*L)).neg).const_add m
      simpa only [id_eq,Pi.neg_apply,mul_one,sub_eq_add_neg,neg_mul] using H
    have h₂ : HasDerivAt (fun s : ℝ => m+θ*L*s) (θ*L) t := by
      simpa only [id_eq,one_mul,mul_one,add_comm] using
        (((hasDerivAt_id t).const_mul (θ*L)).add_const m)
    have hR := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hA := ((hasDerivAt_moment hq _).comp t h₁).const_mul θ
    have hB := ((hasDerivAt_moment hq _).comp t h₂).const_mul (1-θ)
    convert ((hR.sub hA).sub hB).add_const (moment q m) using 1 <;>
      first | rfl | ring
  have hmono : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : 0≤t := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have E : (m+θ*L*t)-(m-(1-θ)*L*t)=L*t := by ring
    have horder := sub_nonneg.mp (E.symm ▸ mul_nonneg hL ht')
    have H := signedMoment_sub_bound hq hq' horder
    rw [E,Real.mul_rpow hL ht'] at H
    have hfactor : 0≤θ*(1-θ)*L*q :=
      mul_nonneg (mul_nonneg (mul_nonneg hθ hW) hL) (by linarith only [hq])
    have hPow : L*L^(q-1)=L^q := by
      by_cases hz : L=0
      · simp [hz,Real.zero_rpow (by linarith only [hq] : q≠0)]
      · rw [mul_comm,← Real.rpow_add_one hz]
        congr 1
        ring
    rw [(hd t).deriv]
    refine sub_nonneg.mpr ((mul_le_mul_of_nonneg_left H hfactor).trans_eq ?_)
    dsimp [C]
    calc
      _ = θ*(1-θ)*2^(2-q)*q*(L*L^(q-1))*t^(q-1) := by ring
      _ = _ := by rw [hPow]; ring
  have H := hmono (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  have h0 : f 0=0 := by
    simp [f,Real.zero_rpow (by linarith only [hq] : q≠0)]
    ring
  have ha : m-(1-θ)*L=a := by dsimp [m,L]; ring
  have hb : m+θ*L=b := by dsimp [m,L]; ring
  have HC : C=4*θ*(1-θ)*moment q (L/2) := by
    dsimp only [C]
    rw [moment,abs_of_nonneg (div_nonneg hL (by norm_num)),Real.div_rpow hL (by norm_num),
      Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num]
    ring
  rw [h0] at H
  simp only [f,Real.one_rpow,mul_one,ha,hb] at H
  rw [← show L=b-a from rfl,←HC]
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_sub_lower {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (hx : -B≤x) (hy : y≤B) (hxy : x≤y) :
    (q-1)*B^(q-2)*(y-x)≤signedMoment q y-signedMoment q x := by
  let C := (q-1)*B^(q-2)
  have hpositive {s t : ℝ} (hs : 0≤s) (ht : t≤B) (hst : s≤t) :
      C*(t-s)≤t^(q-1)-s^(q-1) := by
    have mono : MonotoneOn (fun z : ℝ => z^(q-1)-C*z) (Icc 0 B) := by
      have hD (z : ℝ) (hz : 0<z) :
          HasDerivAt (fun z : ℝ => z^(q-1)-C*z) ((q-1)*z^(q-2)-C) z := by
        have H := (Real.hasDerivAt_rpow_const (p:=q-1) (Or.inl hz.ne')).sub
          ((hasDerivAt_id z).const_mul C)
        convert H using 1 <;> first | rfl |
          simp [Pi.sub_apply,id_eq,show q-1-1=q-2 by ring]
      refine monotoneOn_of_deriv_nonneg (f:=fun z : ℝ => z^(q-1)-C*z)
        (convex_Icc _ _) ?_ ?_ ?_
      · exact ((Real.continuous_rpow_const (sub_nonneg.mpr hq.le)).sub
          (continuous_const.mul continuous_id)).continuousOn
      · intro z hz
        rw [interior_Icc] at hz
        exact (hD z hz.1).differentiableAt.differentiableWithinAt
      · intro z hz
        rw [interior_Icc] at hz
        rw [(hD z hz.1).deriv]
        exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hz.1 hz.2.le (sub_nonpos.mpr hq₂))
          (sub_nonneg.mpr hq.le))
    have H := mono ⟨hs,hst.trans ht⟩ ⟨hs.trans hst,ht⟩ hst
    change s^(q-1)-C*s≤t^(q-1)-C*t at H
    linarith only [H]
  unfold signedMoment
  by_cases hx₀ : 0≤x
  · rw [if_pos hx₀,if_pos (hx₀.trans hxy)]
    exact hpositive hx₀ hy hxy
  · by_cases hy₀ : 0≤y
    · rw [if_neg hx₀,if_pos hy₀,sub_neg_eq_add]
      have H := hpositive (s:=0) le_rfl hy hy₀
      have G := hpositive (s:=0) le_rfl (neg_le.mp hx) (neg_nonneg.mpr (le_of_not_ge hx₀))
      rw [Real.zero_rpow (sub_ne_zero.mpr hq.ne')] at H G
      linarith only [H,G]
    · rw [if_neg hx₀,if_neg hy₀,sub_neg_eq_add]
      have H := hpositive (neg_nonneg.mpr (le_of_not_ge hy₀)) (neg_le.mp hx) (neg_le_neg hxy)
      linarith only [H]

/-- The sum of two power moments gains the quadratic Jensen gap on a bounded interval. -/
theorem moment_jensen_gap_lower {q B a b θ : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hB : 0<B) (ha : |a|≤B) (hb : |b|≤B) (hθ : 0≤θ) (hθ₁ : θ≤1) :
    q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2≤
      θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => moment q x-C*x^2
  have hd (x : ℝ) : HasDerivAt f (q*signedMoment q x-(2*C)*x) x := by
    have H := (hasDerivAt_moment hq x).sub (((hasDerivAt_id x).pow 2).const_mul C)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Icc (-B) B)) := by
    intro x hx y hy hxy
    rw [(hd x).deriv,(hd y).deriv]
    have H := signedMoment_sub_lower hq hq₂ hB (interior_subset hx).1 (interior_subset hy).2 hxy
    have H' := mul_le_mul_of_nonneg_left H (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H']
  have HF := H.convexOn_of_deriv (convex_Icc (-B) B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 (abs_le.mp ha) (abs_le.mp hb) hθ (sub_nonneg.mpr hθ₁)
    (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change C*θ*(1-θ)*(b-a)^2≤_
  linarith only [HH,E]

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

private theorem moment_jensen_gap_upper_of_positive {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B) (ha : B≤a) (hb : B≤b)
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  let C := q*(q-1)/2*B^(q-2)
  let f := fun x : ℝ => C*x^2-moment q x
  have hd (x : ℝ) : HasDerivAt f ((2*C)*x-q*signedMoment q x) x := by
    have H := (((hasDerivAt_id x).pow 2).const_mul C).sub (hasDerivAt_moment hq x)
    convert H using 1 <;> first | rfl | simp only [id_eq] <;> ring
  have H : MonotoneOn (deriv f) (interior (Ici B)) := by
    intro x hx y hy hxy
    have h₀ : B≤x := interior_subset hx
    have h₁ : B≤y := interior_subset hy
    simp only [(hd x).deriv,(hd y).deriv,signedMoment,if_pos (hB.le.trans h₀),if_pos (hB.le.trans h₁)]
    have H := mul_le_mul_of_nonneg_left (rpow_sub_upper hq hq₂ hB h₀ hxy) (zero_lt_one.trans hq).le
    dsimp only [C]
    linarith only [H]
  have HF := H.convexOn_of_deriv (convex_Ici B)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  have HH := HF.2 ha hb hθ (sub_nonneg.mpr hθ₁) (by ring : θ+(1-θ)=1)
  simp only [smul_eq_mul,f] at HH
  have E : θ*(C*a^2)+(1-θ)*(C*b^2)-C*(θ*a+(1-θ)*b)^2=C*θ*(1-θ)*(b-a)^2 := by ring
  change _≤C*θ*(1-θ)*(b-a)^2
  linarith only [HH,E]

theorem moment_jensen_gap_upper_of_separation {q B a b θ : ℝ}
    (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B))
    (hθ : 0≤θ) (hθ₁ : θ≤1) :
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)≤
      q*(q-1)/2*B^(q-2)*θ*(1-θ)*(b-a)^2 := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · exact moment_jensen_gap_upper_of_positive hq hq₂ hB ha hb hθ hθ₁
  · have H := moment_jensen_gap_upper_of_positive hq hq₂ hB (le_neg.mp ha) (le_neg.mp hb) hθ hθ₁
    have E : θ* -a+(1-θ)* -b= -(θ*a+(1-θ)*b) := by ring
    have G : (-b - -a)^2=(b-a)^2 := by ring
    simpa only [E,G,moment,abs_neg] using H


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def MomentGapBound (q a b bound : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ * moment q a + (1 - θ) * moment q b - moment q (θ*a + (1-θ)*b) ≤ bound

theorem momentGapBound_uniform {q a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hab : a ≤ b)
    (hbound : moment q ((b-a)/2) ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap hq hq₂ hθ hθ₁ hab).trans
  exact (mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _) (by nlinarith [sq_nonneg (2*θ-1)])).trans hbound

theorem momentGapBound_separated {q B a b bound : ℝ}
    (hq : 1 < q) (hq₂ : q ≤ 2) (hB : 0 < B)
    (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hbound : q*(q-1)/8 * B^(q-2) * (b-a)^2 ≤ bound) : MomentGapBound q a b bound := by
  intro θ hθ hθ₁
  apply (moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ₁).trans
  have hK : 0 ≤ q*(q-1)/2 * B^(q-2) * (b-a)^2 := by positivity
  have hθb : θ*(1-θ) ≤ 1/4 := by nlinarith [sq_nonneg (2*θ-1)]
  calc
    _ = (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (θ*(1-θ)) := by ring
    _ ≤ (q*(q-1)/2 * B^(q-2) * (b-a)^2) * (1/4) := mul_le_mul_of_nonneg_left hθb hK
    _ = q*(q-1)/8 * B^(q-2) * (b-a)^2 := by ring
    _ ≤ bound := hbound

private theorem on_segment {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

theorem affineMomentResidual_segment {n : ℕ} {q a b x ax c error : ℝ}
    (w offset slope : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hgap : MomentGapBound q a b error) (ha : a ≤ x) (hb : x ≤ b) :
    let R := fun y => (∑ i, w i * moment q (offset i + slope i * y)) - (c + ax * moment q y)
    R x ≤ max (R a) (R b) + ax * error := by
  obtain ⟨θ,hθ,hθ₁,hx⟩ := on_segment ha hb
  have ht : 0 ≤ 1-θ := sub_nonneg.mpr hθ₁
  have hj := mul_le_mul_of_nonneg_left (hgap θ hθ hθ₁) hax
  rw [← hx] at hj
  have hsum : ∑ i, w i * moment q (offset i + slope i * x) ≤
      θ*(∑ i, w i * moment q (offset i + slope i * a)) +
      (1-θ)*(∑ i, w i * moment q (offset i + slope i * b)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have H := (moment_convex hq).2 (mem_univ (offset i + slope i*a))
      (mem_univ (offset i + slope i*b)) hθ ht (by ring : θ+(1-θ)=1)
    simp only [smul_eq_mul] at H
    have he : offset i + slope i*x = θ*(offset i+slope i*a) + (1-θ)*(offset i+slope i*b) := by
      rw [hx]
      ring
    rw [← he] at H
    simpa only [mul_add, mul_left_comm (w i)] using mul_le_mul_of_nonneg_left H (hw i)
  dsimp only
  let A := (∑ i, w i * moment q (offset i + slope i * a)) - (c + ax * moment q a)
  let B := (∑ i, w i * moment q (offset i + slope i * b)) - (c + ax * moment q b)
  have hmax := add_le_add (mul_le_mul_of_nonneg_left (le_max_left A B) hθ)
    (mul_le_mul_of_nonneg_left (le_max_right A B) ht)
  change _ ≤ max A B + _
  dsimp only [A, B] at hmax
  linarith only [hmax, hsum, hj]

theorem affineMomentResidual_rectangle {n : ℕ} {q a b c d x y k ax ay ex ey cap : ℝ}
    (w offset sx sy : Fin n → ℝ) (hq : 1 ≤ q) (hw : ∀ i, 0 ≤ w i)
    (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hgx : MomentGapBound q a b ex) (hgy : MomentGapBound q c d ey)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i * moment q (offset i + sx i*u + sy i*v)) -
      (k + ax * moment q u + ay * moment q v)
    R a c ≤ cap → R a d ≤ cap → R b c ≤ cap → R b d ≤ cap →
    R x y ≤ cap + ax * ex + ay * ey := by
  dsimp only
  intro hAC hAD hBC hBD
  have hY (u : ℝ) := affineMomentResidual_segment w (fun i => offset i + sx i*u) sy
    hq hw hay (c:=k+ax*moment q u) hgy hc hd
  have hA := (hY a).trans (add_le_add (max_le hAC hAD) (le_refl (ay*ey)))
  have hB := (hY b).trans (add_le_add (max_le hBC hBD) (le_refl (ay*ey)))
  have hX := affineMomentResidual_segment w (fun i => offset i + sy i*y) sx
    hq hw hax (c:=k+ay*moment q y) hgx ha hb
  dsimp only at hX
  have h (u : ℝ) : (∑ i, w i * moment q (offset i + sy i*y + sx i*u)) -
      (k+ay*moment q y+ax*moment q u) =
      (∑ i, w i * moment q (offset i + sx i*u + sy i*y)) -
      (k+ax*moment q u+ay*moment q y) := by simp only [add_right_comm]
  rw [h x, h a, h b] at hX
  exact hX.trans ((add_le_add (max_le hA hB) (le_refl (ax*ex))).trans_eq (by ring))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerChart where
  offsets : Fin 4 → ℚ
  horizontal : Fin 4 → ℚ
  vertical : Fin 4 → ℚ

structure CornerProfile where
  weight : Fin 4 → ℚ
  constant : ℚ
  horizontal : ℚ
  vertical : ℚ

def CornerProfile.Nonneg (p : CornerProfile) : Prop :=
  (∀ i, 0 ≤ p.weight i) ∧ 0 ≤ p.horizontal ∧ 0 ≤ p.vertical

instance (p : CornerProfile) : Decidable p.Nonneg := by
  unfold CornerProfile.Nonneg
  infer_instance

noncomputable def CornerChart.residual (form : CornerChart) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*x +
    (form.vertical i:ℝ)*y)) - ((p.constant:ℝ) + (p.horizontal:ℝ)*moment q x + (p.vertical:ℝ)*moment q y)

structure CornerPoint (lo hi : ℚ) where
  first : CubePower lo hi
  second : CubePower lo hi
  shifted : Fin 4 → CubePower lo hi

def CornerPoint.Matches {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) : Prop :=
  |a| = point.first.base ∧ |b| = point.second.base ∧
    ∀ i, |form.offsets i + form.horizontal i*a + form.vertical i*b| = (point.shifted i).base

instance {lo hi : ℚ} (point : CornerPoint lo hi) (form : CornerChart) (a b : ℚ) :
    Decidable (point.Matches form a b) := by
  unfold CornerPoint.Matches
  infer_instance

def CornerPoint.upper {lo hi : ℚ} (point : CornerPoint lo hi) (p : CornerProfile) : ℚ :=
  (∑ i, p.weight i * (point.shifted i).cert.values.hi) -
    (p.constant + p.horizontal * point.first.cert.values.lo + p.vertical * point.second.cert.values.lo)

theorem CubePower.contains_moment {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : |t|=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    p.cert.values.Contains (moment q (t:ℝ)) := by
  have h := PowerIntervalCertificate.sound p.valid hlo hl hh
  rwa [← hmatch, Rat.cast_abs] at h

theorem CubePower.upper_rpow {lo hi t : ℚ} (p : CubePower lo hi) (hmatch : t=p.base)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (t:ℝ)^q ≤ (p.cert.values.hi:ℝ) := by
  rw [hmatch]
  exact (PowerIntervalCertificate.sound p.valid hlo hl hh).2

theorem CornerPoint.sound {lo hi a b : ℚ} (point : CornerPoint lo hi) (form : CornerChart)
    (p : CornerProfile) (hmatch : point.Matches form a b) (hp : p.Nonneg)
    (hlo : 0 < lo) {q : ℝ} (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    form.residual p q (a:ℝ) (b:ℝ) ≤ (point.upper p:ℝ) := by
  have hex := (point.first.contains_moment hmatch.1 hlo hl hh).1
  have hey := (point.second.contains_moment hmatch.2.1 hlo hl hh).1
  have hsum : ∑ i, (p.weight i:ℝ) * moment q ((form.offsets i:ℝ) + (form.horizontal i:ℝ)*a +
      (form.vertical i:ℝ)*b) ≤ ∑ i, (p.weight i:ℝ) * ((point.shifted i).cert.values.hi:ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have h := ((point.shifted i).contains_moment (hmatch.2.2 i) hlo hl hh).2
    push_cast at h
    exact mul_le_mul_of_nonneg_left h (by exact_mod_cast hp.1 i)
  unfold CornerChart.residual CornerPoint.upper
  push_cast
  refine sub_le_sub hsum (add_le_add (add_le_add (le_refl _) ?_) ?_)
  · exact mul_le_mul_of_nonneg_left hex (by exact_mod_cast hp.2.1)
  · exact mul_le_mul_of_nonneg_left hey (by exact_mod_cast hp.2.2)

theorem momentGapBound_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (pow : CubePower lo hi) (ha : a ≤ b) (hm : |(b-a)/2| = pow.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentGapBound q (a:ℝ) (b:ℝ) pow.cert.values.hi := by
  apply momentGapBound_uniform hq hq₂ (by exact_mod_cast ha)
  have h := (pow.contains_moment hm hlo hl hh).2
  push_cast at h
  exact h

def cornerSeparatedError (hi a b powerCap : ℚ) : ℚ := hi*(hi-1)/8 * powerCap * (b-a)^2

theorem momentGapBound_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (pow : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=pow.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentGapBound q (a:ℝ) (b:ℝ) (cornerSeparatedError hi a b pow.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have hp := pow.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at hp
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at hp
  apply momentGapBound_separated hq hq₂ hB' hs
  unfold cornerSeparatedError
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

def CornerCheck (form : CornerChart) (profiles : List CornerProfile) (q : ℝ) (rect : RayRectangle) : Prop :=
  ∀ x y : ℝ, rect.horizontal.Contains x → rect.vertical.Contains y →
    profiles.Forall (fun p => form.residual p q x y ≤ 0)

def CornerCellMargin {lo hi : ℚ} (p00 p01 p10 p11 : CornerPoint lo hi) (p : CornerProfile)
    (ex ey : ℚ) : ℚ :=
  max (max (p00.upper p) (p01.upper p)) (max (p10.upper p) (p11.upper p)) +
    p.horizontal * ex + p.vertical * ey

theorem cornerCheck_leaf {lo hi : ℚ} {q : ℝ} {form : CornerChart} {profiles : List CornerProfile}
    (rect : RayRectangle) (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 ≤ q)
    (p00 p01 p10 p11 : CornerPoint lo hi)
    (m00 : p00.Matches form rect.horizontal.lo rect.vertical.lo)
    (m01 : p01.Matches form rect.horizontal.lo rect.vertical.hi)
    (m10 : p10.Matches form rect.horizontal.hi rect.vertical.lo)
    (m11 : p11.Matches form rect.horizontal.hi rect.vertical.hi)
    {ex ey : ℚ} (hgx : MomentGapBound q rect.horizontal.lo rect.horizontal.hi ex)
    (hgy : MomentGapBound q rect.vertical.lo rect.vertical.hi ey)
    (hp : profiles.Forall (fun p => p.Nonneg))
    (hm : profiles.Forall (fun p => CornerCellMargin p00 p01 p10 p11 p ex ey ≤ 0)) :
    CornerCheck form profiles q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have b00 := p00.sound form p m00 hn hlo hl hh
  have b01 := p01.sound form p m01 hn hlo hl hh
  have b10 := p10.sound form p m10 hn hlo hl hh
  have b11 := p11.sound form p m11 hn hlo hl hh
  let cap := max (max (p00.upper p:ℝ) (p01.upper p:ℝ)) (max (p10.upper p:ℝ) (p11.upper p:ℝ))
  have margin : (CornerCellMargin p00 p01 p10 p11 p ex ey:ℝ) ≤ 0 := by
    exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem
  unfold CornerCellMargin at margin
  push_cast at margin
  have hc := affineMomentResidual_rectangle (fun i => (p.weight i:ℝ)) (fun i => (form.offsets i:ℝ))
    (fun i => (form.horizontal i:ℝ)) (fun i => (form.vertical i:ℝ)) hq
    (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hgx hgy hx.1 hx.2 hy.1 hy.2 (k:=(p.constant:ℝ))
    (b00.trans ((le_max_left _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b01.trans ((le_max_right _ _).trans (le_max_left _ _) : _ ≤ cap))
    (b10.trans ((le_max_left _ _).trans (le_max_right _ _) : _ ≤ cap))
    (b11.trans ((le_max_right _ _).trans (le_max_right _ _) : _ ≤ cap))
  exact hc.trans margin

theorem cornerCheck_split {form : CornerChart} {profiles : List CornerProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : CornerCheck form profiles q (rect.half axis false))
    (h1 : CornerCheck form profiles q (rect.half axis true)) : CornerCheck form profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'

theorem momentGapBound_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (hlo : r.lo=a) (hhi : r.hi=b) (h : MomentGapBound q (a:ℝ) (b:ℝ) bound) :
    MomentGapBound q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [hlo,hhi]

def chartHorizontal (main : Fin 3) : Fin 3 := ![1,0,0] main
def chartVertical (main : Fin 3) : Fin 3 := ![2,2,1] main

def cornerChartOf (main : Fin 3) (shift : Fin 3 → ℚ) : CornerChart :=
  let signs : Fin 4 → Fin 3 → ℚ := ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]
  let entry k i := (signs i k - shift k)/2
  ⟨entry main, entry (chartHorizontal main), entry (chartVertical main)⟩

def cornerProfileOf (main : Fin 3) (w : Fin 4 → ℚ) (a : Fin 3 → ℚ) : CornerProfile :=
  ⟨w,a main,a (chartHorizontal main),a (chartVertical main)⟩

noncomputable def cornerShift (main : Fin 3) (shift : Fin 3 → ℚ) (x y : ℝ) : ℝ :=
  (shift main:ℝ)+(shift (chartHorizontal main):ℝ)*x+(shift (chartVertical main):ℝ)*y

theorem rayBudget_of_corner {main : Fin 3} {shift : Fin 3 → ℚ} {w : Fin 4 → ℚ} {a : Fin 3 → ℚ}
    {q x y : ℝ} (h : (cornerChartOf main shift).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y) (cornerShift main shift x y) := by
  have hx (i : Fin 4) :
      ((cornerChartOf main shift).offsets i:ℝ) + ((cornerChartOf main shift).horizontal i:ℝ)*x +
        ((cornerChartOf main shift).vertical i:ℝ)*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i -
        cornerShift main shift x y)/2 := by
    fin_cases main <;> fin_cases i <;> simp [cornerChartOf, cornerShift, chartHorizontal, chartVertical,
      signCenters, rayPoint, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ, chartHorizontal, chartVertical, rayPoint, moment,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
  unfold CornerChart.residual at h
  simp_rw [hx] at h
  have H := sub_nonpos.mp h
  change _ ≤ (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y at H
  rwa [hy] at H


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def blendCap (a b c : ℚ) : ℚ :=
  if c ≤ |a-b| then max a b else b+(a-b+c)^2/(4*c)

private theorem blend_le_max {a b c θ : ℝ} (hc : c ≤ |a-b|)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*a+(1-θ)*b+c*θ*(1-θ) ≤ max a b := by
  have hθc := sub_nonneg.mpr hθ'
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hc
    rw [max_eq_left h]
    have h₀ := (mul_le_mul_of_nonneg_right hc hθ).trans
      (mul_le_of_le_one_right (sub_nonneg.mpr h) hθ')
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθc (sub_nonpos.mpr h₀)
    nlinarith only [h₁]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hc
    rw [max_eq_right h]
    have hab : 0 ≤ -(a-b) := neg_nonneg.mpr (sub_nonpos.mpr h)
    have h₀ := (mul_le_mul_of_nonneg_right hc hθc).trans
      (mul_le_of_le_one_right hab (by linarith only [hθ]))
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hθ (sub_nonpos.mpr h₀)
    nlinarith only [h₁]

theorem blendCap_sound (a b c : ℚ) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) ≤ (blendCap a b c:ℝ) := by
  unfold blendCap
  split
  · rename_i h
    push_cast
    exact blend_le_max (by exact_mod_cast h) hθ hθ'
  · rename_i h
    push_cast
    have hc : |(a:ℝ)-(b:ℝ)| < (c:ℝ) := by exact_mod_cast lt_of_not_ge h
    have hC : 0 < 4*(c:ℝ) := mul_pos (by norm_num) ((abs_nonneg _).trans_lt hc)
    rw [← sub_le_iff_le_add']
    apply (le_div_iff₀ hC).2
    nlinarith only [sq_nonneg (2*(c:ℝ)*θ-((a:ℝ)-(b:ℝ)+(c:ℝ)))]

theorem exists_blend {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = θ*a + (1-θ)*b := by
  by_cases he : a = b
  · have hx := le_antisymm (he ▸ ha) hb
    exact ⟨0, le_rfl, zero_le_one, by simp [← hx]⟩
  have hd : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ha.trans hb) he)
  refine ⟨(b-x)/(b-a), div_nonneg (sub_nonneg.mpr hb) hd.le, (div_le_one hd).mpr ?_, ?_⟩
  · linarith
  · field_simp [hd.ne']
    ring

def MomentBlendGap (q a b cap : ℝ) : Prop :=
  ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b) ≤ cap*θ*(1-θ)

theorem momentBlendGap_uniform {q a b cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hab : a ≤ b) (hcap : 4*moment q ((b-a)/2) ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap hq hq₂ hθ hθ' hab
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem momentBlendGap_separated {q a b B cap : ℝ} (hq : 1 < q) (hq₂ : q ≤ 2)
    (hB : 0 < B) (hs : (B ≤ a ∧ B ≤ b) ∨ (a ≤ -B ∧ b ≤ -B))
    (hcap : q*(q-1)/2*B^(q-2)*(b-a)^2 ≤ cap) : MomentBlendGap q a b cap := by
  intro θ hθ hθ'
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hB hs hθ hθ'
  nlinarith only [H, mul_le_mul_of_nonneg_right hcap (mul_nonneg hθ (sub_nonneg.mpr hθ'))]

theorem affineMomentResidual_blend {n : ℕ} {q a b ax k upper : ℝ}
    (w offset slope radius curvature : Fin n → ℝ) (hq : 1 < q) (hq₂ : q ≤ 2)
    (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax)
    (hr : ∀ i, 0 < radius i)
    (ha : ∀ i, |offset i+slope i*a| ≤ radius i)
    (hb : ∀ i, |offset i+slope i*b| ≤ radius i)
    (hcurv : ∀ i, curvature i ≤ q*(q-1)/2*(radius i)^(q-2)*(slope i*(b-a))^2)
    (hgap : MomentBlendGap q a b upper) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    let R := fun t => (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t)
    R (θ*a+(1-θ)*b) ≤ θ*R a+(1-θ)*R b+
      (ax*upper-∑ i, w i*curvature i)*θ*(1-θ) := by
  let t := θ*a+(1-θ)*b
  have hθc := sub_nonneg.mpr hθ'
  have hR (i : Fin n) : curvature i*θ*(1-θ) ≤
      θ*moment q (offset i+slope i*a)+(1-θ)*moment q (offset i+slope i*b)-
        moment q (offset i+slope i*t) := by
    have H := moment_jensen_gap_lower hq hq₂ (hr i) (ha i) (hb i) hθ hθ'
    have h₀ : θ*(offset i+slope i*a)+(1-θ)*(offset i+slope i*b) = offset i+slope i*t := by
      dsimp [t]
      ring
    have h₁ : offset i+slope i*b-(offset i+slope i*a) = slope i*(b-a) := by ring
    rw [h₀,h₁] at H
    nlinarith only [H, mul_le_mul_of_nonneg_right (hcurv i) (mul_nonneg hθ hθc)]
  have hL (i : Fin n) : w i*moment q (offset i+slope i*t) ≤
      θ*(w i*moment q (offset i+slope i*a))+(1-θ)*(w i*moment q (offset i+slope i*b))-
        w i*curvature i*θ*(1-θ) := by
    have H := mul_le_mul_of_nonneg_left (hR i) (hw i)
    nlinarith only [H]
  have hS := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hL i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hS
  have hG := mul_le_mul_of_nonneg_left (hgap θ hθ hθ') hax
  change _ ≤ _ at hG
  change (∑ i, w i*moment q (offset i+slope i*t))-(k+ax*moment q t) ≤ _
  nlinarith only [hS,hG]

private theorem blendCap_bound {x A B θ : ℝ} {a b c : ℚ}
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (ha : A ≤ a) (hb : B ≤ b)
    (hx : x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ)) : x ≤ (blendCap a b c:ℝ) := by
  calc
    x ≤ θ*A+(1-θ)*B+(c:ℝ)*θ*(1-θ) := hx
    _ ≤ θ*(a:ℝ)+(1-θ)*(b:ℝ)+(c:ℝ)*θ*(1-θ) := by gcongr
    _ ≤ _ := blendCap_sound a b c hθ hθ'

theorem abs_biaffine_rectangle_le {a b c d x y offset sx sy t bound : ℝ}
    (h00 : |offset+sx*a+sy*c+t*a*c| ≤ bound) (h01 : |offset+sx*a+sy*d+t*a*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c+t*b*c| ≤ bound) (h11 : |offset+sx*b+sy*d+t*b*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y+t*x*y| ≤ bound := by
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend hxa hxb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hyc hyd
  have mix {A B t : ℝ} (h₀ : |A| ≤ bound) (h₁ : |B| ≤ bound)
      (ht : 0 ≤ t) (ht' : t ≤ 1) : |t*A+(1-t)*B| ≤ bound := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
    have H := add_le_add (mul_le_mul_of_nonneg_left h₀ ht)
      (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'))
    linarith only [H]
  have hY (z : ℝ) (hzc : |offset+sx*z+sy*c+t*z*c| ≤ bound)
      (hzd : |offset+sx*z+sy*d+t*z*d| ≤ bound) : |offset+sx*z+sy*y+t*z*y| ≤ bound := by
    rw [ey,show offset+sx*z+sy*(η*c+(1-η)*d)+t*z*(η*c+(1-η)*d) =
      η*(offset+sx*z+sy*c+t*z*c)+(1-η)*(offset+sx*z+sy*d+t*z*d) by ring]
    exact mix hzc hzd hη hη'
  rw [ex,show offset+sx*(θ*a+(1-θ)*b)+sy*y+t*(θ*a+(1-θ)*b)*y =
    θ*(offset+sx*a+sy*y+t*a*y)+(1-θ)*(offset+sx*b+sy*y+t*b*y) by ring]
  exact mix (hY a h00 h01) (hY b h10 h11) hθ hθ'

theorem abs_affine_rectangle_le {a b c d x y offset sx sy bound : ℝ}
    (h00 : |offset+sx*a+sy*c| ≤ bound) (h01 : |offset+sx*a+sy*d| ≤ bound)
    (h10 : |offset+sx*b+sy*c| ≤ bound) (h11 : |offset+sx*b+sy*d| ≤ bound)
    (hxa : a ≤ x) (hxb : x ≤ b) (hyc : c ≤ y) (hyd : y ≤ d) :
    |offset+sx*x+sy*y| ≤ bound := by
  simpa only [zero_mul,add_zero] using abs_biaffine_rectangle_le (t:=0)
    (by simpa only [zero_mul,add_zero] using h00) (by simpa only [zero_mul,add_zero] using h01)
    (by simpa only [zero_mul,add_zero] using h10) (by simpa only [zero_mul,add_zero] using h11)
    hxa hxb hyc hyd

theorem biaffineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy cross radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v+cross i*u*v| ≤ radius i)
    (hLowerX : ∀ i v, c ≤ v → v ≤ d →
      lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*((sx i+cross i*v)*(b-a))^2)
    (hLowerY : ∀ i u, a ≤ u → u ≤ b →
      lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*((sy i+cross i*u)*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
      (k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v+cross i*u*v))-
    (k+ax*moment q u+ay*moment q v)
  dsimp only
  intro H00 H01 H10 H11
  obtain ⟨θ,hθ,hθ',ex⟩ := exists_blend ha hb
  obtain ⟨η,hη,hη',ey⟩ := exists_blend hc hd
  have hX (v : ℝ) (hv₀ : c ≤ v) (hv₁ : v ≤ d) :
      R x v ≤ θ*R a v+(1-θ)*R b v+(cx:ℝ)*θ*(1-θ) := by
    rw [hcx,ex]
    have e (i : Fin n) (t : ℝ) : offset i+sy i*v+(sx i+cross i*v)*t =
        offset i+sx i*t+sy i*v+cross i*t*v := by ring
    have H := affineMomentResidual_blend (k:=k+ay*moment q v) w (fun i => offset i+sy i*v)
      (fun i => sx i+cross i*v) radius lowerX
      hq hq₂ hw hax hr (fun i => by rw [e]; exact hR i a v le_rfl (ha.trans hb) hv₀ hv₁)
      (fun i => by rw [e]; exact hR i b v (ha.trans hb) le_rfl hv₀ hv₁)
      (fun i => hLowerX i v hv₀ hv₁) hUpperX hθ hθ'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sy i*v+(sx i+cross i*v)*t))-
        (k+ay*moment q v+ax*moment q t) = R t v := by
      unfold R
      simp_rw [e]
      ring
    dsimp only at H
    simpa only [eR] using H
  have hY (u : ℝ) (hu₀ : a ≤ u) (hu₁ : u ≤ b) :
      R u y ≤ η*R u c+(1-η)*R u d+(cy:ℝ)*η*(1-η) := by
    rw [hcy,ey]
    have e (i : Fin n) (t : ℝ) : offset i+sx i*u+(sy i+cross i*u)*t =
        offset i+sx i*u+sy i*t+cross i*u*t := by ring
    have H := affineMomentResidual_blend (k:=k+ax*moment q u) w (fun i => offset i+sx i*u)
      (fun i => sy i+cross i*u) radius lowerY
      hq hq₂ hw hay hr (fun i => by rw [e]; exact hR i u c hu₀ hu₁ le_rfl (hc.trans hd))
      (fun i => by rw [e]; exact hR i u d hu₀ hu₁ (hc.trans hd) le_rfl)
      (fun i => hLowerY i u hu₀ hu₁) hUpperY hη hη'
    have eR (t : ℝ) : (∑ i, w i*moment q (offset i+sx i*u+(sy i+cross i*u)*t))-
        (k+ax*moment q u+ay*moment q t) = R u t := by
      unfold R
      simp_rw [e]
    dsimp only at H
    simpa only [eR] using H
  push_cast
  apply le_min
  · exact blendCap_bound hθ hθ'
      (blendCap_bound hη hη' H00 H01 (hY a le_rfl (ha.trans hb)))
      (blendCap_bound hη hη' H10 H11 (hY b (ha.trans hb) le_rfl)) (hX y hc hd)
  · exact blendCap_bound hη hη'
      (blendCap_bound hθ hθ' H00 H10 (hX c le_rfl (hc.trans hd)))
      (blendCap_bound hθ hθ' H01 H11 (hX d (hc.trans hd) le_rfl)) (hY x ha hb)

theorem affineMomentResidual_rectangle_blend {n : ℕ} {q a b c d x y k ax ay gx gy : ℝ}
    {p00 p01 p10 p11 cx cy : ℚ}
    (w offset sx sy radius lowerX lowerY : Fin n → ℝ)
    (hq : 1 < q) (hq₂ : q ≤ 2) (hw : ∀ i, 0 ≤ w i) (hax : 0 ≤ ax) (hay : 0 ≤ ay)
    (hr : ∀ i, 0 < radius i)
    (hR : ∀ i u v, a ≤ u → u ≤ b → c ≤ v → v ≤ d →
      |offset i+sx i*u+sy i*v| ≤ radius i)
    (hLowerX : ∀ i, lowerX i ≤ q*(q-1)/2*(radius i)^(q-2)*(sx i*(b-a))^2)
    (hLowerY : ∀ i, lowerY i ≤ q*(q-1)/2*(radius i)^(q-2)*(sy i*(d-c))^2)
    (hUpperX : MomentBlendGap q a b gx) (hUpperY : MomentBlendGap q c d gy)
    (hcx : (cx:ℝ) = ax*gx-∑ i, w i*lowerX i) (hcy : (cy:ℝ) = ay*gy-∑ i, w i*lowerY i)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ y) (hd : y ≤ d) :
    let R := fun u v => (∑ i, w i*moment q (offset i+sx i*u+sy i*v))-(k+ax*moment q u+ay*moment q v)
    R a c ≤ p00 → R a d ≤ p01 → R b c ≤ p10 → R b d ≤ p11 →
    let yFirst := blendCap (blendCap p00 p01 cy) (blendCap p10 p11 cy) cx
    let xFirst := blendCap (blendCap p00 p10 cx) (blendCap p01 p11 cx) cy
    R x y ≤ (min yFirst xFirst:ℚ) := by
  simpa only [zero_mul,add_zero] using biaffineMomentResidual_rectangle_blend
    (p00:=p00) (p01:=p01) (p10:=p10) (p11:=p11) (k:=k)
    w offset sx sy (fun _ => 0) radius lowerX lowerY hq hq₂ hw hax hay hr
    (fun i u v h₁ h₂ h₃ h₄ => by simpa only [zero_mul,add_zero] using hR i u v h₁ h₂ h₃ h₄)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerX i)
    (fun i _ _ _ => by simpa only [zero_mul,add_zero] using hLowerY i)
    hUpperX hUpperY hcx hcy ha hb hc hd


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem momentBlendGap_rational_uniform {lo hi a b : ℚ} {q : ℝ}
    (p : CubePower lo hi) (hab : a ≤ b) (hm : |(b-a)/2| = p.base)
    (hlo : 0 < lo) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ))
    (hq : 1 < q) (hq₂ : q ≤ 2) : MomentBlendGap q (a:ℝ) (b:ℝ) (4*p.cert.values.hi:ℚ) := by
  apply momentBlendGap_uniform hq hq₂ (by exact_mod_cast hab)
  have H := (p.contains_moment hm hlo hl hh).2
  push_cast at H ⊢
  linarith only [H]

def cornerBlendUpper (hi a b v : ℚ) : ℚ := hi*(hi-1)/2*v*(b-a)^2

theorem momentBlendGap_rational_separated {lo hi a b B : ℚ} {q : ℝ}
    (p : CubePower (2-hi) (2-lo)) (hB : 0 < B) (hm : 1/B=p.base)
    (hSep : (B≤a ∧ B≤b) ∨ (a≤ -B ∧ b≤ -B)) (hhi : hi<2)
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q) (hq₂ : q ≤ 2) :
    MomentBlendGap q (a:ℝ) (b:ℝ) (cornerBlendUpper hi a b p.cert.values.hi:ℝ) := by
  have hB' : 0 < (B:ℝ) := by exact_mod_cast hB
  have hs : ((B:ℝ)≤a ∧ (B:ℝ)≤b) ∨ ((a:ℝ)≤ -(B:ℝ) ∧ (b:ℝ)≤ -(B:ℝ)) := by
    rcases hSep with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
    · exact Or.inr ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  have H := p.upper_rpow hm (sub_pos.mpr hhi) (q:=2-q) (by push_cast; linarith) (by push_cast; linarith)
  push_cast at H
  rw [one_div, Real.inv_rpow hB'.le, ← Real.rpow_neg hB'.le, neg_sub] at H
  apply momentBlendGap_separated hq hq₂ hB' hs
  unfold cornerBlendUpper
  push_cast
  have hq0 : 0 ≤ q := (zero_lt_one.trans hq).le
  have hhi₁ : (1:ℝ) < hi := hq.trans_le hh
  have hhi₀ : (0:ℝ) < hi := zero_lt_one.trans hhi₁
  gcongr

theorem momentBlendGap_cast_interval {q : ℝ} {bound a b : ℚ} {r : RatInterval}
    (ha : r.lo=a) (hb : r.hi=b) (h : MomentBlendGap q (a:ℝ) (b:ℝ) bound) :
    MomentBlendGap q (r.lo:ℝ) (r.hi:ℝ) bound := by
  rwa [ha,hb]

def cornerBlendLower {lo hi : ℚ} (p : CubePower (2-hi) (2-lo)) (a b slope : ℚ) : ℚ :=
  lo*(lo-1)/2*p.cert.values.lo*(slope*(b-a))^2

theorem cornerBlendLower_sound {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*((s:ℝ)*(b-a))^2 := by
  have hbase' : 0 < (p.base:ℝ) := by exact_mod_cast hbase
  have hb : 0 < (1/(p.base:ℝ)) := by positivity
  have hP := (PowerIntervalCertificate.sound p.valid (sub_pos.mpr hhi) (q:=2-q)
    (by push_cast; linarith) (by push_cast; linarith)).1
  rw [show q-2 = -(2-q) by ring, Real.rpow_neg hb.le,one_div, Real.inv_rpow hbase'.le, inv_inv]
  unfold cornerBlendLower
  push_cast
  have hlo₁ : (1:ℝ) ≤ lo := by exact_mod_cast hlo
  have hlo₀ : 0 ≤ (lo:ℝ) := zero_le_one.trans hlo₁
  have hq₀ : 0 ≤ q := hlo₀.trans hl
  calc
    _ ≤ (lo:ℝ)*((lo:ℝ)-1)/2*(p.base:ℝ)^(2-q)*((s:ℝ)*((b:ℝ)-(a:ℝ)))^2 := by gcongr
    _ ≤ _ := by gcongr

def CornerBlendRadii.Valid {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo))
    (f : CornerChart) (r : RayRectangle) : Prop :=
  ∀ i, 0 < (p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.lo+f.vertical i*r.vertical.hi| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.lo| ≤ 1/(p i).base ∧
    |f.offsets i+f.horizontal i*r.horizontal.hi+f.vertical i*r.vertical.hi| ≤ 1/(p i).base

instance {lo hi : ℚ} (p : Fin 4 → CubePower (2-hi) (2-lo)) (f : CornerChart) (r : RayRectangle) :
    Decidable (CornerBlendRadii.Valid p f r) := by
  unfold CornerBlendRadii.Valid
  infer_instance

def cornerSharpMargin {lo hi : ℚ} (f : CornerChart) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem cornerCheck_sharp {lo hi : ℚ} {q : ℝ} {f : CornerChart} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches f r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches f r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches f r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches f r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : CornerBlendRadii.Valid rad f r)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => cornerSharpMargin f r c00 c01 c10 c11 rad gx gy p ≤ 0)) :
    CornerCheck f ps q r := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hR (i : Fin 4) (u v : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ))
      (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.offsets i:ℝ)+(f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v| ≤ 1/(rad i).base := by
    obtain ⟨_,h00,h01,h10,h11⟩ := hr i
    exact abs_affine_rectangle_le (by exact_mod_cast h00) (by exact_mod_cast h01)
      (by exact_mod_cast h10) (by exact_mod_cast h11) hu₀ hu₁ hv₀ hv₁
  have H := affineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.offsets i:ℝ)) (fun i => (f.horizontal i:ℝ)) (fun i => (f.vertical i:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontal i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.vertical i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad hR (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    (fun i => cornerBlendLower_sound (rad i) (hr i).1 hlo hhi hl hh)
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (c00.sound f p m00 hn hpos hl hh) (c01.sound f p m01 hn hpos hl hh)
    (c10.sound f p m10 hn hpos hl hh) (c11.sound f p m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamThinStrip111010Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)],![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)]⟩,
  ⟨![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)]⟩,
  ⟨![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)],![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)],![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)],![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)],![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)],![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)],![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def box_00000 : RayRectangle := box_0000.half true false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def box_00000000 : RayRectangle := box_0000000.half false false

private def box_000000000 : RayRectangle := box_00000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (31352895/33554432:ℚ) (8980232879075,8980232879085) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (33658817/33554432:ℚ) (10049351687115,10049351687118) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (33450047/33554432:ℚ) (9950738039982,9950738039985) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (15170311/16777216:ℚ) (8525048570394,8525048570406) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16286969/16777216:ℚ) (9540832589916,9540832589922) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (17267463/16777216:ℚ) (10467084312062,10467084312069) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (14653469/16777216:ℚ) (8069317098771,8069317098786) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15755235/16777216:ℚ) (9051872577000,9051872577009) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (15702045/16777216:ℚ) (9003485065960,9003485065969) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (16750621/16777216:ℚ) (9974887055066,9974887055069) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_000000000 : Fin 3 → ℚ := ![(4613265/4194304:ℚ), (182445/1048576:ℚ), (161283/1048576:ℚ)]

private def mixed_000000000 : ℚ := (20913/131072:ℚ)

private def form_000000000 : CornerBilinear := cornerBilinearOf 0 shift_000000000 mixed_000000000

private theorem check_000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000000) (cross:=mixed_000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000000) (ps:=profiles) box_000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_000000001 : RayRectangle := box_00000000.half true true

private def pw23 := cornerPower qLo qHi (14579559/16777216:ℚ) (8004903595666,8004903595681) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16877721/16777216:ℚ) (10095114429842,10095114429846) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16676711/16777216:ℚ) (9905218293538,9905218293542) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (28273857/33554432:ℚ) (7623151063629,7623151063646) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (30446399/33554432:ℚ) (8572203274376,8572203274388) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (32468161/33554432:ℚ) (9491774189336,9491774189342) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw26,pw27,pw28,pw28]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000001 : Fin 3 → ℚ := ![(17267415/2097152:ℚ), (17461635/2097152:ℚ), (8140367/1048576:ℚ)]

private def mixed_000000001 : ℚ := (145087/16384:ℚ)

private def form_000000001 : CornerBilinear := cornerBilinearOf 0 shift_000000001 mixed_000000001

private theorem check_000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000001) (cross:=mixed_000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000001) (ps:=profiles) box_000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw22,pw21,pw21] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000000 :=
  adaptiveCornerCheck_split box_00000000 true check_000000000 check_000000001

private def box_00000001 : RayRectangle := box_0000000.half false true

private def pw29 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (28276025/33554432:ℚ) (7624077546678,7624077546695) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (30444231/33554432:ℚ) (8571235830565,8571235830577) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (36664633/33554432:ℚ) (11508454780478,11508454780492) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw29,pw0,![pw30,pw31,pw30,pw32]⟩

private def pw33 := cornerPower qLo qHi (13104765/16777216:ℚ) (6760025427992,6760025428012) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (14158211/16777216:ℚ) (7641348585230,7641348585246) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (15201917/16777216:ℚ) (8553216530017,8553216530029) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (17299069/16777216:ℚ) (10497466433466,10497466433473) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw29,pw7,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw37.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_00000001 : Fin 3 → ℚ := ![(16146659/16777216:ℚ), (34715/2097152:ℚ), (32277/2097152:ℚ)]

private def mixed_00000001 : ℚ := (135/131072:ℚ)

private def form_00000001 : CornerBilinear := cornerBilinearOf 0 shift_00000001 mixed_00000001

private theorem check_00000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000001) (cross:=mixed_00000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000001) (ps:=profiles) box_00000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw21,pw19,pw39] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_split box_0000000 false check_00000000 check_00000001

private def box_0000001 : RayRectangle := box_000000.half true true

private def box_00000010 : RayRectangle := box_0000001.half false false

private def pw40 := cornerPower qLo qHi (6585925/8388608:ℚ) (6814955834088,6814955834109) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (8094139/8388608:ℚ) (9449364097848,9449364097854) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (8683077/8388608:ℚ) (10562061332827,10562061332833) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw29,![pw40,pw41,pw42,pw40]⟩

private def pw43 := cornerPower qLo qHi (6243677/8388608:ℚ) (6262235496077,6262235496099) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (7387811/8388608:ℚ) (8176192027014,8176192027028) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8340829/8388608:ℚ) (9909875786715,9909875786719) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7292253/8388608:ℚ) (8009209017573,8009209017587) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw29,![pw43,pw44,pw45,pw46]⟩

private def shift_00000010 : Fin 3 → ℚ := ![(-992827/2097152:ℚ), (-1087113/1048576:ℚ), (-2294057/1048576:ℚ)]

private def mixed_00000010 : ℚ := (-483731/262144:ℚ)

private def form_00000010 : CornerBilinear := cornerBilinearOf 0 shift_00000010 mixed_00000010

private theorem check_00000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00000010) (cross:=mixed_00000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00000010) (ps:=profiles) box_00000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt8 pt5 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw22,pw20,pw19] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_00000011 : RayRectangle := box_0000001.half false true

private def box_000000110 : RayRectangle := box_00000011.half true false

private def pw47 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (27159985/33554432:ℚ) (7152669583411,7152669583430) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (29463119/33554432:ℚ) (8137580736414,8137580736429) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (33451441/33554432:ℚ) (9951395312721,9951395312724) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (31354289/33554432:ℚ) (8980865724091,8980865724100) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (25177273/33554432:ℚ) (6342929314159,6342929314181) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (27251527/33554432:ℚ) (7190917320308,7190917320327) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (31468729/33554432:ℚ) (9032875050258,9032875050267) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (33565881/33554432:ℚ) (10005408539329,10005408539332) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw29,pw47,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_000000110 : Fin 3 → ℚ := ![(11502423/8388608:ℚ), (1175435/2097152:ℚ), (506009/1048576:ℚ)]

private def mixed_000000110 : ℚ := (81615/131072:ℚ)

private def form_000000110 : CornerBilinear := cornerBilinearOf 0 shift_000000110 mixed_000000110

private theorem check_000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000110) (cross:=mixed_000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000110) (ps:=profiles) box_000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw21,pw22] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_000000111 : RayRectangle := box_00000011.half true true

private def pw58 := cornerPower qLo qHi (3018211/4194304:ℚ) (5935981276307,5935981276331) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (3273245/4194304:ℚ) (6750392608756,6750392608777) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4066787/4194304:ℚ) (9522436059615,9522436059621) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw29,pw29,![pw58,pw59,pw60,pw60]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw37.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000000111 : Fin 3 → ℚ := ![(26658897/4194304:ℚ), (3778109/524288:ℚ), (6939143/1048576:ℚ)]

private def mixed_000000111 : ℚ := (288423/32768:ℚ)

private def form_000000111 : CornerBilinear := cornerBilinearOf 0 shift_000000111 mixed_000000111

private theorem check_000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000000111) (cross:=mixed_000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000000111) (ps:=profiles) box_000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt9 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw38,pw21,pw22] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_00000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000011 :=
  adaptiveCornerCheck_split box_00000011 true check_000000110 check_000000111

private theorem check_0000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_split box_0000001 false check_00000010 check_00000011

private theorem check_000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw61 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw62,pw63,pw62,pw64]⟩

private def pw65 := cornerPower qLo qHi (20026401/33554432:ℚ) (4413015333067,4413015333094) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (21916639/33554432:ℚ) (5091199035559,5091199035585) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (28415009/33554432:ℚ) (7683558267866,7683558267882) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (36803617/33554432:ℚ) (11577675236619,11577675236633) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw61,pw29,![pw65,pw66,pw67,pw68]⟩

private def pw69 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw70 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw37.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw71 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(16199349/16777216:ℚ), (163/8192:ℚ), (36203/2097152:ℚ)]

private def mixed_000001 : ℚ := (2813/1048576:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 0 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw18,pw21,pw71] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half true true

private def box_000010 : RayRectangle := box_00001.half false false

private def box_0000100 : RayRectangle := box_000010.half true false

private def box_00001000 : RayRectangle := box_0000100.half false false

private def pw72 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (6068625/8388608:ℚ) (5986250811109,5986250811132) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (7562863/8388608:ℚ) (8485371781961,8485371781974) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (9214353/8388608:ℚ) (11604508738485,11604508738499) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw72,![pw73,pw74,pw75,pw73]⟩

private def pw76 := cornerPower qLo qHi (5581999/8388608:ℚ) (5243483459206,5243483459232) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (7000913/8388608:ℚ) (7508006190600,7508006190617) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (8727727/8388608:ℚ) (10648273330713,10648273330721) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (6630575/8388608:ℚ) (6888330515590,6888330515610) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw72,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw80.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_00001000 : Fin 3 → ℚ := ![(-1991699/4194304:ℚ), (-171057/131072:ℚ), (-287009/131072:ℚ)]

private def mixed_00001000 : ℚ := (-72189/32768:ℚ)

private def form_00001000 : CornerBilinear := cornerBilinearOf 0 shift_00001000 mixed_00001000

private theorem check_00001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001000) (cross:=mixed_00001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001000) (ps:=profiles) box_00001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw19,pw81,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00001001 : RayRectangle := box_0000100.half false true

private def pw82 := cornerPower qLo qHi (20791957/33554432:ℚ) (4683368979070,4683368979097) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (25345387/33554432:ℚ) (6410188345442,6410188345464) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (33374869/33554432:ℚ) (9915315258745,9915315258748) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (29180565/33554432:ℚ) (8014237442583,8014237442598) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw29,pw72,![pw82,pw83,pw84,pw85]⟩

private def shift_00001001 : Fin 3 → ℚ := ![(-4813143/8388608:ℚ), (-1486991/1048576:ℚ), (-5498693/2097152:ℚ)]

private def mixed_00001001 : ℚ := (-707019/262144:ℚ)

private def form_00001001 : CornerBilinear := cornerBilinearOf 0 shift_00001001 mixed_00001001

private theorem check_00001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001001) (cross:=mixed_00001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001001) (ps:=profiles) box_00001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw38,pw20,pw21] (by decide +kernel) (gx:=gap3Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000100 :=
  adaptiveCornerCheck_split box_0000100 false check_00001000 check_00001001

private def box_0000101 : RayRectangle := box_000010.half true true

private def pw86 := cornerPower qLo qHi (21701163/33554432:ℚ) (5012092626987,5012092627013) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (28630485/33554432:ℚ) (7776111939702,7776111939718) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (38478379/33554432:ℚ) (12423751873698,12423751873719) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw86,pw87,pw88,pw86]⟩

private def pw89 := cornerPower qLo qHi (9166065/16777216:ℚ) (3836089738474,3836089738502) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (11805455/16777216:ℚ) (5728960342299,5728960342324) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (17554673/16777216:ℚ) (10744364334080,10744364334088) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (13360369/16777216:ℚ) (6970194897411,6970194897431) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw29,pw61,![pw89,pw90,pw91,pw92]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_0000101 : Fin 3 → ℚ := ![(16525059/16777216:ℚ), (1279311/4194304:ℚ), (-22145/2097152:ℚ)]

private def mixed_0000101 : ℚ := (56755/262144:ℚ)

private def form_0000101 : CornerBilinear := cornerBilinearOf 0 shift_0000101 mixed_0000101

private theorem check_0000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000101) (cross:=mixed_0000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000101) (ps:=profiles) box_0000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw38,pw93,pw16] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000010 :=
  adaptiveCornerCheck_split box_000010 true check_0000100 check_0000101

private def box_000011 : RayRectangle := box_00001.half false true

private def box_0000110 : RayRectangle := box_000011.half true false

private def box_00001100 : RayRectangle := box_0000110.half false false

private def box_000011000 : RayRectangle := box_00001100.half true false

private def pw94 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (22968161/33554432:ℚ) (5483750155982,5483750156007) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (25266335/33554432:ℚ) (6378528617298,6378528617320) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (33453921/33554432:ℚ) (9952564675422,9952564675426) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (31356769/33554432:ℚ) (8981991629655,8981991629664) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw29,pw94,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (11042297/16777216:ℚ) (5153175865178,5153175865204) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (12026375/16777216:ℚ) (5899809003530,5899809003554) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (15236601/16777216:ℚ) (8584167117757,8584167117769) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (17333753/16777216:ℚ) (10530844752703,10530844752709) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw72,pw29,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (10527083/16777216:ℚ) (4777325249686,4777325249712) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (11493013/16777216:ℚ) (5490512110210,5490512110236) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (15769963/16777216:ℚ) (9065287711245,9065287711254) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16818539/16777216:ℚ) (10039066417120,10039066417123) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw72,pw94,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw107.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw108 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_000011000 : Fin 3 → ℚ := ![(3127143/2097152:ℚ), (900623/1048576:ℚ), (753643/1048576:ℚ)]

private def mixed_000011000 : ℚ := (147099/131072:ℚ)

private def form_000011000 : CornerBilinear := cornerBilinearOf 0 shift_000011000 mixed_000011000

private theorem check_000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000011000) (cross:=mixed_000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000011000) (ps:=profiles) box_000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw108,pw21,pw20] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_000011001 : RayRectangle := box_00001100.half true true

private def box_0000110010 : RayRectangle := box_000011001.half false false

private def pw109 := cornerPower qLo qHi (22084107/33554432:ℚ) (5152995758135,5152995758161) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (24053237/33554432:ℚ) (5899998335407,5899998335431) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32569867/33554432:ℚ) (9538942770840,9538942770846) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw94,pw94,![pw109,pw110,pw111,pw111]⟩

private def pw112 := cornerPower qLo qHi (5218177/8388608:ℚ) (4712230731032,4712230731059) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (5791871/8388608:ℚ) (5559368552640,5559368552665) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8363905/8388608:ℚ) (9953365812446,9953365812449) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (7839617/8388608:ℚ) (8982762995832,8982762995841) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw94,pw72,![pw112,pw113,pw114,pw115]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw80.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000110010 : Fin 3 → ℚ := ![(132552745/16777216:ℚ), (10777377/1048576:ℚ), (653127/65536:ℚ)]

private def mixed_0000110010 : ℚ := (964805/65536:ℚ)

private def form_0000110010 : CornerBilinear := cornerBilinearOf 0 shift_0000110010 mixed_0000110010

private theorem check_0000110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000110010) (cross:=mixed_0000110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000110010) (ps:=profiles) box_0000110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt17 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw108,pw21,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_0000110011 : RayRectangle := box_000011001.half false true

private def pw116 := cornerPower qLo qHi (20024523/33554432:ℚ) (4412359436745,4412359436772) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (21918517/33554432:ℚ) (5091890502760,5091890502786) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (32607435/33554432:ℚ) (9556387643057,9556387643063) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw116,pw117,pw118,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_0000110011 : Fin 3 → ℚ := ![(36199059/16777216:ℚ), (2017951/1048576:ℚ), (1836493/1048576:ℚ)]

private def mixed_0000110011 : ℚ := (45439/16384:ℚ)

private def form_0000110011 : CornerBilinear := cornerBilinearOf 0 shift_0000110011 mixed_0000110011

private theorem check_0000110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000110011) (cross:=mixed_0000110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000110011) (ps:=profiles) box_0000110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw119,pw21,pw22] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011001 :=
  adaptiveCornerCheck_split box_000011001 false check_0000110010 check_0000110011

private theorem check_00001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001100 :=
  adaptiveCornerCheck_split box_00001100 true check_000011000 check_000011001

private def box_00001101 : RayRectangle := box_0000110.half false true

private def pw120 := cornerPower qLo qHi (561491/1048576:ℚ) (3715931046374,3715931046402) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (618157/1048576:ℚ) (4327622082421,4327622082448) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (954707/1048576:ℚ) (8618759935596,8618759935607) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1085779/1048576:ℚ) (10568144637065,10568144637072) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw61,pw72,![pw120,pw121,pw122,pw123]⟩

private def shift_00001101 : Fin 3 → ℚ := ![(16251879/16777216:ℚ), (47251/2097152:ℚ), (43991/2097152:ℚ)]

private def mixed_00001101 : ℚ := (691/131072:ℚ)

private def form_00001101 : CornerBilinear := cornerBilinearOf 0 shift_00001101 mixed_00001101

private theorem check_00001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001101) (cross:=mixed_00001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001101) (ps:=profiles) box_00001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt25 pt14 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw119,pw21,pw81] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_0000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000110 :=
  adaptiveCornerCheck_split box_0000110 false check_00001100 check_00001101

private def box_0000111 : RayRectangle := box_000011.half true true

private def box_00001110 : RayRectangle := box_0000111.half false false

private def pw124 := cornerPower qLo qHi (8305601/16777216:ℚ) (3281206411272,3281206411300) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10568767/16777216:ℚ) (4807342267816,4807342267843) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (16694209/16777216:ℚ) (9921695906245,9921695906248) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (14597057/16777216:ℚ) (8020136107338,8020136107353) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw72,pw61,![pw124,pw125,pw126,pw127]⟩

private def shift_00001110 : Fin 3 → ℚ := ![(-3969693/8388608:ℚ), (-429719/262144:ℚ), (-6083639/2097152:ℚ)]

private def mixed_00001110 : ℚ := (-476747/131072:ℚ)

private def form_00001110 : CornerBilinear := cornerBilinearOf 0 shift_00001110 mixed_00001110

private theorem check_00001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001110) (cross:=mixed_00001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001110) (ps:=profiles) box_00001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw108,pw20,pw21] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_00001111 : RayRectangle := box_0000111.half false true

private def box_000011110 : RayRectangle := box_00001111.half true false

private def pw128 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (18777597/33554432:ℚ) (3984880462929,3984880462957) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (21068291/33554432:ℚ) (4782406135293,4782406135320) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33457661/33554432:ℚ) (9954328245718,9954328245721) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (31360509/33554432:ℚ) (8983689666395,8983689666405) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw72,pw128,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (16939745/33554432:ℚ) (3384659148813,3384659148841) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (18711839/33554432:ℚ) (3962785280043,3962785280071) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (31619809/33554432:ℚ) (9101705684019,9101705684028) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33716961/33554432:ℚ) (10076880178555,10076880178558) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw61,pw128,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw137.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_000011110 : Fin 3 → ℚ := ![(12498187/8388608:ℚ), (2229931/2097152:ℚ), (896445/1048576:ℚ)]

private def mixed_000011110 : ℚ := (218959/131072:ℚ)

private def form_000011110 : CornerBilinear := cornerBilinearOf 0 shift_000011110 mixed_000011110

private theorem check_000011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000011110) (cross:=mixed_000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000011110) (ps:=profiles) box_000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt28 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw138,pw21,pw20] (by decide +kernel) (gx:=gap9Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_000011111 : RayRectangle := box_00001111.half true true

private def box_0000111110 : RayRectangle := box_000011111.half false false

private def pw139 := cornerPower qLo qHi (17967265/33554432:ℚ) (3715784525931,3715784525959) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (19781471/33554432:ℚ) (4327777081795,4327777081822) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (32647329/33554432:ℚ) (9574925479647,9574925479653) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw128,pw128,![pw139,pw140,pw141,pw141]⟩

private def pw142 := cornerPower qLo qHi (16682865/33554432:ℚ) (3303670757883,3303670757911) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (18968719/33554432:ℚ) (4049355869931,4049355869959) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (33460081/33554432:ℚ) (9955469440891,9955469440894) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (31362929/33554432:ℚ) (8984788459177,8984788459186) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw128,pw61,![pw142,pw143,pw144,pw145]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0000111110 : Fin 3 → ℚ := ![(5458343/1048576:ℚ), (8176199/1048576:ℚ), (7702131/1048576:ℚ)]

private def mixed_0000111110 : ℚ := (881995/65536:ℚ)

private def form_0000111110 : CornerBilinear := cornerBilinearOf 0 shift_0000111110 mixed_0000111110

private theorem check_0000111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000111110) (cross:=mixed_0000111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000111110) (ps:=profiles) box_0000111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw138,pw21,pw21] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_0000111111 : RayRectangle := box_000011111.half false true

private def pw146 := cornerPower qLo qHi (15912759/33554432:ℚ) (3065244812427,3065244812455) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (17641673/33554432:ℚ) (3609627811085,3609627811112) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (32689975/33554432:ℚ) (9594756766874,9594756766879) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw146,pw147,pw148,pw148]⟩

private def pw149 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0000111111 : Fin 3 → ℚ := ![(34787735/16777216:ℚ), (1168891/524288:ℚ), (1040451/524288:ℚ)]

private def mixed_0000111111 : ℚ := (128707/32768:ℚ)

private def form_0000111111 : CornerBilinear := cornerBilinearOf 0 shift_0000111111 mixed_0000111111

private theorem check_0000111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000111111) (cross:=mixed_0000111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000111111) (ps:=profiles) box_0000111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw149,pw21,pw22] (by decide +kernel) (gx:=gap13Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_000011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011111 :=
  adaptiveCornerCheck_split box_000011111 false check_0000111110 check_0000111111

private theorem check_00001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001111 :=
  adaptiveCornerCheck_split box_00001111 true check_000011110 check_000011111

private theorem check_0000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000111 :=
  adaptiveCornerCheck_split box_0000111 false check_00001110 check_00001111

private theorem check_000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000011 :=
  adaptiveCornerCheck_split box_000011 true check_0000110 check_0000111

private theorem check_00001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_split box_00001 false check_000010 check_000011

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def pw150 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (18339947/33554432:ℚ) (3838682658313,3838682658341) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (23603093/33554432:ℚ) (5725954403491,5725954403516) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (43505771/33554432:ℚ) (15093118444479,15093118444524) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw150,pw0,![pw151,pw152,pw151,pw153]⟩

private def pw154 := cornerPower qLo qHi (15610805/33554432:ℚ) (2973568739078,2973568739105) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (17943627/33554432:ℚ) (3708039353473,3708039353500) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (23999413/33554432:ℚ) (5879086656633,5879086656657) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (40776629/33554432:ℚ) (13620253446267,13620253446298) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw150,pw29,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw158.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_000100 : Fin 3 → ℚ := ![(23980145/16777216:ℚ), (1986927/2097152:ℚ), (357943/524288:ℚ)]

private def mixed_000100 : ℚ := (699191/524288:ℚ)

private def form_000100 : CornerBilinear := cornerBilinearOf 0 shift_000100 mixed_000100

private theorem check_000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100) (cross:=mixed_000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100) (ps:=profiles) box_000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw108,pw16,pw159] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half false false

private def pw160 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (8985665/16777216:ℚ) (3717117055413,3717117055440) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (9888703/16777216:ℚ) (4326367599138,4326367599165) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (13179969/16777216:ℚ) (6821614942482,6821614942503) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (19471425/16777216:ℚ) (12662281124706,12662281124729) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw160,pw29,![pw161,pw162,pw163,pw164]⟩

private def pw165 := cornerPower qLo qHi (6930989/16777216:ℚ) (2463166498156,2463166498182) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (7749075/16777216:ℚ) (2939629382835,2939629382863) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (15319597/16777216:ℚ) (8658396708364,8658396708375) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (17416749/16777216:ℚ) (10610874995369,10610874995377) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw160,pw61,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw169.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw170 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_0001010 : Fin 3 → ℚ := ![(16293887/16777216:ℚ), (54951/2097152:ℚ), (48911/2097152:ℚ)]

private def mixed_0001010 : ℚ := (2145/262144:ℚ)

private def form_0001010 : CornerBilinear := cornerBilinearOf 0 shift_0001010 mixed_0001010

private theorem check_0001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010) (cross:=mixed_0001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010) (ps:=profiles) box_0001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw138,pw21,pw170] (by decide +kernel) (gx:=gap15Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_0001011 : RayRectangle := box_000101.half false true

private def pw171 := cornerPower qLo qHi (11816021/33554432:ℚ) (1912363109219,1912363109244) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (13349803/33554432:ℚ) (2320486681551,2320486681577) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (28593237/33554432:ℚ) (7760083530109,7760083530125) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (36981845/33554432:ℚ) (11666665003871,11666665003886) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw150,pw61,![pw171,pw172,pw173,pw174]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw158.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw175 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_0001011 : Fin 3 → ℚ := ![(18170027/16777216:ℚ), (680331/2097152:ℚ), (64291/262144:ℚ)]

private def mixed_0001011 : ℚ := (39321/65536:ℚ)

private def form_0001011 : CornerBilinear := cornerBilinearOf 0 shift_0001011 mixed_0001011

private theorem check_0001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011) (cross:=mixed_0001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011) (ps:=profiles) box_0001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt34 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw149,pw18,pw175] (by decide +kernel) (gx:=gap16Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 false check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def pw176 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (14261343/33554432:ℚ) (2576585925537,2576585925564) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (19293089/33554432:ℚ) (4159654278058,4159654278085) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (47815775/33554432:ℚ) (17530770503661,17530770503731) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw176,pw0,![pw177,pw178,pw177,pw179]⟩

private def pw180 := cornerPower qLo qHi (3382367/16777216:ℚ) (790059683175,790059683191) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (5006241/16777216:ℚ) (1470837817963,1470837817985) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (11770975/16777216:ℚ) (5702462651270,5702462651295) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (20159583/16777216:ℚ) (13378863474683,13378863474713) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw176,pw61,![pw180,pw181,pw182,pw183]⟩

private def gap17Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw70.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw184 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_00011 : Fin 3 → ℚ := ![(16045341/16777216:ℚ), (-914833/2097152:ℚ), (891999/8388608:ℚ)]

private def mixed_00011 : ℚ := (-972683/2097152:ℚ)

private def form_00011 : CornerBilinear := cornerBilinearOf 0 shift_00011 mixed_00011

private theorem check_00011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011) (cross:=mixed_00011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011) (ps:=profiles) box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw119,pw16,pw184] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def box_001000 : RayRectangle := box_00100.half false false

private def pw185 := cornerPower qLo qHi (8474181/16777216:ℚ) (3387388426729,3387388426757) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (12497339/16777216:ℚ) (6270173797371,6270173797394) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (21057093/16777216:ℚ) (14335133860058,14335133860096) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw0,pw150,![pw185,pw186,pw187,pw185]⟩

private def pw188 := cornerPower qLo qHi (13328887/33554432:ℚ) (2314726943348,2314726943374) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (20225545/33554432:ℚ) (4482770809937,4482770809964) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (38494711/33554432:ℚ) (12432110757187,12432110757208) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (21717495/33554432:ℚ) (5018072473233,5018072473259) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw29,pw150,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_001000 : Fin 3 → ℚ := ![(13493109/16777216:ℚ), (324387/4194304:ℚ), (-1560265/4194304:ℚ)]

private def mixed_001000 : ℚ := (-125221/524288:ℚ)

private def form_001000 : CornerBilinear := cornerBilinearOf 0 shift_001000 mixed_001000

private theorem check_001000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000) (cross:=mixed_001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000) (ps:=profiles) box_001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt40 pt19 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw16,pw192,pw56] (by decide +kernel) (gx:=gap7Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_001001 : RayRectangle := box_00100.half false true

private def box_0010010 : RayRectangle := box_001001.half true false

private def box_00100100 : RayRectangle := box_0010010.half false false

private def pw193 := cornerPower qLo qHi (8137333/16777216:ℚ) (3176470741072,3176470741099) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (10737035/16777216:ℚ) (4929217233445,4929217233471) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (18623093/16777216:ℚ) (11799113726666,11799113726683) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (12331637/16777216:ℚ) (6138918093794,6138918093817) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw29,pw160,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (14362977/33554432:ℚ) (2605749826751,2605749826777) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (19191455/33554432:ℚ) (4124977133461,4124977133488) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (35334497/33554432:ℚ) (10853776081793,10853776081802) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (26945889/33554432:ℚ) (7063511107613,7063511107632) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw72,pw160,![pw197,pw198,pw199,pw200]⟩

private def shift_00100100 : Fin 3 → ℚ := ![(5987829/8388608:ℚ), (-96705/524288:ℚ), (-552439/1048576:ℚ)]

private def mixed_00100100 : ℚ := (-190761/262144:ℚ)

private def form_00100100 : CornerBilinear := cornerBilinearOf 0 shift_00100100 mixed_00100100

private theorem check_00100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100100) (cross:=mixed_00100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100100) (ps:=profiles) box_00100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt42 pt27 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw119,pw81,pw16] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00100101 : RayRectangle := box_0010010.half false true

private def box_001001010 : RayRectangle := box_00100101.half true false

private def pw201 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1922239/4194304:ℚ) (2903564394146,2903564394173) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (2534209/4194304:ℚ) (4499689087014,4499689087042) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (4281535/4194304:ℚ) (10331631820713,10331631820718) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (3495103/4194304:ℚ) (7489814947170,7489814947188) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw72,pw201,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (14588555/33554432:ℚ) (2670911179067,2670911179094) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (16868725/33554432:ℚ) (3362195797490,3362195797518) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (33462923/33554432:ℚ) (9956809699512,9956809699515) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (31365771/33554432:ℚ) (8986078922948,8986078922958) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw61,pw201,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw210.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw210 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001010 : Fin 3 → ℚ := ![(16393323/16777216:ℚ), (671397/2097152:ℚ), (-159821/262144:ℚ)]

private def mixed_001001010 : ℚ := (-45457/65536:ℚ)

private def form_001001010 : CornerBilinear := cornerBilinearOf 0 shift_001001010 mixed_001001010

private theorem check_001001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001010) (cross:=mixed_001001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001010) (ps:=profiles) box_001001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt44 pt32 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw138,pw22,pw21] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001001011 : RayRectangle := box_00100101.half true true

private def pw211 := cornerPower qLo qHi (12439685/33554432:ℚ) (2074796248964,2074796248989) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (16920443/33554432:ℚ) (3378548538472,3378548538499) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33411205/33554432:ℚ) (9932430432636,9932430432640) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (29216901/33554432:ℚ) (8030060220475,8030060220490) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw61,pw160,![pw211,pw212,pw213,pw214]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw169.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw215 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_001001011 : Fin 3 → ℚ := ![(-18583927/16777216:ℚ), (-3314875/1048576:ℚ), (-2818017/524288:ℚ)]

private def mixed_001001011 : ℚ := (-1133935/131072:ℚ)

private def form_001001011 : CornerBilinear := cornerBilinearOf 0 shift_001001011 mixed_001001011

private theorem check_001001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001011) (cross:=mixed_001001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001011) (ps:=profiles) box_001001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt43 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw80,pw20,pw18] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_00100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100101 :=
  adaptiveCornerCheck_split box_00100101 true check_001001010 check_001001011

private theorem check_0010010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010010 :=
  adaptiveCornerCheck_split box_0010010 false check_00100100 check_00100101

private def box_0010011 : RayRectangle := box_001001.half true true

private def pw216 := cornerPower qLo qHi (10432391/33554432:ℚ) (1569798316935,1569798316957) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (14733433/33554432:ℚ) (2713073694092,2713073694119) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (35598215/33554432:ℚ) (10982448876675,10982448876685) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (27209607/33554432:ℚ) (7173393118808,7173393118827) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw61,pw150,![pw216,pw217,pw218,pw219]⟩

private def shift_0010011 : Fin 3 → ℚ := ![(21155967/16777216:ℚ), (1587389/2097152:ℚ), (491707/524288:ℚ)]

private def mixed_0010011 : ℚ := (938485/524288:ℚ)

private def form_0010011 : CornerBilinear := cornerBilinearOf 0 shift_0010011 mixed_0010011

private theorem check_0010011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010011) (cross:=mixed_0010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010011) (ps:=profiles) box_0010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw138,pw93,pw16] (by decide +kernel) (gx:=gap6Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_001001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_split box_001001 true check_0010010 check_0010011

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 false check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half true true

private def pw220 := cornerPower qLo qHi (13156005/33554432:ℚ) (2267322288659,2267322288684) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (20398427/33554432:ℚ) (4543654111498,4543654111525) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (46710437/33554432:ℚ) (16892818429650,16892818429712) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw176,![pw220,pw221,pw222,pw220]⟩

private def pw223 := cornerPower qLo qHi (3010357/16777216:ℚ) (656835286967,656835286982) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (5378251/16777216:ℚ) (1647796526982,1647796527005) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (19787573/16777216:ℚ) (12989679552474,12989679552500) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (11398965/16777216:ℚ) (5419471669616,5419471669641) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw61,pw176,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(15662639/16777216:ℚ), (1253317/8388608:ℚ), (-836693/4194304:ℚ)]

private def mixed_00101 : ℚ := (-77415/262144:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw37,pw228,pw56] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def box_0011000 : RayRectangle := box_001100.half true false

private def box_00110000 : RayRectangle := box_0011000.half false false

private def box_001100000 : RayRectangle := box_00110000.half true false

private def pw229 := cornerPower qLo qHi (3209391/8388608:ℚ) (2180956605353,2180956605378) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (3606353/8388608:ℚ) (2623725569307,2623725569334) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (7927983/8388608:ℚ) (9143770634240,9143770634248) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (8452271/8388608:ℚ) (10120553027470,10120553027474) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw160,pw201,![pw229,pw230,pw231,pw232]⟩

private def shift_001100000 : Fin 3 → ℚ := ![(23486499/16777216:ℚ), (2444691/2097152:ℚ), (230883/262144:ℚ)]

private def mixed_001100000 : ℚ := (149895/65536:ℚ)

private def form_001100000 : CornerBilinear := cornerBilinearOf 0 shift_001100000 mixed_001100000

private theorem check_001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100000) (cross:=mixed_001100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100000) (ps:=profiles) box_001100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt45 pt36 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw227,pw21,pw20] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private def box_001100001 : RayRectangle := box_00110000.half true true

private def box_0011000010 : RayRectangle := box_001100001.half false false

private def pw233 := cornerPower qLo qHi (1732697/4194304:ℚ) (2463053281604,2463053281630) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1937319/4194304:ℚ) (2939750236844,2939750236871) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (4091993/4194304:ℚ) (9616150273632,9616150273637) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw201,pw201,![pw233,pw234,pw235,pw235]⟩

private def pw236 := cornerPower qLo qHi (1561841/4194304:ℚ) (2089365878274,2089365878299) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (1846031/4194304:ℚ) (2723241868384,2723241868411) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4183281/4194304:ℚ) (9958377820599,9958377820602) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3921137/4194304:ℚ) (8987588788815,8987588788825) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw201,pw160,![pw236,pw237,pw238,pw239]⟩

private def shift_0011000010 : Fin 3 → ℚ := ![(54301081/16777216:ℚ), (5795751/1048576:ℚ), (2577941/524288:ℚ)]

private def mixed_0011000010 : ℚ := (391011/32768:ℚ)

private def form_0011000010 : CornerBilinear := cornerBilinearOf 0 shift_0011000010 mixed_0011000010

private theorem check_0011000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000010) (cross:=mixed_0011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000010) (ps:=profiles) box_0011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw227,pw21,pw21] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_0011000011 : RayRectangle := box_001100001.half false true

private def pw240 := cornerPower qLo qHi (5907255/16777216:ℚ) (1911975524796,1911975524820) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (6675657/16777216:ℚ) (2320902977376,2320902977402) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (16393015/16777216:ℚ) (9639479802785,9639479802790) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw240,pw241,pw242,pw242]⟩

private def shift_0011000011 : Fin 3 → ℚ := ![(15374339/8388608:ℚ), (1215561/524288:ℚ), (1044143/524288:ℚ)]

private def mixed_0011000011 : ℚ := (171897/32768:ℚ)

private def form_0011000011 : CornerBilinear := cornerBilinearOf 0 shift_0011000011 mixed_0011000011

private theorem check_0011000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011000011) (cross:=mixed_0011000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011000011) (ps:=profiles) box_0011000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw215,pw21,pw22] (by decide +kernel) (gx:=gap20Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100001 :=
  adaptiveCornerCheck_split box_001100001 false check_0011000010 check_0011000011

private theorem check_00110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110000 :=
  adaptiveCornerCheck_split box_00110000 true check_001100000 check_001100001

private def box_00110001 : RayRectangle := box_0011000.half false true

private def pw243 := cornerPower qLo qHi (9773065/33554432:ℚ) (1415485121246,1415485121268) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (11198455/33554432:ℚ) (1756385716767,1756385716790) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (30744585/33554432:ℚ) (8705648595749,8705648595760) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (34938889/33554432:ℚ) (10661803463360,10661803463367) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw150,pw160,![pw243,pw244,pw245,pw246]⟩

private def shift_00110001 : Fin 3 → ℚ := ![(16365595/16777216:ℚ), (69243/2097152:ℚ), (15805/524288:ℚ)]

private def mixed_00110001 : ℚ := (141/8192:ℚ)

private def form_00110001 : CornerBilinear := cornerBilinearOf 0 shift_00110001 mixed_00110001

private theorem check_00110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110001) (cross:=mixed_00110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110001) (ps:=profiles) box_00110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt53 pt37 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw215,pw21,pw81] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_0011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011000 :=
  adaptiveCornerCheck_split box_0011000 false check_00110000 check_00110001

private def box_0011001 : RayRectangle := box_001100.half true true

private def box_00110010 : RayRectangle := box_0011001.half false false

private def box_001100100 : RayRectangle := box_00110010.half true false

private def pw247 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (5716703/16777216:ℚ) (1815149172531,1815149172555) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (7914785/16777216:ℚ) (3039885379793,3039885379821) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (17251039/16777216:ℚ) (10451309134177,10451309134183) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (14105311/16777216:ℚ) (7596146217127,7596146217144) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw61,pw247,![pw248,pw249,pw250,pw251]⟩

private def pw252 := cornerPower qLo qHi (1300183/4194304:ℚ) (1562428784930,1562428784952) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (1583401/4194304:ℚ) (2135263695366,2135263695391) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (4183767/4194304:ℚ) (9960211576729,9960211576733) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3921623/4194304:ℚ) (8989354428906,8989354428916) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw160,pw247,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw256.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw256 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001100100 : Fin 3 → ℚ := ![(10916119/16777216:ℚ), (-968625/2097152:ℚ), (-1584771/1048576:ℚ)]

private def mixed_001100100 : ℚ := (-406767/131072:ℚ)

private def form_001100100 : CornerBilinear := cornerBilinearOf 0 shift_001100100 mixed_001100100

private theorem check_001100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100100) (cross:=mixed_001100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100100) (ps:=profiles) box_001100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw227,pw22,pw21] (by decide +kernel) (gx:=gap15Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_001100101 : RayRectangle := box_00110010.half true true

private def pw257 := cornerPower qLo qHi (8529709/33554432:ℚ) (1140878662570,1140878662590) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (12441811/33554432:ℚ) (2075358292594,2075358292619) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (33695533/33554432:ℚ) (10066731778963,10066731778967) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (29501229/33554432:ℚ) (8154270061427,8154270061441) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw160,pw150,![pw257,pw258,pw259,pw260]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw158.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw261 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_001100101 : Fin 3 → ℚ := ![(1662979/16777216:ℚ), (-1644245/1048576:ℚ), (-3435399/1048576:ℚ)]

private def mixed_001100101 : ℚ := (-217685/32768:ℚ)

private def form_001100101 : CornerBilinear := cornerBilinearOf 0 shift_001100101 mixed_001100101

private theorem check_001100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100101) (cross:=mixed_001100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100101) (ps:=profiles) box_001100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt47 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw70,pw20,pw18] (by decide +kernel) (gx:=gap15Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110010 :=
  adaptiveCornerCheck_split box_00110010 true check_001100100 check_001100101

private def box_00110011 : RayRectangle := box_0011001.half false true

private def box_001100110 : RayRectangle := box_00110011.half true false

private def box_0011001100 : RayRectangle := box_001100110.half false false

private def pw262 := cornerPower qLo qHi (1349119/4194304:ℚ) (1656655412038,1656655412061) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (1534465/4194304:ℚ) (2031618933537,2031618933562) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (3970559/4194304:ℚ) (9167793346154,9167793346162) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (4232703/4194304:ℚ) (10145491922620,10145491922624) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw247,pw160,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (9772717/33554432:ℚ) (1415405235695,1415405235717) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (11198803/33554432:ℚ) (1756472226300,1756472226324) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (32841389/33554432:ℚ) (9665289705542,9665289705547) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw247,pw247,![pw266,pw267,pw268,pw268]⟩

private def pw269 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0011001100 : Fin 3 → ℚ := ![(14062649/8388608:ℚ), (595971/262144:ℚ), (498099/262144:ℚ)]

private def mixed_0011001100 : ℚ := (392811/65536:ℚ)

private def form_0011001100 : CornerBilinear := cornerBilinearOf 0 shift_0011001100 mixed_0011001100

private theorem check_0011001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001100) (cross:=mixed_0011001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001100) (ps:=profiles) box_0011001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw269,pw21,pw22] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_0011001101 : RayRectangle := box_001100110.half false true

private def pw270 := cornerPower qLo qHi (8754407/33554432:ℚ) (1188879055282,1188879055302) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (10119961/33554432:ℚ) (1495940783482,1495940783505) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (31823079/33554432:ℚ) (9194617491752,9194617491760) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (33920231/33554432:ℚ) (10173337328307,10173337328311) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw150,pw247,![pw270,pw271,pw272,pw273]⟩

private def shift_0011001101 : Fin 3 → ℚ := ![(16396633/16777216:ℚ), (38151/1048576:ℚ), (18113/524288:ℚ)]

private def mixed_0011001101 : ℚ := (1577/65536:ℚ)

private def form_0011001101 : CornerBilinear := cornerBilinearOf 0 shift_0011001101 mixed_0011001101

private theorem check_0011001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001101) (cross:=mixed_0011001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001101) (ps:=profiles) box_0011001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt59 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw169,pw21,pw20] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_001100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100110 :=
  adaptiveCornerCheck_split box_001100110 false check_0011001100 check_0011001101

private def box_001100111 : RayRectangle := box_00110011.half true true

private def box_0011001110 : RayRectangle := box_001100111.half false false

private def pw274 := cornerPower qLo qHi (8308881/33554432:ℚ) (1094420145037,1094420145056) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (10565487/33554432:ℚ) (1601659265352,1601659265375) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (33474705/33554432:ℚ) (9962366682430,9962366682433) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (31377553/33554432:ℚ) (8991429492084,8991429492093) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw247,pw150,![pw274,pw275,pw276,pw277]⟩

private def shift_0011001110 : Fin 3 → ℚ := ![(26284993/16777216:ℚ), (76857/32768:ℚ), (1624335/1048576:ℚ)]

private def mixed_0011001110 : ℚ := (407919/65536:ℚ)

private def form_0011001110 : CornerBilinear := cornerBilinearOf 0 shift_0011001110 mixed_0011001110

private theorem check_0011001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011001110) (cross:=mixed_0011001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011001110) (ps:=profiles) box_0011001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt59 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw269,pw22,pw21] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0011001111 : RayRectangle := box_001100111.half false true

private def box_00110011110 : RayRectangle := box_0011001111.half true false

private def pw278 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (1157913/4194304:ℚ) (1300263469837,1300263469858) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (1332455/4194304:ℚ) (1624340299562,1624340299585) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (4172569/4194304:ℚ) (9917991376585,9917991376588) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (4041497/4194304:ℚ) (9428750394583,9428750394589) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw247,pw278,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (2061475/8388608:ℚ) (1081301010975,1081301010994) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (2394973/8388608:ℚ) (1371397671325,1371397671346) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (8090787/8388608:ℚ) (9443162518329,9443162518335) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (8352931/8388608:ℚ) (9932674973654,9932674973658) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw150,pw278,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw288 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-9/32:ℚ) pw288.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-9/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110011110 : Fin 3 → ℚ := ![(16409553/16777216:ℚ), (19663/524288:ℚ), (19405/524288:ℚ)]

private def mixed_00110011110 : ℚ := (453/16384:ℚ)

private def form_00110011110 : CornerBilinear := cornerBilinearOf 0 shift_00110011110 mixed_00110011110

private theorem check_00110011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110011110) (cross:=mixed_00110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110011110) (ps:=profiles) box_00110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw261,pw21,pw22] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_00110011111 : RayRectangle := box_0011001111.half true true

private def pw289 := cornerPower qLo qHi (3869001/16777216:ℚ) (977658141073,977658141091) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (4519607/16777216:ℚ) (1250762613654,1250762613675) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (16451913/16777216:ℚ) (9694430121036,9694430121041) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw289,pw290,pw291,pw291]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (-9/32:ℚ) (-1/4:ℚ) pw158.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-9/32:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110011111 : Fin 3 → ℚ := ![(16228659/8388608:ℚ), (4049897/1048576:ℚ), (901245/262144:ℚ)]

private def mixed_00110011111 : ℚ := (446525/32768:ℚ)

private def form_00110011111 : CornerBilinear := cornerBilinearOf 0 shift_00110011111 mixed_00110011111

private theorem check_00110011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110011111) (cross:=mixed_00110011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110011111) (ps:=profiles) box_00110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw261,pw21,pw21] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0011001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001111 :=
  adaptiveCornerCheck_split box_0011001111 true check_00110011110 check_00110011111

private theorem check_001100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100111 :=
  adaptiveCornerCheck_split box_001100111 false check_0011001110 check_0011001111

private theorem check_00110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110011 :=
  adaptiveCornerCheck_split box_00110011 true check_001100110 check_001100111

private theorem check_0011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011001 :=
  adaptiveCornerCheck_split box_0011001 false check_00110010 check_00110011

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_split box_001100 true check_0011000 check_0011001

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half false false

private def box_00110100 : RayRectangle := box_0011010.half true false

private def pw292 := cornerPower qLo qHi (9711501/33554432:ℚ) (1401378638520,1401378638541) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (11260019/33554432:ℚ) (1771714399414,1771714399437) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (26488717/33554432:ℚ) (6874511395900,6874511395921) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (39071629/33554432:ℚ) (12728711684691,12728711684714) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (7739275/33554432:ℚ) (977913074318,977913074337) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (9037941/33554432:ℚ) (1250483440451,1250483440472) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (28710795/33554432:ℚ) (7810712126080,7810712126096) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (37099403/33554432:ℚ) (11725499596448,11725499596464) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw69,pw160,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap25Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw300.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00110100 : Fin 3 → ℚ := ![(16778213/16777216:ℚ), (8611/65536:ℚ), (24457/262144:ℚ)]

private def mixed_00110100 : ℚ := (35365/131072:ℚ)

private def form_00110100 : CornerBilinear := cornerBilinearOf 0 shift_00110100 mixed_00110100

private theorem check_00110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110100) (cross:=mixed_00110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110100) (ps:=profiles) box_00110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt54 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw269,pw18,pw170] (by decide +kernel) (gx:=gap25Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_00110101 : RayRectangle := box_0011010.half true true

private def pw301 := cornerPower qLo qHi (5713747/33554432:ℚ) (604553928006,604553928020) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (6869165/33554432:ℚ) (809477927867,809477927884) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (30879571/33554432:ℚ) (8766307871979,8766307871989) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (35073875/33554432:ℚ) (10727164587729,10727164587737) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw69,pw150,![pw301,pw302,pw303,pw304]⟩

private def shift_00110101 : Fin 3 → ℚ := ![(8217361/8388608:ℚ), (91967/2097152:ℚ), (81159/2097152:ℚ)]

private def mixed_00110101 : ℚ := (9535/262144:ℚ)

private def form_00110101 : CornerBilinear := cornerBilinearOf 0 shift_00110101 mixed_00110101

private theorem check_00110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110101) (cross:=mixed_00110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110101) (ps:=profiles) box_00110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt64 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw261,pw21,pw81] (by decide +kernel) (gx:=gap25Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011010 :=
  adaptiveCornerCheck_split box_0011010 true check_00110100 check_00110101

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw305 := cornerPower qLo qHi (3678147/33554432:ℚ) (300776929074,300776929084) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (4710461/33554432:ℚ) (445167966413,445167966426) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (28843971/33554432:ℚ) (7868213575984,7868213576000) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (37232579/33554432:ℚ) (11792282439438,11792282439454) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw176,pw150,![pw305,pw306,pw307,pw308]⟩

private def gap26Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap26 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011011 : Fin 3 → ℚ := ![(2171097/2097152:ℚ), (972719/2097152:ℚ), (1107717/4194304:ℚ)]

private def mixed_0011011 : ℚ := (911167/524288:ℚ)

private def form_0011011 : CornerBilinear := cornerBilinearOf 0 shift_0011011 mixed_0011011

private theorem check_0011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011011) (cross:=mixed_0011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011011) (ps:=profiles) box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt39 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw261,pw18,pw175] (by decide +kernel) (gx:=gap26Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def box_00111000 : RayRectangle := box_0011100.half false false

private def pw309 := cornerPower qLo qHi (7908551/33554432:ℚ) (1012030441064,1012030441082) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (13062969/33554432:ℚ) (2241961709878,2241961709903) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (37268679/33554432:ℚ) (11810409361663,11810409361679) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (24685767/33554432:ℚ) (6147794216581,6147794216604) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw61,pw69,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower qLo qHi (820535/4194304:ℚ) (753276713761,753276713777) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1276617/4194304:ℚ) (1517782396058,1517782396080) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (4490551/4194304:ℚ) (11142377245762,11142377245773) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (3441975/4194304:ℚ) (7310170282322,7310170282340) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw160,pw69,![pw313,pw314,pw315,pw316]⟩

private def shift_00111000 : Fin 3 → ℚ := ![(19018487/16777216:ℚ), (327823/524288:ℚ), (451739/524288:ℚ)]

private def mixed_00111000 : ℚ := (558411/262144:ℚ)

private def form_00111000 : CornerBilinear := cornerBilinearOf 0 shift_00111000 mixed_00111000

private theorem check_00111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111000) (cross:=mixed_00111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111000) (ps:=profiles) box_00111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt69 pt57 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw215,pw81,pw38] (by decide +kernel) (gx:=gap15Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_00111001 : RayRectangle := box_0011100.half false true

private def box_001110010 : RayRectangle := box_00111001.half true false

private def pw317 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (7542875/33554432:ℚ) (938872746866,938872746884) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (11331493/33554432:ℚ) (1789572139935,1789572139958) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (34805851/33554432:ℚ) (10597529943263,10597529943270) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (28514395/33554432:ℚ) (7726196838352,7726196838369) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw160,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (1554291/8388608:ℚ) (691126761882,691126761898) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2115725/8388608:ℚ) (1126748014760,1126748014780) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (8370035/8388608:ℚ) (9964930487056,9964930487059) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (7845747/8388608:ℚ) (8993898089170,8993898089180) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw150,pw317,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw326.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001110010 : Fin 3 → ℚ := ![(3144105/4194304:ℚ), (-830571/2097152:ℚ), (-770135/524288:ℚ)]

private def mixed_001110010 : ℚ := (-133501/32768:ℚ)

private def form_001110010 : CornerBilinear := cornerBilinearOf 0 shift_001110010 mixed_001110010

private theorem check_001110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110010) (cross:=mixed_001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110010) (ps:=profiles) box_001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt71 pt64 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw169,pw20,pw21] (by decide +kernel) (gx:=gap16Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_001110011 : RayRectangle := box_00111001.half true true

private def pw327 := cornerPower qLo qHi (1175857/8388608:ℚ) (444114961571,444114961583) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (1969871/8388608:ℚ) (1006141346737,1006141346756) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8515889/8388608:ℚ) (10241552607161,10241552607166) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (7467313/8388608:ℚ) (8316084745305,8316084745319) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw150,pw69,![pw327,pw328,pw329,pw330]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw300.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001110011 : Fin 3 → ℚ := ![(1573863/2097152:ℚ), (-416991/1048576:ℚ), (-767721/524288:ℚ)]

private def mixed_001110011 : ℚ := (-535141/131072:ℚ)

private def form_001110011 : CornerBilinear := cornerBilinearOf 0 shift_001110011 mixed_001110011

private theorem check_001110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001110011) (cross:=mixed_001110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001110011) (ps:=profiles) box_001110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt70 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw261,pw39,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_00111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111001 :=
  adaptiveCornerCheck_split box_00111001 true check_001110010 check_001110011

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_split box_0011100 false check_00111000 check_00111001

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw331 := cornerPower qLo qHi (1296269/16777216:ℚ) (172775617650,172775617657) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2898035/16777216:ℚ) (618417555923,618417555937) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (18073485/16777216:ℚ) (11251985637355,11251985637367) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (13879181/16777216:ℚ) (7404039701222,7404039701240) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw150,pw176,![pw331,pw332,pw333,pw334]⟩

private def shift_0011101 : Fin 3 → ℚ := ![(7970789/8388608:ℚ), (47883/262144:ℚ), (-236791/2097152:ℚ)]

private def mixed_0011101 : ℚ := (-223053/524288:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt49 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw269,pw170,pw38] (by decide +kernel) (gx:=gap14Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def box_001111000 : RayRectangle := box_00111100.half true false

private def box_0011110000 : RayRectangle := box_001111000.half false false

private def box_00111100000 : RayRectangle := box_0011110000.half true false

private def pw335 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (7230767/33554432:ℚ) (878048771746,878048771764) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (8497873/33554432:ℚ) (1134136982646,1134136982666) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (33445167/33554432:ℚ) (9948437240121,9948437240125) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (32396591/33554432:ℚ) (9458633652334,9458633652340) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw150,pw335,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (6724259/33554432:ℚ) (782580507759,782580507775) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (7955805/33554432:ℚ) (1021631340182,1021631340201) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (31890083/33554432:ℚ) (9225320326852,9225320326860) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (33987235/33554432:ℚ) (10205206820104,10205206820109) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw317,pw150,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (6218409/33554432:ℚ) (691346132857,691346132872) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7413079/33554432:ℚ) (913395437543,913395437561) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (32432809/33554432:ℚ) (9475399075082,9475399075089) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (33481385/33554432:ℚ) (9965517814202,9965517814206) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw317,pw335,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw348.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw348 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111100000 : Fin 3 → ℚ := ![(8223343/8388608:ℚ), (45913/1048576:ℚ), (22593/524288:ℚ)]

private def mixed_00111100000 : ℚ := (1385/32768:ℚ)

private def form_00111100000 : CornerBilinear := cornerBilinearOf 0 shift_00111100000 mixed_00111100000

private theorem check_00111100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100000) (cross:=mixed_00111100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100000) (ps:=profiles) box_00111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw288,pw21,pw22] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_00111100001 : RayRectangle := box_0011110000.half true true

private def pw349 := cornerPower qLo qHi (2856733/16777216:ℚ) (604506804987,604506805001) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (3434723/16777216:ℚ) (809530412428,809530412445) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (16488221/16777216:ℚ) (9728361956454,9728361956459) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw317,pw317,![pw349,pw350,pw351,pw351]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (-7/32:ℚ) (-3/16:ℚ) pw326.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-7/32:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111100001 : Fin 3 → ℚ := ![(13552905/8388608:ℚ), (1798419/524288:ℚ), (1545325/524288:ℚ)]

private def mixed_00111100001 : ℚ := (127165/8192:ℚ)

private def form_00111100001 : CornerBilinear := cornerBilinearOf 0 shift_00111100001 mixed_00111100001

private theorem check_00111100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100001) (cross:=mixed_00111100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100001) (ps:=profiles) box_00111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt72 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw288,pw21,pw21] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_0011110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110000 :=
  adaptiveCornerCheck_split box_0011110000 true check_00111100000 check_00111100001

private def box_0011110001 : RayRectangle := box_001111000.half false true

private def pw352 := cornerPower qLo qHi (4706787/33554432:ℚ) (444617767737,444617767750) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (5778973/33554432:ℚ) (615528791748,615528791763) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (31969763/33554432:ℚ) (9261880755107,9261880755115) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (34066915/33554432:ℚ) (10243153334409,10243153334413) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw69,pw317,![pw352,pw353,pw354,pw355]⟩

private def shift_0011110001 : Fin 3 → ℚ := ![(16472763/16777216:ℚ), (13349/262144:ℚ), (24641/524288:ℚ)]

private def mixed_0011110001 : ℚ := (3833/65536:ℚ)

private def form_0011110001 : CornerBilinear := cornerBilinearOf 0 shift_0011110001 mixed_0011110001

private theorem check_0011110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110001) (cross:=mixed_0011110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110001) (ps:=profiles) box_0011110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt67 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw158,pw21,pw20] (by decide +kernel) (gx:=gap28Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_001111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111000 :=
  adaptiveCornerCheck_split box_001111000 false check_0011110000 check_0011110001

private def box_001111001 : RayRectangle := box_00111100.half true true

private def box_0011110010 : RayRectangle := box_001111001.half false false

private def pw356 := cornerPower qLo qHi (4126637/33554432:ℚ) (360944672769,360944672780) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (6359123/33554432:ℚ) (716305212735,716305212750) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (33486765/33554432:ℚ) (9968055969156,9968055969159) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (31389613/33554432:ℚ) (8996907526881,8996907526890) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw317,pw69,![pw356,pw357,pw358,pw359]⟩

private def shift_0011110010 : Fin 3 → ℚ := ![(972579/1048576:ℚ), (325599/1048576:ℚ), (-189383/262144:ℚ)]

private def mixed_0011110010 : ℚ := (-73093/65536:ℚ)

private def form_0011110010 : CornerBilinear := cornerBilinearOf 0 shift_0011110010 mixed_0011110010

private theorem check_0011110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011110010) (cross:=mixed_0011110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011110010) (ps:=profiles) box_0011110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw288,pw22,pw21] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_0011110011 : RayRectangle := box_001111001.half false true

private def box_00111100110 : RayRectangle := box_0011110011.half true false

private def pw360 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (2595341/16777216:ℚ) (519215354032,519215354045) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3171827/16777216:ℚ) (713545442596,713545442612) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (16751117/16777216:ℚ) (9975355201267,9975355201270) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (16226829/16777216:ℚ) (9485055109536,9485055109542) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw317,pw360,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (4205253/33554432:ℚ) (371903931593,371903931604) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (5231931/33554432:ℚ) (525770202598,525770202611) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (32516805/33554432:ℚ) (9514323236956,9514323236962) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (33565381/33554432:ℚ) (10005172315405,10005172315408) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw69,pw360,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw369.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw369 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111100110 : Fin 3 → ℚ := ![(16716441/16777216:ℚ), (169397/1048576:ℚ), (32627/262144:ℚ)]

private def mixed_00111100110 : ℚ := (10625/16384:ℚ)

private def form_00111100110 : CornerBilinear := cornerBilinearOf 0 shift_00111100110 mixed_00111100110

private theorem check_00111100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100110) (cross:=mixed_00111100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100110) (ps:=profiles) box_00111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw348,pw21,pw22] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_00111100111 : RayRectangle := box_0011110011.half true true

private def box_001111001110 : RayRectangle := box_00111100111.half false false

private def pw370 := cornerPower qLo qHi (2353361/16777216:ℚ) (444608035944,444608035957) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (2889519/16777216:ℚ) (615539764903,615539764917) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (16509137/16777216:ℚ) (9747928973411,9747928973416) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw360,pw360,![pw370,pw371,pw372,pw372]⟩

private def pw373 := cornerPower qLo qHi (2071831/16777216:ℚ) (363307728243,363307728254) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2646761/16777216:ℚ) (535613952135,535613952148) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (16751895/16777216:ℚ) (9976089527570,9976089527574) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (16227607/16777216:ℚ) (9485775903063,9485775903069) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw360,pw69,![pw373,pw374,pw375,pw376]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (-5/32:ℚ) (-1/8:ℚ) pw300.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-5/32:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111001110 : Fin 3 → ℚ := ![(28773463/16777216:ℚ), (2545253/524288:ℚ), (2466153/524288:ℚ)]

private def mixed_001111001110 : ℚ := (500985/16384:ℚ)

private def form_001111001110 : CornerBilinear := cornerBilinearOf 0 shift_001111001110 mixed_001111001110

private theorem check_001111001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111001110) (cross:=mixed_001111001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111001110) (ps:=profiles) box_001111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw348,pw21,pw21] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_001111001111 : RayRectangle := box_00111100111.half false true

private def pw377 := cornerPower qLo qHi (3705315/33554432:ℚ) (304305739810,304305739820) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (4683293/33554432:ℚ) (441105373267,441105373279) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (33065443/33554432:ℚ) (9770009785276,9770009785280) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw377,pw378,pw379,pw379]⟩

private def shift_001111001111 : Fin 3 → ℚ := ![(17739343/16777216:ℚ), (338429/524288:ℚ), (138419/262144:ℚ)]

private def mixed_001111001111 : ℚ := (31561/8192:ℚ)

private def form_001111001111 : CornerBilinear := cornerBilinearOf 0 shift_001111001111 mixed_001111001111

private theorem check_001111001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111001111) (cross:=mixed_001111001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111001111) (ps:=profiles) box_001111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw326,pw21,pw22] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_00111100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100111 :=
  adaptiveCornerCheck_split box_00111100111 false check_001111001110 check_001111001111

private theorem check_0011110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110011 :=
  adaptiveCornerCheck_split box_0011110011 true check_00111100110 check_00111100111

private theorem check_001111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111001 :=
  adaptiveCornerCheck_split box_001111001 false check_0011110010 check_0011110011

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_split box_00111100 true check_001111000 check_001111001

private def box_00111101 : RayRectangle := box_0011110.half false true

private def box_001111010 : RayRectangle := box_00111101.half false false

private def pw380 := cornerPower qLo qHi (1176827/8388608:ℚ) (444695774642,444695774654) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (1444613/8388608:ℚ) (615440840305,615440840320) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (7468283/8388608:ℚ) (8317796974021,8317796974034) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (9041147/8388608:ℚ) (11260679139587,11260679139599) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw150,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (1355819/16777216:ℚ) (185523809291,185523809299) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1789909/16777216:ℚ) (288132646743,288132646753) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (16035883/16777216:ℚ) (9308761728252,9308761728260) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (17084459/16777216:ℚ) (10291806691433,10291806691438) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw69,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw388.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111010 : Fin 3 → ℚ := ![(16512269/16777216:ℚ), (67661/1048576:ℚ), (28561/524288:ℚ)]

private def mixed_001111010 : ℚ := (6381/65536:ℚ)

private def form_001111010 : CornerBilinear := cornerBilinearOf 0 shift_001111010 mixed_001111010

private theorem check_001111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111010) (cross:=mixed_001111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111010) (ps:=profiles) box_001111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw348,pw21,pw39] (by decide +kernel) (gx:=gap33Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_001111011 : RayRectangle := box_00111101.half false true

private def pw389 := cornerPower qLo qHi (108151/2097152:ℚ) (91033928200,91033928206) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (153993/2097152:ℚ) (159385267701,159385267709) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (1943159/2097152:ℚ) (8861424727579,8861424727589) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (2205303/2097152:ℚ) (10829614081334,10829614081343) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw176,pw69,![pw389,pw390,pw391,pw392]⟩

private def gap34Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap34 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111011 : Fin 3 → ℚ := ![(16559901/16777216:ℚ), (115293/1048576:ℚ), (149421/2097152:ℚ)]

private def mixed_001111011 : ℚ := (47939/131072:ℚ)

private def form_001111011 : CornerBilinear := cornerBilinearOf 0 shift_001111011 mixed_001111011

private theorem check_001111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111011) (cross:=mixed_001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111011) (ps:=profiles) box_001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt87 pt68 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw326,pw19,pw81] (by decide +kernel) (gx:=gap34Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_split box_00111101 false check_001111010 check_001111011

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def box_0011111000 : RayRectangle := box_001111100.half false false

private def pw393 := cornerPower qLo qHi (3754325/33554432:ℚ) (310709905210,310709905220) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (6731435/33554432:ℚ) (783904610030,783904610046) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (35211605/33554432:ℚ) (10794006209334,10794006209343) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (28920149/33554432:ℚ) (7901174916678,7901174916694) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw150,pw15,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (712969/8388608:ℚ) (200959541469,200959541478) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1384183/8388608:ℚ) (575138666593,575138666607) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (8577289/8388608:ℚ) (10358836167045,10358836167051) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (7528713/8388608:ℚ) (8424723286337,8424723286350) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw317,pw15,![pw397,pw398,pw399,pw400]⟩

private def shift_0011111000 : Fin 3 → ℚ := ![(7335005/8388608:ℚ), (-179531/1048576:ℚ), (-1203159/1048576:ℚ)]

private def mixed_0011111000 : ℚ := (-162829/32768:ℚ)

private def form_0011111000 : CornerBilinear := cornerBilinearOf 0 shift_0011111000 mixed_0011111000

private theorem check_0011111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111000) (cross:=mixed_0011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111000) (ps:=profiles) box_0011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt89 pt80 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw158,pw20,pw18] (by decide +kernel) (gx:=gap27Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_0011111001 : RayRectangle := box_001111100.half false true

private def box_00111110010 : RayRectangle := box_0011111001.half true false

private def pw401 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (3316189/33554432:ℚ) (255233315857,255233315867) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (6120995/33554432:ℚ) (674259447395,674259447410) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (33724893/33554432:ℚ) (10080637767318,10080637767321) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (30579165/33554432:ℚ) (8631525249887,8631525249899) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw317,pw401,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (193559/2097152:ℚ) (229010075636,229010075645) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (265193/2097152:ℚ) (377221233149,377221233160) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2094103/2097152:ℚ) (9976966403493,9976966403496) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (2028567/2097152:ℚ) (9486636620014,9486636620020) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw69,pw401,![pw406,pw407,pw408,pw409]⟩

private def pw410 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw410.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw410 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111110010 : Fin 3 → ℚ := ![(18823019/16777216:ℚ), (717781/524288:ℚ), (320071/524288:ℚ)]

private def mixed_00111110010 : ℚ := (202077/32768:ℚ)

private def form_00111110010 : CornerBilinear := cornerBilinearOf 0 shift_00111110010 mixed_00111110010

private theorem check_00111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110010) (cross:=mixed_00111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110010) (ps:=profiles) box_00111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt91 pt85 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw348,pw22,pw21] (by decide +kernel) (gx:=gap28Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_00111110011 : RayRectangle := box_0011111001.half true true

private def pw411 := cornerPower qLo qHi (2038021/33554432:ℚ) (117985261368,117985261375) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (4253435/33554432:ℚ) (378680239122,378680239133) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (33495301/33554432:ℚ) (9972083538699,9972083538702) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (31398149/33554432:ℚ) (9000785593210,9000785593220) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw69,pw15,![pw411,pw412,pw413,pw414]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw388.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111110011 : Fin 3 → ℚ := ![(12691241/16777216:ℚ), (-954499/1048576:ℚ), (-1723855/524288:ℚ)]

private def mixed_00111110011 : ℚ := (-297305/16384:ℚ)

private def form_00111110011 : CornerBilinear := cornerBilinearOf 0 shift_00111110011 mixed_00111110011

private theorem check_00111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110011) (cross:=mixed_00111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110011) (ps:=profiles) box_00111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt90 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw326,pw22,pw19] (by decide +kernel) (gx:=gap28Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_0011111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111001 :=
  adaptiveCornerCheck_split box_0011111001 true check_00111110010 check_00111110011

private theorem check_001111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111100 :=
  adaptiveCornerCheck_split box_001111100 false check_0011111000 check_0011111001

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw415 := cornerPower qLo qHi (1098263/33554432:ℚ) (44285512892,44285512897) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (3096041/33554432:ℚ) (228904249987,228904249996) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (34652695/33554432:ℚ) (10523714749748,10523714749755) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (30458391/33554432:ℚ) (8577555287419,8577555287430) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw69,pw176,![pw415,pw416,pw417,pw418]⟩

private def shift_001111101 : Fin 3 → ℚ := ![(4095301/4194304:ℚ), (602877/2097152:ℚ), (330847/1048576:ℚ)]

private def mixed_001111101 : ℚ := (222029/131072:ℚ)

private def form_001111101 : CornerBilinear := cornerBilinearOf 0 shift_001111101 mixed_001111101

private theorem check_001111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111101) (cross:=mixed_001111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111101) (ps:=profiles) box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt74 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw348,pw39,pw18] (by decide +kernel) (gx:=gap25Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def box_00111111000 : RayRectangle := box_0011111100.half true false

private def box_001111110000 : RayRectangle := box_00111111000.half false false

private def pw419 := cornerPower qLo qHi (1603647/16777216:ℚ) (242077602672,242077602681) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (2066369/16777216:ℚ) (361790832011,361790832023) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (16283711/16777216:ℚ) (9537807831690,9537807831696) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (16807999/16777216:ℚ) (10029096649284,10029096649287) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw401,pw69,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (1355793/16777216:ℚ) (185518170476,185518170484) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1789935/16777216:ℚ) (288139280442,288139280451) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (16560145/16777216:ℚ) (9795708009913,9795708009918) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw401,pw401,![pw423,pw424,pw425,pw425]⟩

private def shift_001111110000 : Fin 3 → ℚ := ![(17859571/16777216:ℚ), (476919/524288:ℚ), (366569/524288:ℚ)]

private def mixed_001111110000 : ℚ := (112663/16384:ℚ)

private def form_001111110000 : CornerBilinear := cornerBilinearOf 0 shift_001111110000 mixed_001111110000

private theorem check_001111110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110000) (cross:=mixed_001111110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110000) (ps:=profiles) box_001111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw369,pw21,pw22] (by decide +kernel) (gx:=gap35Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_001111110001 : RayRectangle := box_00111111000.half false true

private def pw426 := cornerPower qLo qHi (2218907/33554432:ℚ) (135008505637,135008505644) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (3023973/33554432:ℚ) (220516759082,220516759091) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (32627611/33554432:ℚ) (9565761315295,9565761315300) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (33676187/33554432:ℚ) (10057572666310,10057572666314) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw15,pw401,![pw426,pw427,pw428,pw429]⟩

private def shift_001111110001 : Fin 3 → ℚ := ![(8275217/8388608:ℚ), (10135/131072:ℚ), (37511/524288:ℚ)]

private def mixed_001111110001 : ℚ := (2977/16384:ℚ)

private def form_001111110001 : CornerBilinear := cornerBilinearOf 0 shift_001111110001 mixed_001111110001

private theorem check_001111110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110001) (cross:=mixed_001111110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110001) (ps:=profiles) box_001111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt96 pt87 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw300,pw21,pw22] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_00111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111000 :=
  adaptiveCornerCheck_split box_00111111000 false check_001111110000 check_001111110001

private def box_00111111001 : RayRectangle := box_0011111100.half true true

private def box_001111110010 : RayRectangle := box_00111111001.half false false

private def pw430 := cornerPower qLo qHi (256331/4194304:ℚ) (119145971808,119145971814) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (399029/4194304:ℚ) (240278234011,240278234020) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (4188491/4194304:ℚ) (9978042479555,9978042479558) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (4057419/4194304:ℚ) (9487692867499,9487692867505) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw401,pw15,![pw430,pw431,pw432,pw433]⟩

private def shift_001111110010 : Fin 3 → ℚ := ![(19931779/16777216:ℚ), (1332885/524288:ℚ), (1057305/524288:ℚ)]

private def mixed_001111110010 : ℚ := (397985/16384:ℚ)

private def form_001111110010 : CornerBilinear := cornerBilinearOf 0 shift_001111110010 mixed_001111110010

private theorem check_001111110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110010) (cross:=mixed_001111110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110010) (ps:=profiles) box_001111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt96 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw369,pw21,pw21] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private def box_001111110011 : RayRectangle := box_00111111001.half false true

private def pw434 := cornerPower qLo qHi (27035/524288:ℚ) (91019253423,91019253429) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (38501/524288:ℚ) (159403313161,159403313168) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (518555/524288:ℚ) (9827242186479,9827242186483) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw434,pw435,pw436,pw436]⟩

private def shift_001111110011 : Fin 3 → ℚ := ![(8789195/8388608:ℚ), (274211/262144:ℚ), (380163/524288:ℚ)]

private def mixed_001111110011 : ℚ := (172271/16384:ℚ)

private def form_001111110011 : CornerBilinear := cornerBilinearOf 0 shift_001111110011 mixed_001111110011

private theorem check_001111110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110011) (cross:=mixed_001111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110011) (ps:=profiles) box_001111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt98 pt97 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw300,pw21,pw22] (by decide +kernel) (gx:=gap36Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel) hx hy)

private theorem check_00111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111001 :=
  adaptiveCornerCheck_split box_00111111001 false check_001111110010 check_001111110011

private theorem check_0011111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111100 :=
  adaptiveCornerCheck_split box_0011111100 true check_00111111000 check_00111111001

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def box_00111111010 : RayRectangle := box_0011111101.half false false

private def pw437 := cornerPower qLo qHi (2219003/33554432:ℚ) (135017763649,135017763656) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (3023877/33554432:ℚ) (220505663505,220505663514) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (31579131/33554432:ℚ) (9083154199948,9083154199957) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (34724859/33554432:ℚ) (10558471247563,10558471247570) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw17,pw69,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (623709/16777216:ℚ) (54189989432,54189989437) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (949155/16777216:ℚ) (105425363617,105425363623) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (16352349/16777216:ℚ) (9601606787613,9601606787619) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (16876637/16777216:ℚ) (10094086797988,10094086797991) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw441,pw442,pw443,pw444]⟩

private def pw445 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw445.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw445 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111010 : Fin 3 → ℚ := ![(2072505/2097152:ℚ), (51279/524288:ℚ), (21701/262144:ℚ)]

private def mixed_00111111010 : ℚ := (9813/32768:ℚ)

private def form_00111111010 : CornerBilinear := cornerBilinearOf 0 shift_00111111010 mixed_00111111010

private theorem check_00111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111010) (cross:=mixed_00111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111010) (ps:=profiles) box_00111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw300,pw21,pw20] (by decide +kernel) (gx:=gap37Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_00111111011 : RayRectangle := box_0011111101.half false true

private def pw446 := cornerPower qLo qHi (387019/16777216:ℚ) (25435250830,25435250834) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (661557/16777216:ℚ) (59493667398,59493667403) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (16115659/16777216:ℚ) (9382267477730,9382267477737) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (17164235/16777216:ℚ) (10368080245938,10368080245944) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw176,pw15,![pw446,pw447,pw448,pw449]⟩

private def gap38Cap : ℚ := 4*(pw287.cert.values.hi)

private theorem gap38 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_uniform pw287 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111011 : Fin 3 → ℚ := ![(4148719/4194304:ℚ), (66115/524288:ℚ), (46099/524288:ℚ)]

private def mixed_00111111011 : ℚ := (15207/32768:ℚ)

private def form_00111111011 : CornerBilinear := cornerBilinearOf 0 shift_00111111011 mixed_00111111011

private theorem check_00111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111011) (cross:=mixed_00111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111011) (ps:=profiles) box_00111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt101 pt88 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw410,pw21,pw20] (by decide +kernel) (gx:=gap38Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private theorem check_0011111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111101 :=
  adaptiveCornerCheck_split box_0011111101 false check_00111111010 check_00111111011

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def box_00111111100 : RayRectangle := box_0011111110.half true false

private def box_001111111000 : RayRectangle := box_00111111100.half false false

private def pw450 := cornerPower qLo qHi (763455/16777216:ℚ) (74658806823,74658806829) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (1857985/16777216:ℚ) (305693845146,305693845156) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (17016383/16777216:ℚ) (10226883973862,10226883973866) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (15443519/16777216:ℚ) (8769667887758,8769667887769) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw69,pw17,![pw450,pw451,pw452,pw453]⟩

private def pw454 := cornerPower qLo qHi (1108647/33554432:ℚ) (44950995595,44950995600) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (3085657/33554432:ℚ) (227688611654,227688611663) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (33614503/33554432:ℚ) (10028389729164,10028389729167) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (31517351/33554432:ℚ) (9055005731685,9055005731694) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw401,pw17,![pw454,pw455,pw456,pw457]⟩

private def shift_001111111000 : Fin 3 → ℚ := ![(14396403/16777216:ℚ), (-324865/524288:ℚ), (-1710383/524288:ℚ)]

private def mixed_001111111000 : ℚ := (-215445/8192:ℚ)

private def form_001111111000 : CornerBilinear := cornerBilinearOf 0 shift_001111111000 mixed_001111111000

private theorem check_001111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111000) (cross:=mixed_001111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111000) (ps:=profiles) box_001111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt103 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw369,pw22,pw19] (by decide +kernel) (gx:=gap35Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_001111111001 : RayRectangle := box_00111111100.half false true

private def pw458 := cornerPower qLo qHi (125631/4194304:ℚ) (38477747304,38477747308) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (267585/4194304:ℚ) (127542747159,127542747166) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (4188863/4194304:ℚ) (9979447106433,9979447106436) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (4057791/4194304:ℚ) (9489071613722,9489071613729) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw458,pw459,pw460,pw461]⟩

private def shift_001111111001 : Fin 3 → ℚ := ![(4320873/4194304:ℚ), (318749/262144:ℚ), (116357/262144:ℚ)]

private def mixed_001111111001 : ℚ := (216809/16384:ℚ)

private def form_001111111001 : CornerBilinear := cornerBilinearOf 0 shift_001111111001 mixed_001111111001

private theorem check_001111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111001) (cross:=mixed_001111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111001) (ps:=profiles) box_001111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt104 pt99 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw300,pw22,pw21] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_00111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111100 :=
  adaptiveCornerCheck_split box_00111111100 false check_001111111000 check_001111111001

private def box_00111111101 : RayRectangle := box_0011111110.half true true

private def pw462 := cornerPower qLo qHi (328143/33554432:ℚ) (6527124057,6527124061) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (1769009/33554432:ℚ) (94272812506,94272812512) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (33882575/33554432:ℚ) (10155442943858,10155442943862) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (31785423/33554432:ℚ) (9177379197462,9177379197470) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw176,![pw462,pw463,pw464,pw465]⟩

private def shift_00111111101 : Fin 3 → ℚ := ![(16335239/16777216:ℚ), (34807/131072:ℚ), (-400875/524288:ℚ)]

private def mixed_00111111101 : ℚ := (-124129/16384:ℚ)

private def form_00111111101 : CornerBilinear := cornerBilinearOf 0 shift_00111111101 mixed_00111111101

private theorem check_00111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111101) (cross:=mixed_00111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111101) (ps:=profiles) box_00111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt94 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw300,pw20,pw19] (by decide +kernel) (gx:=gap33Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_split box_0011111110 true check_00111111100 check_00111111101

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def box_001111111100 : RayRectangle := box_00111111110.half false false

private def box_0011111111000 : RayRectangle := box_001111111100.half true false

private def pw466 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (1487939/33554432:ℚ) (71661284915,71661284920) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (2182077/33554432:ℚ) (131474035218,131474035225) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (33469507/33554432:ℚ) (9959914903515,9959914903519) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (32945219/33554432:ℚ) (9713766783543,9713766783548) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw466,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (63073/2097152:ℚ) (38728046320,38728046324) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (100767/2097152:ℚ) (81381479627,81381479632) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (2061921/2097152:ℚ) (9735046376719,9735046376724) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (2094689/2097152:ℚ) (9981391804403,9981391804406) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw17,pw466,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw476 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw476.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw476 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111000 : Fin 3 → ℚ := ![(2075627/2097152:ℚ), (28835/262144:ℚ), (27945/262144:ℚ)]

private def mixed_0011111111000 : ℚ := (4051/8192:ℚ)

private def form_0011111111000 : CornerBilinear := cornerBilinearOf 0 shift_0011111111000 mixed_0011111111000

private theorem check_0011111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111000) (cross:=mixed_0011111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111000) (ps:=profiles) box_0011111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt107 pt101 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw410,pw21,pw22] (by decide +kernel) (gx:=gap37Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_0011111111001 : RayRectangle := box_001111111100.half true true

private def pw477 := cornerPower qLo qHi (774005/33554432:ℚ) (25433532125,25433532129) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (1323147/33554432:ℚ) (59496019248,59496019253) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (33279861/33554432:ℚ) (9870615597053,9870615597057) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw477,pw478,pw479,pw479]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (-3/64:ℚ) (-1/32:ℚ) pw445.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw445 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111001 : Fin 3 → ℚ := ![(4336327/4194304:ℚ), (788701/524288:ℚ), (274709/262144:ℚ)]

private def mixed_0011111111001 : ℚ := (15483/512:ℚ)

private def form_0011111111001 : CornerBilinear := cornerBilinearOf 0 shift_0011111111001 mixed_0011111111001

private theorem check_0011111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111001) (cross:=mixed_0011111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111001) (ps:=profiles) box_0011111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt105 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw410,pw21,pw21] (by decide +kernel) (gx:=gap37Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_001111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111100 :=
  adaptiveCornerCheck_split box_001111111100 true check_0011111111000 check_0011111111001

private def box_001111111101 : RayRectangle := box_00111111110.half false true

private def box_0011111111010 : RayRectangle := box_001111111101.half false false

private def pw480 := cornerPower qLo qHi (504593/16777216:ℚ) (38729141173,38729141177) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (806127/16777216:ℚ) (81380039577,81380039583) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (16233233/16777216:ℚ) (9490988823926,9490988823932) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (17019665/16777216:ℚ) (10230010471774,10230010471779) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw287,pw15,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower qLo qHi (543315/33554432:ℚ) (14514781709,14514781712) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (1029549/33554432:ℚ) (39975020075,39975020080) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (33049171/33554432:ℚ) (9762390432857,9762390432862) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (33573459/33554432:ℚ) (10008989001122,10008989001125) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw287,pw17,![pw484,pw485,pw486,pw487]⟩

private def pw488 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw488.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw488 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111010 : Fin 3 → ℚ := ![(2078939/2097152:ℚ), (9749/65536:ℚ), (65959/524288:ℚ)]

private def mixed_0011111111010 : ℚ := (3771/4096:ℚ)

private def form_0011111111010 : CornerBilinear := cornerBilinearOf 0 shift_0011111111010 mixed_0011111111010

private theorem check_0011111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111010) (cross:=mixed_0011111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111010) (ps:=profiles) box_0011111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt109 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw388,pw21,pw22] (by decide +kernel) (gx:=gap41Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_0011111111011 : RayRectangle := box_001111111101.half false true

private def pw489 := cornerPower qLo qHi (319935/33554432:ℚ) (6270253150,6270253153) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (728641/33554432:ℚ) (23111751316,23111751320) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (32825791/33554432:ℚ) (9658014907706,9658014907712) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (33874367/33554432:ℚ) (10151543990605,10151543990609) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw176,pw17,![pw489,pw490,pw491,pw492]⟩

private def gap42Cap : ℚ := 4*(pw475.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw475 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111011 : Fin 3 → ℚ := ![(2080381/2097152:ℚ), (12633/65536:ℚ), (70185/524288:ℚ)]

private def mixed_0011111111011 : ℚ := (1471/1024:ℚ)

private def form_0011111111011 : CornerBilinear := cornerBilinearOf 0 shift_0011111111011 mixed_0011111111011

private theorem check_0011111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111011) (cross:=mixed_0011111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111011) (ps:=profiles) box_0011111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt111 pt102 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw21,pw22] (by decide +kernel) (gx:=gap42Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private theorem check_001111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111101 :=
  adaptiveCornerCheck_split box_001111111101 false check_0011111111010 check_0011111111011

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_split box_00111111110 false check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def box_0011111111100 : RayRectangle := box_001111111110.half true false

private def pw493 := cornerPower qLo qHi (512147/33554432:ℚ) (13217369381,13217369385) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (2109293/33554432:ℚ) (124591520511,124591520518) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (33542291/33554432:ℚ) (9994265737187,9994265737190) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (31969427/33554432:ℚ) (9261726472594,9261726472602) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw15,pw287,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (121469/8388608:ℚ) (12159010279,12159010282) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (271747/8388608:ℚ) (43567085311,43567085316) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (8379005/8388608:ℚ) (9981861951408,9981861951411) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (8247933/8388608:ℚ) (9735512207503,9735512207508) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw17,pw287,![pw497,pw498,pw499,pw500]⟩

private def shift_0011111111100 : Fin 3 → ℚ := ![(2144183/2097152:ℚ), (702789/524288:ℚ), (178787/262144:ℚ)]

private def mixed_0011111111100 : ℚ := (51193/2048:ℚ)

private def form_0011111111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111111100 mixed_0011111111100

private theorem check_0011111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111100) (cross:=mixed_0011111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111100) (ps:=profiles) box_0011111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt113 pt109 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw410,pw21,pw21] (by decide +kernel) (gx:=gap37Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0011111111101 : RayRectangle := box_001111111110.half true true

private def pw501 := cornerPower qLo qHi (32861/33554432:ℚ) (170113306,170113309) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (1015715/33554432:ℚ) (39127021608,39127021613) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (33587293/33554432:ℚ) (10015526523987,10015526523990) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (32538717/33554432:ℚ) (9524487049026,9524487049032) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw17,pw176,![pw501,pw502,pw503,pw504]⟩

private def shift_0011111111101 : Fin 3 → ℚ := ![(16514795/16777216:ℚ), (114503/262144:ℚ), (-229941/131072:ℚ)]

private def mixed_0011111111101 : ℚ := (-269011/8192:ℚ)

private def form_0011111111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111111101 mixed_0011111111101

private theorem check_0011111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111101) (cross:=mixed_0011111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111101) (ps:=profiles) box_0011111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt106 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw410,pw22,pw21] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_split box_001111111110 true check_0011111111100 check_0011111111101

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def box_00111111111100 : RayRectangle := box_0011111111110.half false false

private def pw505 := cornerPower qLo qHi (319929/33554432:ℚ) (6270066773,6270066777) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (728647/33554432:ℚ) (23112052957,23112052961) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (33350073/33554432:ℚ) (9903641971174,9903641971178) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw287,pw287,![pw505,pw506,pw507,pw507]⟩

private def shift_00111111111100 : Fin 3 → ℚ := ![(16772555/16777216:ℚ), (40235/65536:ℚ), (103501/262144:ℚ)]

private def mixed_00111111111100 : ℚ := (64743/4096:ℚ)

private def form_00111111111100 : CornerBilinear := cornerBilinearOf 0 shift_00111111111100 mixed_00111111111100

private theorem check_00111111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111100) (cross:=mixed_00111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111100) (ps:=profiles) box_00111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt114 pt111 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw21,pw22] (by decide +kernel) (gx:=gap41Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_00111111111101 : RayRectangle := box_0011111111110.half false true

private def box_001111111111010 : RayRectangle := box_00111111111101.half false false

private def pw508 := cornerPower qLo qHi (430423/33554432:ℚ) (10034175326,10034175329) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (880297/33554432:ℚ) (31187677109,31187677113) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (32936279/33554432:ℚ) (9709589275331,9709589275336) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (33722711/33554432:ℚ) (10079604047248,10079604047252) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw475,pw17,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower qLo qHi (106485/16777216:ℚ) (3289679108,3289679111) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (286731/16777216:ℚ) (15811845224,15811845227) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (16621557/16777216:ℚ) (9853346751089,9853346751093) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (16752629/16777216:ℚ) (9976782342141,9976782342144) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw475,pw287,![pw512,pw513,pw514,pw515]⟩

private def pw516 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw517 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw517.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw517 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111010 : Fin 3 → ℚ := ![(16671707/16777216:ℚ), (15023/65536:ℚ), (791/4096:ℚ)]

private def mixed_001111111111010 : ℚ := (5933/2048:ℚ)

private def form_001111111111010 : CornerBilinear := cornerBilinearOf 0 shift_001111111111010 mixed_001111111111010

private theorem check_001111111111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111010) (cross:=mixed_001111111111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111010) (ps:=profiles) box_001111111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt116 pt117 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap43Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_001111111111011 : RayRectangle := box_00111111111101.half false true

private def pw518 := cornerPower qLo qHi (111931/33554432:ℚ) (1186767536,1186767539) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (412357/33554432:ℚ) (9374893804,9374893807) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (33142075/33554432:ℚ) (9805922149542,9805922149547) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (33666363/33554432:ℚ) (10052922799066,10052922799069) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw176,pw287,![pw518,pw519,pw520,pw521]⟩

private def gap44Cap : ℚ := 4*(pw516.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw516 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111011 : Fin 3 → ℚ := ![(16681143/16777216:ℚ), (19741/65536:ℚ), (13535/65536:ℚ)]

private def mixed_001111111111011 : ℚ := (9449/2048:ℚ)

private def form_001111111111011 : CornerBilinear := cornerBilinearOf 0 shift_001111111111011 mixed_001111111111011

private theorem check_001111111111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111011) (cross:=mixed_001111111111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111011) (ps:=profiles) box_001111111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt118 pt112 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap44Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private theorem check_00111111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111101 :=
  adaptiveCornerCheck_split box_00111111111101 false check_001111111111010 check_001111111111011

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_split box_0011111111110 false check_00111111111100 check_00111111111101

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def box_001111111111100 : RayRectangle := box_00111111111110.half true false

private def pw522 := cornerPower qLo qHi (223323/33554432:ℚ) (3546725473,3546725477) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (1087397/33554432:ℚ) (43593070378,43593070383) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (33515611/33554432:ℚ) (9981668888044,9981668888047) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (32729179/33554432:ℚ) (9613000807710,9613000807715) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw17,pw475,![pw522,pw523,pw524,pw525]⟩

private def pt121 : CornerPoint qLo qHi := ⟨pw287,pw475,![pw512,pw513,pw515,pw514]⟩

private def shift_001111111111100 : Fin 3 → ℚ := ![(4257117/4194304:ℚ), (407385/262144:ℚ), (179707/131072:ℚ)]

private def mixed_001111111111100 : ℚ := (77797/1024:ℚ)

private def form_001111111111100 : CornerBilinear := cornerBilinearOf 0 shift_001111111111100 mixed_001111111111100

private theorem check_001111111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111100) (cross:=mixed_001111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111100) (ps:=profiles) box_001111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt120 pt116 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw21,pw21] (by decide +kernel) (gx:=gap41Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_001111111111101 : RayRectangle := box_00111111111110.half true true

private def pw526 := cornerPower qLo qHi (36093/33554432:ℚ) (197384549,197384552) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (560381/33554432:ℚ) (15244011228,15244011232) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (33518339/33554432:ℚ) (9982956632576,9982956632580) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (32994051/33554432:ℚ) (9736596839366,9736596839371) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw287,pw176,![pw526,pw527,pw528,pw529]⟩

private def shift_001111111111101 : Fin 3 → ℚ := ![(16672169/16777216:ℚ), (96595/131072:ℚ), (-11037/8192:ℚ)]

private def mixed_001111111111101 : ℚ := (-58601/2048:ℚ)

private def form_001111111111101 : CornerBilinear := cornerBilinearOf 0 shift_001111111111101 mixed_001111111111101

private theorem check_001111111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111101) (cross:=mixed_001111111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111101) (ps:=profiles) box_001111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt115 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw22,pw21] (by decide +kernel) (gx:=gap41Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_split box_00111111111110 true check_001111111111100 check_001111111111101

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def box_001111111111110 : RayRectangle := box_00111111111111.half true false

private def box_0011111111111100 : RayRectangle := box_001111111111110.half false false

private def pw530 := cornerPower qLo qHi (55965/16777216:ℚ) (1186750731,1186750735) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (206179/16777216:ℚ) (9374929837,9374929841) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (16702109/16777216:ℚ) (9929138533175,9929138533179) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw475,pw475,![pw530,pw531,pw532,pw532]⟩

private def shift_0011111111111100 : Fin 3 → ℚ := ![(16692985/16777216:ℚ), (35951/131072:ℚ), (35951/131072:ℚ)]

private def mixed_0011111111111100 : ℚ := (5919/1024:ℚ)

private def form_0011111111111100 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111100 mixed_0011111111111100

private theorem check_0011111111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111100) (cross:=mixed_0011111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111100) (ps:=profiles) box_0011111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt121 pt118 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap43Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_0011111111111101 : RayRectangle := box_001111111111110.half false true

private def pw533 := cornerPower qLo qHi (24281/33554432:ℚ) (105305655,105305658) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (237863/33554432:ℚ) (3919630671,3919630674) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (33316569/33554432:ℚ) (9887877255277,9887877255281) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (33578713/33554432:ℚ) (10011471694360,10011471694363) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw176,pw475,![pw533,pw534,pw535,pw536]⟩

private def shift_0011111111111101 : Fin 3 → ℚ := ![(16713847/16777216:ℚ), (56813/131072:ℚ), (21711/65536:ℚ)]

private def mixed_0011111111111101 : ℚ := (6695/512:ℚ)

private def form_0011111111111101 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111101 mixed_0011111111111101

private theorem check_0011111111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111101) (cross:=mixed_0011111111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111101) (ps:=profiles) box_0011111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt123 pt119 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap44Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private theorem check_001111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111110 :=
  adaptiveCornerCheck_split box_001111111111110 false check_0011111111111100 check_0011111111111101

private def box_001111111111111 : RayRectangle := box_00111111111111.half true true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half false false

private def pw537 := cornerPower qLo qHi (35661/33554432:ℚ) (193653187,193653191) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (297805/33554432:ℚ) (5596874384,5596874387) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (33518771/33554432:ℚ) (9983160562554,9983160562557) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (33256627/33554432:ℚ) (9859695738463,9859695738467) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw475,pw176,![pw537,pw538,pw539,pw540]⟩

private def shift_0011111111111110 : Fin 3 → ℚ := ![(16741987/16777216:ℚ), (8219/8192:ℚ), (84953/131072:ℚ)]

private def mixed_0011111111111110 : ℚ := (3171/32:ℚ)

private def form_0011111111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111110 mixed_0011111111111110

private theorem check_0011111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111110) (cross:=mixed_0011111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111110) (ps:=profiles) box_0011111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt123 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half false true

private def box_00111111111111110 : RayRectangle := box_0011111111111111.half true false

private def box_001111111111111100 : RayRectangle := box_00111111111111110.half false false

private def pw541 := cornerPower qLo qHi (65403/33554432:ℚ) (506419425,506419428) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (327813/33554432:ℚ) (6516723326,6516723329) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (33488763/33554432:ℚ) (9968998638378,9968998638381) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (33357691/33554432:ℚ) (9907227779870,9907227779873) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw475,pw516,![pw541,pw542,pw543,pw544]⟩

private def pt127 : CornerPoint qLo qHi := ⟨pw516,pw475,![pw541,pw542,pw544,pw543]⟩

private def pw545 := cornerPower qLo qHi (33447641/33554432:ℚ) (9949603645674,9949603645677) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw533,pw534,pw545,pw545]⟩

private def pw546 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw547 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw547.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw547 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111111100 : Fin 3 → ℚ := ![(8362329/8388608:ℚ), (29819/65536:ℚ), (29819/65536:ℚ)]

private def mixed_001111111111111100 : ℚ := (5405/256:ℚ)

private def form_001111111111111100 : CornerBilinear := cornerBilinearOf 0 shift_001111111111111100 mixed_001111111111111100

private theorem check_001111111111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111111100) (cross:=mixed_001111111111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111111100) (ps:=profiles) box_001111111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap45Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_001111111111111101 : RayRectangle := box_00111111111111110.half false true

private def pw548 := cornerPower qLo qHi (587/33554432:ℚ) (288505,288508) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (131659/33554432:ℚ) (1534990815,1534990818) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (33422773/33554432:ℚ) (9937881538788,9937881538791) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (33553845/33554432:ℚ) (9999722728660,9999722728663) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw176,pw516,![pw548,pw549,pw550,pw551]⟩

private def gap46Cap : ℚ := 4*(pw546.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw546 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111111111101 : Fin 3 → ℚ := ![(16751761/16777216:ℚ), (28461/32768:ℚ), (10167/16384:ℚ)]

private def mixed_001111111111111101 : ℚ := (8127/128:ℚ)

private def form_001111111111111101 : CornerBilinear := cornerBilinearOf 0 shift_001111111111111101 mixed_001111111111111101

private theorem check_001111111111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111111101) (cross:=mixed_001111111111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111111101) (ps:=profiles) box_001111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt128 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap46Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private theorem check_00111111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111110 :=
  adaptiveCornerCheck_split box_00111111111111110 false check_001111111111111100 check_001111111111111101

private def box_00111111111111111 : RayRectangle := box_0011111111111111.half true true

private def box_001111111111111110 : RayRectangle := box_00111111111111111.half false false

private def pw552 := cornerPower qLo qHi (2281/2097152:ℚ) (200889065,200889068) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (10473/2097152:ℚ) (2249653336,2249653339) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (2094871/2097152:ℚ) (9982766393729,9982766393732) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2086679/2097152:ℚ) (9920964002172,9920964002175) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw516,pw176,![pw552,pw553,pw554,pw555]⟩

private def shift_001111111111111110 : Fin 3 → ℚ := ![(16739885/16777216:ℚ), (64701/65536:ℚ), (22523/32768:ℚ)]

private def mixed_001111111111111110 : ℚ := (40287/256:ℚ)

private def form_001111111111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111111111110 mixed_001111111111111110

private theorem check_001111111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111111111110) (cross:=mixed_001111111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111111111110) (ps:=profiles) box_001111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt125 pt128 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private def box_001111111111111111 : RayRectangle := box_00111111111111111.half false true

private def box_0011111111111111110 : RayRectangle := box_001111111111111111.half true false

private def pw556 := cornerPower qLo qHi (3945/16777216:ℚ) (17729215,17729218) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (94359/16777216:ℚ) (2716032192,2716032196) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (16748393/16777216:ℚ) (9972784272553,9972784272556) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (16715625/16777216:ℚ) (9941876795827,9941876795831) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw516,pw546,![pw556,pw557,pw558,pw559]⟩

private def pw560 := cornerPower qLo qHi (7859/16777216:ℚ) (52856811,52856814) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (40627/16777216:ℚ) (714312819,714312822) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (16736589/16777216:ℚ) (9961646407998,9961646408001) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (16769357/16777216:ℚ) (9992576531419,9992576531422) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw176,pw546,![pw560,pw561,pw562,pw563]⟩

private def pw564 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def pw565 := cornerPower (2-qHi) (2-qLo) (512:ℚ) (133182949753187,133182949762048) (by decide +kernel)

private def gap47Cap : ℚ := cornerBlendUpper qHi (-1/256:ℚ) (-1/512:ℚ) pw565.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((-1/512:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw565 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111111111110 : Fin 3 → ℚ := ![(16746367/16777216:ℚ), (10797/16384:ℚ), (17637/32768:ℚ)]

private def mixed_0011111111111111110 : ℚ := (315/32:ℚ)

private def form_0011111111111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111111111110 mixed_0011111111111111110

private theorem check_0011111111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111111111110) (cross:=mixed_0011111111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111111111110) (ps:=profiles) box_0011111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0011111111111111111 : RayRectangle := box_001111111111111111.half true true

private def box_00111111111111111110 : RayRectangle := box_0011111111111111111.half false false

private def pw566 := cornerPower qLo qHi (33488309/33554432:ℚ) (9968784435376,9968784435379) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw548,pw549,pw566,pw566]⟩

private def pw567 := cornerPower qLo qHi (37429/33554432:ℚ) (209089475,209089478) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (102965/33554432:ℚ) (1039665692,1039665695) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (33517003/33554432:ℚ) (9982325969969,9982325969972) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (33451467/33554432:ℚ) (9951407571906,9951407571909) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw546,pw176,![pw567,pw568,pw569,pw570]⟩

private def gap48Cap : ℚ := 4*(pw564.cert.values.hi)

private theorem gap48 : MomentBlendGap criticalQ ((-1/512:ℚ):ℝ) ((0:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_uniform pw564 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111111111110 : Fin 3 → ℚ := ![(8369427/8388608:ℚ), (31835/32768:ℚ), (1735/16384:ℚ)]

private def mixed_00111111111111111110 : ℚ := (943/8:ℚ)

private def form_00111111111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111111110 mixed_00111111111111111110

private theorem check_00111111111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111111110) (cross:=mixed_00111111111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111111110) (ps:=profiles) box_00111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt130 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_00111111111111111111 : RayRectangle := box_0011111111111111111.half false true

private def pw571 := cornerPower qLo qHi (21615/16777216:ℚ) (262732857,262732861) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (16755601/16777216:ℚ) (9979587761934,9979587761937) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw176,pw176,![pw571,pw571,pw572,pw572]⟩

private def shift_00111111111111111111 : Fin 3 → ℚ := ![(8366993/8388608:ℚ), (26967/32768:ℚ), (657/4096:ℚ)]

private def mixed_00111111111111111111 : ℚ := (4665/32:ℚ)

private def form_00111111111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111111111 mixed_00111111111111111111

private theorem check_00111111111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111111111) (cross:=mixed_00111111111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111111111) (ps:=profiles) box_00111111111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt134 pt132 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap48Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0011111111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111111 :=
  adaptiveCornerCheck_split box_0011111111111111111 false check_00111111111111111110 check_00111111111111111111

private theorem check_001111111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111111 :=
  adaptiveCornerCheck_split box_001111111111111111 true check_0011111111111111110 check_0011111111111111111

private theorem check_00111111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111111 :=
  adaptiveCornerCheck_split box_00111111111111111 false check_001111111111111110 check_001111111111111111

private theorem check_0011111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111111 :=
  adaptiveCornerCheck_split box_0011111111111111 true check_00111111111111110 check_00111111111111111

private theorem check_001111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111111 :=
  adaptiveCornerCheck_split box_001111111111111 false check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_split box_00111111111111 true check_001111111111110 check_001111111111111

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 false check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw573 := cornerPower qLo qHi (87871/16777216:ℚ) (2426049861,2426049864) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (33466561/16777216:ℚ) (29875576322498,29875576322721) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw573,pw573,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (9606153/33554432:ℚ) (1377360893328,1377360893350) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (7171063/33554432:ℚ) (866585584183,866585584201) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (57502711/33554432:ℚ) (23484625382640,23484625382778) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw575,pw576,pw576,pw577]⟩

private def gap49Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap49 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw578 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_010 : Fin 3 → ℚ := ![(16045341/16777216:ℚ), (-1527473/16777216:ℚ), (891999/8388608:ℚ)]

private def mixed_010 : ℚ := (-966901/4194304:ℚ)

private def form_010 : CornerBilinear := cornerBilinearOf 0 shift_010 mixed_010

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010) (cross:=mixed_010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010) (ps:=profiles) box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw149,pw119,pw578] (by decide +kernel) (gx:=gap49Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw579 := cornerPower qLo qHi (71107/8388608:ℚ) (5203676415,5203676419) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (4123197/8388608:ℚ) (3244211056073,3244211056101) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (12511805/8388608:ℚ) (18845043532828,18845043532911) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw579,pw579,pw580,pw581]⟩

private def pw582 := cornerPower qLo qHi (5366703/33554432:ℚ) (547397434794,547397434807) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (3021905/33554432:ℚ) (220277787459,220277787467) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (19799121/33554432:ℚ) (4333898940584,4333898940611) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (44964945/33554432:ℚ) (15903292626556,15903292626608) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw61,pw150,![pw582,pw583,pw584,pw585]⟩

private def gap50Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap50 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw586 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_01100 : Fin 3 → ℚ := ![(2171097/2097152:ℚ), (-1325965/4194304:ℚ), (1107717/4194304:ℚ)]

private def mixed_01100 : ℚ := (-249461/262144:ℚ)

private def form_01100 : CornerBilinear := cornerBilinearOf 0 shift_01100 mixed_01100

private theorem check_01100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100) (cross:=mixed_01100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100) (ps:=profiles) box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt68 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw256,pw16,pw586] (by decide +kernel) (gx:=gap50Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw587 := cornerPower qLo qHi (74325/8388608:ℚ) (5581839210,5581839214) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (6217131/8388608:ℚ) (6220088528232,6220088528255) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (10411435/8388608:ℚ) (14083230205437,14083230205472) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw587,pw587,pw588,pw589]⟩

private def pw590 := cornerPower qLo qHi (3060591/33554432:ℚ) (224764032121,224764032130) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (1133713/33554432:ℚ) (46572446038,46572446042) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (26299537/33554432:ℚ) (6796856992139,6796856992159) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (38882449/33554432:ℚ) (12631167526560,12631167526583) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw150,pw69,![pw590,pw591,pw592,pw593]⟩

private def gap51Cap : ℚ := 4*(pw69.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw69 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110100 : Fin 3 → ℚ := ![(16559901/16777216:ℚ), (-1412263/4194304:ℚ), (149421/2097152:ℚ)]

private def mixed_0110100 : ℚ := (-101945/65536:ℚ)

private def form_0110100 : CornerBilinear := cornerBilinearOf 0 shift_0110100 mixed_0110100

private theorem check_0110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110100) (cross:=mixed_0110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110100) (ps:=profiles) box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt88 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw369,pw18,pw71] (by decide +kernel) (gx:=gap51Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw594 := cornerPower qLo qHi (300315/33554432:ℚ) (5671824847,5671824850) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (29059813/33554432:ℚ) (7961737892746,7961737892761) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (37448421/33554432:ℚ) (11900816201596,11900816201613) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw594,pw594,pw595,pw596]⟩

private def pw597 := cornerPower qLo qHi (833185/16777216:ℚ) (85751761455,85751761461) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (215391/16777216:ℚ) (10047443329,10047443333) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (14895455/16777216:ℚ) (8281540572569,8281540572582) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (18041183/16777216:ℚ) (11220128369145,11220128369157) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw69,pw15,![pw597,pw598,pw599,pw600]⟩

private def gap52Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010100 : Fin 3 → ℚ := ![(4148719/4194304:ℚ), (-752933/2097152:ℚ), (46099/524288:ℚ)]

private def mixed_011010100 : ℚ := (-409677/131072:ℚ)

private def form_011010100 : CornerBilinear := cornerBilinearOf 0 shift_011010100 mixed_011010100

private theorem check_011010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010100) (cross:=mixed_011010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010100) (ps:=profiles) box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt102 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw410,pw19,pw81] (by decide +kernel) (gx:=gap52Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw601 := cornerPower qLo qHi (150529/16777216:ℚ) (5694081899,5694081902) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (15578111/16777216:ℚ) (8891112821433,8891112821443) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (17675263/16777216:ℚ) (10861580939316,10861580939325) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw601,pw601,pw602,pw603]⟩

private def pw604 := cornerPower qLo qHi (734471/33554432:ℚ) (23405530369,23405530373) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (314105/33554432:ℚ) (6090123957,6090123960) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (31771385/33554432:ℚ) (9170955888618,9170955888626) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (34917113/33554432:ℚ) (10651273193558,10651273193566) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw604,pw605,pw606,pw607]⟩

private def gap53Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap53 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010100 : Fin 3 → ℚ := ![(2080381/2097152:ℚ), (3715/262144:ℚ), (70185/524288:ℚ)]

private def mixed_01101010100 : ℚ := (10345/16384:ℚ)

private def form_01101010100 : CornerBilinear := cornerBilinearOf 0 shift_01101010100 mixed_01101010100

private theorem check_01101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010100) (cross:=mixed_01101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010100) (ps:=profiles) box_01101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt112 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw21,pw20] (by decide +kernel) (gx:=gap53Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def box_0110101010100 : RayRectangle := box_011010101010.half true false

private def pw608 := cornerPower qLo qHi (134003/33554432:ℚ) (1578530162,1578530165) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (32371853/33554432:ℚ) (9447188656133,9447188656140) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (34469005/33554432:ℚ) (10435434774050,10435434774056) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw608,pw608,pw609,pw610]⟩

private def pw611 := cornerPower qLo qHi (412349/33554432:ℚ) (9374605533,9374605537) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (111939/33554432:ℚ) (1186901978,1186901981) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (32617795/33554432:ℚ) (9561200425405,9561200425411) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (34190659/33554432:ℚ) (10302187703812,10302187703817) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw17,pw287,![pw611,pw612,pw613,pw614]⟩

private def gap54Cap : ℚ := 4*(pw287.cert.values.hi)

private theorem gap54 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_uniform pw287 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010100 : Fin 3 → ℚ := ![(16681143/16777216:ℚ), (-35167/262144:ℚ), (13535/65536:ℚ)]

private def mixed_0110101010100 : ℚ := (-35171/4096:ℚ)

private def form_0110101010100 : CornerBilinear := cornerBilinearOf 0 shift_0110101010100 mixed_0110101010100

private theorem check_0110101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010100) (cross:=mixed_0110101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010100) (ps:=profiles) box_0110101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt119 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap54Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_0110101010101 : RayRectangle := box_011010101010.half true true

private def box_01101010101010 : RayRectangle := box_0110101010101.half false false

private def box_011010101010100 : RayRectangle := box_01101010101010.half true false

private def pw615 := cornerPower qLo qHi (70843/33554432:ℚ) (574787619,574787622) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (32959301/33554432:ℚ) (9720348404888,9720348404893) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (34007877/33554432:ℚ) (10215032302344,10215032302349) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw287,pw287,![pw615,pw615,pw616,pw617]⟩

private def pw618 := cornerPower qLo qHi (118931/16777216:ℚ) (3919604553,3919604556) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (12141/16777216:ℚ) (105312529,105312532) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (16527213/16777216:ℚ) (9764850843012,9764850843016) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (16920429/16777216:ℚ) (10135632323534,10135632323538) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw287,pw475,![pw618,pw619,pw620,pw621]⟩

private def gap55Cap : ℚ := 4*(pw475.cert.values.hi)

private theorem gap55 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_uniform pw475 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010100 : Fin 3 → ℚ := ![(16713847/16777216:ℚ), (-9921/32768:ℚ), (21711/65536:ℚ)]

private def mixed_011010101010100 : ℚ := (-79369/2048:ℚ)

private def form_011010101010100 : CornerBilinear := cornerBilinearOf 0 shift_011010101010100 mixed_011010101010100

private theorem check_011010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010100) (cross:=mixed_011010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010100) (ps:=profiles) box_011010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt124 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap55Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel) hx hy)

private def box_011010101010101 : RayRectangle := box_01101010101010.half true true

private def box_0110101010101010 : RayRectangle := box_011010101010101.half false false

private def box_01101010101010100 : RayRectangle := box_0110101010101010.half true false

private def pw622 := cornerPower qLo qHi (50211/33554432:ℚ) (333087676,333087679) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (33242077/33554432:ℚ) (9852859586342,9852859586346) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (33766365/33554432:ℚ) (10100292518381,10100292518385) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw475,pw475,![pw622,pw622,pw623,pw624]⟩

private def pw625 := cornerPower qLo qHi (33291701/33554432:ℚ) (9876182050940,9876182050944) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (33684917/33554432:ℚ) (10061705390555,10061705390558) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw475,pw516,![pw549,pw548,pw625,pw626]⟩

private def gap56Cap : ℚ := 4*(pw516.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw516 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010100 : Fin 3 → ℚ := ![(16751761/16777216:ℚ), (-14145/32768:ℚ), (10167/16384:ℚ)]

private def mixed_01101010101010100 : ℚ := (-14145/128:ℚ)

private def form_01101010101010100 : CornerBilinear := cornerBilinearOf 0 shift_01101010101010100 mixed_01101010101010100

private theorem check_01101010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010100) (cross:=mixed_01101010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010100) (ps:=profiles) box_01101010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt129 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap56Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_01101010101010101 : RayRectangle := box_0110101010101010.half true true

private def box_011010101010101010 : RayRectangle := box_01101010101010101.half false false

private def box_0110101010101010100 : RayRectangle := box_011010101010101010.half true false

private def pw627 := cornerPower qLo qHi (43459/33554432:ℚ) (264942162,264942165) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (33379901/33554432:ℚ) (9917684807954,9917684807957) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (33642045/33554432:ℚ) (10041416087665,10041416087668) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw627,pw627,pw628,pw629]⟩

private def pw630 := cornerPower qLo qHi (16703821/16777216:ℚ) (9930751687914,9930751687917) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (16802125/16777216:ℚ) (10023542029447,10023542029450) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw516,pw546,![pw561,pw560,pw630,pw631]⟩

private def gap57Cap : ℚ := 4*(pw546.cert.values.hi)

private theorem gap57 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_uniform pw546 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101010100 : Fin 3 → ℚ := ![(16746367/16777216:ℚ), (-2833/8192:ℚ), (17637/32768:ℚ)]

private def mixed_0110101010101010100 : ℚ := (-2833/16:ℚ)

private def form_0110101010101010100 : CornerBilinear := cornerBilinearOf 0 shift_0110101010101010100 mixed_0110101010101010100

private theorem check_0110101010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101010100) (cross:=mixed_0110101010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101010100) (ps:=profiles) box_0110101010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt132 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap57Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_0110101010101010101 : RayRectangle := box_011010101010101010.half true true

private def box_01101010101010101010 : RayRectangle := box_0110101010101010101.half false false

private def pw632 := cornerPower qLo qHi (16722833/16777216:ℚ) (9948672497324,9948672497327) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (16788369/16777216:ℚ) (10010538413203,10010538413206) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw571,pw571,pw632,pw633]⟩

private def pt155 : CornerPoint qLo qHi := ⟨pw546,pw176,![pw561,pw560,pw562,pw563]⟩

private def gap58Cap : ℚ := 4*(pw564.cert.values.hi)

private theorem gap58 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/512:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_uniform pw564 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010101010 : Fin 3 → ℚ := ![(8366993/8388608:ℚ), (-657/4096:ℚ), (657/4096:ℚ)]

private def mixed_01101010101010101010 : ℚ := (-657/4:ℚ)

private def form_01101010101010101010 : CornerBilinear := cornerBilinearOf 0 shift_01101010101010101010 mixed_01101010101010101010

private theorem check_01101010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010101010) (cross:=mixed_01101010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010101010) (ps:=profiles) box_01101010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt135 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap58Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_01101010101010101011 : RayRectangle := box_0110101010101010101.half false true

private def pt156 : CornerPoint qLo qHi := ⟨pw516,pw176,![pw549,pw548,pw550,pw551]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (1/512:ℚ) (1/256:ℚ) pw565.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((1/512:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw565 (B:=(1/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101010101011 : Fin 3 → ℚ := ![(16746367/16777216:ℚ), (-17637/32768:ℚ), (7125/32768:ℚ)]

private def mixed_01101010101010101011 : ℚ := (-12381/64:ℚ)

private def form_01101010101010101011 : CornerBilinear := cornerBilinearOf 0 shift_01101010101010101011 mixed_01101010101010101011

private theorem check_01101010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101010101011) (cross:=mixed_01101010101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101010101011) (ps:=profiles) box_01101010101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt155 pt153 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap59Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0110101010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101010101 :=
  adaptiveCornerCheck_split box_0110101010101010101 false check_01101010101010101010 check_01101010101010101011

private theorem check_011010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010101010 :=
  adaptiveCornerCheck_split box_011010101010101010 true check_0110101010101010100 check_0110101010101010101

private def box_011010101010101011 : RayRectangle := box_01101010101010101.half false true

private def pt157 : CornerPoint qLo qHi := ⟨pw475,pw176,![pw534,pw533,pw535,pw536]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (1/256:ℚ) (1/128:ℚ) pw547.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw547 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101010101011 : Fin 3 → ℚ := ![(16751761/16777216:ℚ), (-10167/16384:ℚ), (-1165/16384:ℚ)]

private def mixed_011010101010101011 : ℚ := (-4501/64:ℚ)

private def form_011010101010101011 : CornerBilinear := cornerBilinearOf 0 shift_011010101010101011 mixed_011010101010101011

private theorem check_011010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101010101011) (cross:=mixed_011010101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101010101011) (ps:=profiles) box_011010101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt156 pt151 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap60Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_01101010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010101 :=
  adaptiveCornerCheck_split box_01101010101010101 false check_011010101010101010 check_011010101010101011

private theorem check_0110101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101010 :=
  adaptiveCornerCheck_split box_0110101010101010 true check_01101010101010100 check_01101010101010101

private def box_0110101010101011 : RayRectangle := box_011010101010101.half false true

private def pt158 : CornerPoint qLo qHi := ⟨pw287,pw176,![pw519,pw518,pw520,pw521]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw517.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw517 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101010101011 : Fin 3 → ℚ := ![(16713847/16777216:ℚ), (-21711/65536:ℚ), (-69737/131072:ℚ)]

private def mixed_0110101010101011 : ℚ := (13157/1024:ℚ)

private def form_0110101010101011 : CornerBilinear := cornerBilinearOf 0 shift_0110101010101011 mixed_0110101010101011

private theorem check_0110101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101010101011) (cross:=mixed_0110101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101010101011) (ps:=profiles) box_0110101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt157 pt149 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap61Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_011010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010101 :=
  adaptiveCornerCheck_split box_011010101010101 false check_0110101010101010 check_0110101010101011

private theorem check_01101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101010 :=
  adaptiveCornerCheck_split box_01101010101010 true check_011010101010100 check_011010101010101

private def box_01101010101011 : RayRectangle := box_0110101010101.half false true

private def pt159 : CornerPoint qLo qHi := ⟨pw17,pw176,![pw490,pw489,pw491,pw492]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw488.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw488 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101010101011 : Fin 3 → ℚ := ![(16681143/16777216:ℚ), (-13535/65536:ℚ), (-6537/16384:ℚ)]

private def mixed_01101010101011 : ℚ := (12611/2048:ℚ)

private def form_01101010101011 : CornerBilinear := cornerBilinearOf 0 shift_01101010101011 mixed_01101010101011

private theorem check_01101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101010101011) (cross:=mixed_01101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101010101011) (ps:=profiles) box_01101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt158 pt147 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap62Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_0110101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010101 :=
  adaptiveCornerCheck_split box_0110101010101 false check_01101010101010 check_01101010101011

private theorem check_011010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101010 :=
  adaptiveCornerCheck_split box_011010101010 true check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def pt160 : CornerPoint qLo qHi := ⟨pw15,pw176,![pw447,pw446,pw448,pw449]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw445.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw445 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_011010101011 : Fin 3 → ℚ := ![(2080381/2097152:ℚ), (-70185/524288:ℚ), (-76345/524288:ℚ)]

private def mixed_011010101011 : ℚ := (5995/16384:ℚ)

private def form_011010101011 : CornerBilinear := cornerBilinearOf 0 shift_011010101011 mixed_011010101011

private theorem check_011010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011010101011) (cross:=mixed_011010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011010101011) (ps:=profiles) box_011010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt159 pt145 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw21,pw20] (by decide +kernel) (gx:=gap63Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel) hx hy)

private theorem check_01101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010101 :=
  adaptiveCornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101010 :=
  adaptiveCornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pt161 : CornerPoint qLo qHi := ⟨pw69,pw176,![pw390,pw389,pw391,pw392]⟩

private def gap64Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw388.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0110101011 : Fin 3 → ℚ := ![(4148719/4194304:ℚ), (-46099/524288:ℚ), (-99009/524288:ℚ)]

private def mixed_0110101011 : ℚ := (112269/32768:ℚ)

private def form_0110101011 : CornerBilinear := cornerBilinearOf 0 shift_0110101011 mixed_0110101011

private theorem check_0110101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110101011) (cross:=mixed_0110101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110101011) (ps:=profiles) box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt160 pt143 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw388,pw19,pw39] (by decide +kernel) (gx:=gap64Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_011010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010101 :=
  adaptiveCornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101010 :=
  adaptiveCornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw634 := cornerPower qLo qHi (5009367/33554432:ℚ) (490764582438,490764582451) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (3379241/33554432:ℚ) (262967564297,262967564306) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (28545065/33554432:ℚ) (7739372455240,7739372455256) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (36933673/33554432:ℚ) (11642587785964,11642587785979) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw150,pw176,![pw634,pw635,pw636,pw637]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw300.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01101011 : Fin 3 → ℚ := ![(16858807/16777216:ℚ), (-448327/2097152:ℚ), (-140609/1048576:ℚ)]

private def mixed_01101011 : ℚ := (214797/262144:ℚ)

private def form_01101011 : CornerBilinear := cornerBilinearOf 0 shift_01101011 mixed_01101011

private theorem check_01101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01101011) (cross:=mixed_01101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01101011) (ps:=profiles) box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt161 pt141 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw300,pw18,pw170] (by decide +kernel) (gx:=gap65Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_0110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110101 :=
  adaptiveCornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011010 :=
  adaptiveCornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw638 := cornerPower qLo qHi (4884653/16777216:ℚ) (1414622307657,1414622307678) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (3503955/16777216:ℚ) (835544769311,835544769328) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (11892563/16777216:ℚ) (5796104064376,5796104064400) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (20281171/16777216:ℚ) (13506982074232,13506982074262) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw61,pw176,![pw638,pw639,pw640,pw641]⟩

private def gap66Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw158.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw642 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_011011 : Fin 3 → ℚ := ![(4131947/4194304:ℚ), (-565635/4194304:ℚ), (-827227/4194304:ℚ)]

private def mixed_011011 : ℚ := (38683/131072:ℚ)

private def form_011011 : CornerBilinear := cornerBilinearOf 0 shift_011011 mixed_011011

private theorem check_011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011011) (cross:=mixed_011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011011) (ps:=profiles) box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt162 pt139 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw348,pw16,pw642] (by decide +kernel) (gx:=gap66Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_01101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw643 := cornerPower qLo qHi (4535179/8388608:ℚ) (3772799277645,3772799277672) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (3853429/8388608:ℚ) (2914286502195,2914286502222) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (12242037/8388608:ℚ) (18205115858317,18205115858393) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw0,pw176,![pw643,pw644,pw644,pw645]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw70.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := 4*(pw150.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw646 := cornerPower (2-qHi) (2-qLo) (32/55:ℚ) (7986893704408,7986893704457) (by decide +kernel)

private def shift_0111 : Fin 3 → ℚ := ![(1922415/2097152:ℚ), (8599/4194304:ℚ), (-2046585/8388608:ℚ)]

private def mixed_0111 : ℚ := (950315/4194304:ℚ)

private def form_0111 : CornerBilinear := cornerBilinearOf 0 shift_0111 mixed_0111

private theorem check_0111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0111) (cross:=mixed_0111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0111) (ps:=profiles) box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt163 pt137 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw215,pw119,pw646] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw647 := cornerPower qLo qHi (5809707/33554432:ℚ) (620725284245,620725284260) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (10967509/33554432:ℚ) (1699322517316,1699322517339) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (56141355/33554432:ℚ) (22609524076566,22609524076694) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw647,pw648,pw649,pw647]⟩

private def pw650 := cornerPower qLo qHi (38681/4194304:ℚ) (5947633677,5947633680) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (6252775/4194304:ℚ) (18830113527179,18830113527263) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (2058471/4194304:ℚ) (3236414038019,3236414038047) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw650,pw650,pw651,pw652]⟩

private def pw653 := cornerPower (2-qHi) (2-qLo) (16/27:ℚ) (8047950734647,8047950734695) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(15662639/16777216:ℚ), (1253317/8388608:ℚ), (1537291/4194304:ℚ)]

private def mixed_1000 : ℚ := (127017/524288:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt165 pt49 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw80,pw653,pw107] (by decide +kernel) (gx:=gap18Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw654 := cornerPower qLo qHi (2494339/33554432:ℚ) (162518641002,162518641009) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (5894269/33554432:ℚ) (635106006150,635106006165) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (44437379/33554432:ℚ) (15608570030219,15608570030269) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (19271555/33554432:ℚ) (4152298013373,4152298013400) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw61,pw150,![pw654,pw655,pw656,pw657]⟩

private def pw658 := cornerPower qLo qHi (277905/33554432:ℚ) (5015800116,5015800120) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (41665135/33554432:ℚ) (14093627003743,14093627003779) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (24887919/33554432:ℚ) (6227779024665,6227779024688) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw658,pw658,pw659,pw660]⟩

private def shift_100100 : Fin 3 → ℚ := ![(7970789/8388608:ℚ), (47883/262144:ℚ), (1979793/4194304:ℚ)]

private def mixed_100100 : ℚ := (163983/262144:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt167 pt74 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw261,pw642,pw57] (by decide +kernel) (gx:=gap14Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw661 := cornerPower qLo qHi (951133/33554432:ℚ) (35257931809,35257931813) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (3243171/33554432:ℚ) (246383536339,246383536348) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (38699869/33554432:ℚ) (12537289312502,12537289312524) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (26116957/33554432:ℚ) (6722220943120,6722220943141) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw150,pw69,![pw661,pw662,pw663,pw664]⟩

private def pw665 := cornerPower qLo qHi (65125/8388608:ℚ) (4527107333,4527107336) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (9372059/8388608:ℚ) (11920876803447,11920876803464) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (7274907/8388608:ℚ) (7979034253683,7979034253698) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw665,pw665,pw666,pw667]⟩

private def shift_10010100 : Fin 3 → ℚ := ![(4095301/4194304:ℚ), (602877/2097152:ℚ), (1021031/2097152:ℚ)]

private def mixed_10010100 : ℚ := (141321/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt169 pt94 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw326,pw93,pw18] (by decide +kernel) (gx:=gap25Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw668 := cornerPower qLo qHi (67227/8388608:ℚ) (4760876613,4760876616) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (457061/8388608:ℚ) (99324857074,99324857080) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (8980123/8388608:ℚ) (11140452222127,11140452222138) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (7407259/8388608:ℚ) (8210332015820,8210332015834) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw69,pw15,![pw668,pw669,pw670,pw671]⟩

private def pw672 := cornerPower qLo qHi (251427/33554432:ℚ) (4279755938,4279755941) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (35400157/33554432:ℚ) (10885760446490,10885760446499) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (31205853/33554432:ℚ) (8913571572486,8913571572496) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw672,pw672,pw673,pw674]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(16335239/16777216:ℚ), (34807/131072:ℚ), (718791/1048576:ℚ)]

private def mixed_1001010100 : ℚ := (249785/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt171 pt106 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw410,pw39,pw19] (by decide +kernel) (gx:=gap33Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw675 := cornerPower qLo qHi (29647/33554432:ℚ) (144507513,144507516) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (1018929/33554432:ℚ) (39323435121,39323435125) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (34632655/33554432:ℚ) (10514070348076,10514070348082) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (31486927/33554432:ℚ) (9041155671044,9041155671053) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw675,pw676,pw677,pw678]⟩

private def pw679 := cornerPower qLo qHi (15425/2097152:ℚ) (4155597670,4155597673) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (2147263/2097152:ℚ) (10381361547897,10381361547903) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (2016191/2097152:ℚ) (9395068161490,9395068161497) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw679,pw679,pw680,pw681]⟩

private def shift_100101010100 : Fin 3 → ℚ := ![(16514795/16777216:ℚ), (114503/262144:ℚ), (131731/262144:ℚ)]

private def mixed_100101010100 : ℚ := (18835/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 0 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt173 pt115 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw388,pw20,pw21] (by decide +kernel) (gx:=gap37Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def pw682 := cornerPower qLo qHi (43819/33554432:ℚ) (268429086,268429089) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (568107/33554432:ℚ) (15578463379,15578463383) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (34034901/33554432:ℚ) (10227900856706,10227900856711) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (32462037/33554432:ℚ) (9488936793542,9488936793548) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw17,pw287,![pw682,pw683,pw684,pw685]⟩

private def pw686 := cornerPower qLo qHi (15279/2097152:ℚ) (4093428563,4093428566) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (2114641/2097152:ℚ) (10132498466274,10132498466278) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (2049105/2097152:ℚ) (9639316704105,9639316704110) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw287,pw287,![pw686,pw686,pw687,pw688]⟩

private def shift_10010101010100 : Fin 3 → ℚ := ![(16672169/16777216:ℚ), (96595/131072:ℚ), (-38959/131072:ℚ)]

private def mixed_10010101010100 : ℚ := (-131691/4096:ℚ)

private def form_10010101010100 : CornerBilinear := cornerBilinearOf 0 shift_10010101010100 mixed_10010101010100

private theorem check_10010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010100) (cross:=mixed_10010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010100) (ps:=profiles) box_10010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt175 pt122 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap41Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def box_100101010101010 : RayRectangle := box_10010101010101.half true false

private def box_1001010101010100 : RayRectangle := box_100101010101010.half false false

private def pw689 := cornerPower qLo qHi (127473/33554432:ℚ) (1458360994,1458360997) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (389617/33554432:ℚ) (8568800969,8568800972) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (33689103/33554432:ℚ) (10063687237517,10063687237521) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (32902671/33554432:ℚ) (9693890768902,9693890768907) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw287,pw475,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (121645/16777216:ℚ) (4062315086,4062315089) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (16786643/16777216:ℚ) (10008907256618,10008907256621) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (16524499/16777216:ℚ) (9762309437517,9762309437522) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw475,pw475,![pw693,pw693,pw694,pw695]⟩

private def shift_1001010101010100 : Fin 3 → ℚ := ![(16741987/16777216:ℚ), (8219/8192:ℚ), (-96403/65536:ℚ)]

private def mixed_1001010101010100 : ℚ := (-116249/1024:ℚ)

private def form_1001010101010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010100 mixed_1001010101010100

private theorem check_1001010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010100) (cross:=mixed_1001010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010100) (ps:=profiles) box_1001010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt177 pt125 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap43Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1001010101010101 : RayRectangle := box_100101010101010.half false true

private def box_10010101010101010 : RayRectangle := box_1001010101010101.half false false

private def pw696 := cornerPower qLo qHi (300873/33554432:ℚ) (5688537095,5688537098) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (169801/33554432:ℚ) (2297353354,2297353357) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (33515703/33554432:ℚ) (9981712315380,9981712315383) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (33122487/33554432:ℚ) (9796737919675,9796737919680) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw516,pw475,![pw696,pw697,pw698,pw699]⟩

private def shift_10010101010101010 : Fin 3 → ℚ := ![(16739885/16777216:ℚ), (64701/65536:ℚ), (-190053/131072:ℚ)]

private def mixed_10010101010101010 : ℚ := (-14187/128:ℚ)

private def form_10010101010101010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101010 mixed_10010101010101010

private theorem check_10010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101010) (cross:=mixed_10010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101010) (ps:=profiles) box_10010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt178 pt130 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap45Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_10010101010101011 : RayRectangle := box_1001010101010101.half false true

private def box_100101010101010110 : RayRectangle := box_10010101010101011.half true false

private def box_1001010101010101100 : RayRectangle := box_100101010101010110.half false false

private def pw700 := cornerPower qLo qHi (21039/4194304:ℚ) (2265505177,2265505180) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (4189649/4194304:ℚ) (9982415187065,9982415187068) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (4156881/4194304:ℚ) (9858953778614,9858953778617) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw700,pw700,pw701,pw702]⟩

private def pw703 := cornerPower qLo qHi (84627/16777216:ℚ) (2285634523,2285634526) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (51859/16777216:ℚ) (1051742303,1051742306) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (16758125/16777216:ℚ) (9981970520653,9981970520656) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (16659821/16777216:ℚ) (9889322815081,9889322815085) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw546,pw516,![pw703,pw704,pw705,pw706]⟩

private def shift_1001010101010101100 : Fin 3 → ℚ := ![(8369427/8388608:ℚ), (31835/32768:ℚ), (-33149/32768:ℚ)]

private def mixed_1001010101010101100 : ℚ := (-9/128:ℚ)

private def form_1001010101010101100 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010101100 mixed_1001010101010101100

private theorem check_1001010101010101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010101100) (cross:=mixed_1001010101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010101100) (ps:=profiles) box_1001010101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt180 pt134 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap47Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1001010101010101101 : RayRectangle := box_100101010101010110.half false true

private def box_10010101010101011010 : RayRectangle := box_1001010101010101101.half true false

private def pw707 := cornerPower qLo qHi (6451/2097152:ℚ) (1043685509,1043685512) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (2094797/2097152:ℚ) (9982207486344,9982207486348) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (2086605/2097152:ℚ) (9920406374349,9920406374352) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw707,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (104147/33554432:ℚ) (1058645595,1058645598) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (38611/33554432:ℚ) (219651232,219651236) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (33515821/33554432:ℚ) (9981768015760,9981768015764) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (33450285/33554432:ℚ) (9950850256145,9950850256148) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw176,pw546,![pw710,pw711,pw712,pw713]⟩

private def shift_10010101010101011010 : Fin 3 → ℚ := ![(8366993/8388608:ℚ), (26967/32768:ℚ), (-28149/32768:ℚ)]

private def mixed_10010101010101011010 : ℚ := (2435/32:ℚ)

private def form_10010101010101011010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101011010 mixed_10010101010101011010

private theorem check_10010101010101011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101011010) (cross:=mixed_10010101010101011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101011010) (ps:=profiles) box_10010101010101011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt182 pt135 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap48Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_10010101010101011011 : RayRectangle := box_1001010101010101101.half true true

private def pw714 := cornerPower qLo qHi (10637/2097152:ℚ) (2305743618,2305743621) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (2445/2097152:ℚ) (224258332,224258336) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (2094707/2097152:ℚ) (9981527749685,9981527749688) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (2086515/2097152:ℚ) (9919728193938,9919728193941) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw176,pw516,![pw714,pw715,pw716,pw717]⟩

private def shift_10010101010101011011 : Fin 3 → ℚ := ![(8369557/8388608:ℚ), (7961/8192:ℚ), (-33277/32768:ℚ)]

private def mixed_10010101010101011011 : ℚ := (-7/64:ℚ)

private def form_10010101010101011011 : CornerBilinear := cornerBilinearOf 0 shift_10010101010101011011 mixed_10010101010101011011

private theorem check_10010101010101011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010101011011) (cross:=mixed_10010101010101011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010101011011) (ps:=profiles) box_10010101010101011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt181 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap48Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_1001010101010101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101101 :=
  adaptiveCornerCheck_split box_1001010101010101101 true check_10010101010101011010 check_10010101010101011011

private theorem check_100101010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010110 :=
  adaptiveCornerCheck_split box_100101010101010110 false check_1001010101010101100 check_1001010101010101101

private def box_100101010101010111 : RayRectangle := box_10010101010101011.half true true

private def pw718 := cornerPower qLo qHi (302791/33554432:ℚ) (5746119958,5746119961) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (40647/33554432:ℚ) (238290080,238290083) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (33513785/33554432:ℚ) (9980806964265,9980806964268) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (33251641/33554432:ℚ) (9857352925951,9857352925955) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw176,pw475,![pw718,pw719,pw720,pw721]⟩

private def shift_100101010101010111 : Fin 3 → ℚ := ![(16739623/16777216:ℚ), (31847/32768:ℚ), (-67063/65536:ℚ)]

private def mixed_100101010101010111 : ℚ := (-19/128:ℚ)

private def form_100101010101010111 : CornerBilinear := cornerBilinearOf 0 shift_100101010101010111 mixed_100101010101010111

private theorem check_100101010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010101010111) (cross:=mixed_100101010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010101010111) (ps:=profiles) box_100101010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt180 pt179 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap46Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_10010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101011 :=
  adaptiveCornerCheck_split box_10010101010101011 true check_100101010101010110 check_100101010101010111

private theorem check_1001010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010101 :=
  adaptiveCornerCheck_split box_1001010101010101 false check_10010101010101010 check_10010101010101011

private theorem check_100101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101010 :=
  adaptiveCornerCheck_split box_100101010101010 false check_1001010101010100 check_1001010101010101

private def box_100101010101011 : RayRectangle := box_10010101010101.half true true

private def box_1001010101010110 : RayRectangle := box_100101010101011.half false false

private def pw722 := cornerPower qLo qHi (385317/33554432:ℚ) (8419396601,8419396604) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (123173/33554432:ℚ) (1381162693,1381162696) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (33693403/33554432:ℚ) (10065723207370,10065723207373) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (32906971/33554432:ℚ) (9695898802679,9695898802684) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw475,pw287,![pw722,pw723,pw724,pw725]⟩

private def shift_1001010101010110 : Fin 3 → ℚ := ![(4146293/4194304:ℚ), (40291/131072:ℚ), (-35991/131072:ℚ)]

private def mixed_1001010101010110 : ℚ := (-6259/256:ℚ)

private def form_1001010101010110 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010110 mixed_1001010101010110

private theorem check_1001010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010110) (cross:=mixed_1001010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010110) (ps:=profiles) box_1001010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt177 pt176 pt178 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap43Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_1001010101010111 : RayRectangle := box_100101010101011.half false true

private def pw726 := cornerPower qLo qHi (559783/33554432:ℚ) (15218236123,15218236127) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (35495/33554432:ℚ) (192226377,192226381) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (33518937/33554432:ℚ) (9983238924945,9983238924948) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (32994649/33554432:ℚ) (9736876540369,9736876540374) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw176,pw287,![pw726,pw727,pw728,pw729]⟩

private def shift_1001010101010111 : Fin 3 → ℚ := ![(16731417/16777216:ℚ), (23317/16384:ℚ), (-3935/4096:ℚ)]

private def mixed_1001010101010111 : ℚ := (-114965/1024:ℚ)

private def form_1001010101010111 : CornerBilinear := cornerBilinearOf 0 shift_1001010101010111 mixed_1001010101010111

private theorem check_1001010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010111) (cross:=mixed_1001010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010111) (ps:=profiles) box_1001010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt186 pt185 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap44Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_100101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101011 :=
  adaptiveCornerCheck_split box_100101010101011 false check_1001010101010110 check_1001010101010111

private theorem check_10010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010101 :=
  adaptiveCornerCheck_split box_10010101010101 true check_100101010101010 check_100101010101011

private theorem check_1001010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw730 := cornerPower qLo qHi (1001261/33554432:ℚ) (38248207505,38248207509) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (47315/33554432:ℚ) (303156224,303156227) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (33601747/33554432:ℚ) (10022358722571,10022358722574) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (32553171/33554432:ℚ) (9531193683399,9531193683405) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw176,pw17,![pw730,pw731,pw732,pw733]⟩

private def shift_1001010101011 : Fin 3 → ℚ := ![(16658911/16777216:ℚ), (246821/524288:ℚ), (-89667/131072:ℚ)]

private def mixed_1001010101011 : ℚ := (-238497/8192:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 0 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt175 pt174 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw22,pw21] (by decide +kernel) (gx:=gap38Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw734 := cornerPower qLo qHi (1719919/33554432:ℚ) (90160222693,90160222699) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (377233/33554432:ℚ) (8141151783,8141151787) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (33931665/33554432:ℚ) (10178773142919,10178773142924) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (31834513/33554432:ℚ) (9199854150622,9199854150630) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw176,pw15,![pw734,pw735,pw736,pw737]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(16494613/16777216:ℚ), (113813/262144:ℚ), (-97185/262144:ℚ)]

private def mixed_10010101011 : ℚ := (-27349/2048:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 0 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt172 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw20,pw21] (by decide +kernel) (gx:=gap34Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw738 := cornerPower qLo qHi (745825/8388608:ℚ) (215834301726,215834301734) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (302751/8388608:ℚ) (51704251924,51704251929) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (8691359/8388608:ℚ) (10578033004478,10578033004485) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (7642783/8388608:ℚ) (8627931686493,8627931686505) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw176,pw69,![pw738,pw739,pw740,pw741]⟩

private def shift_100101011 : Fin 3 → ℚ := ![(8160339/8388608:ℚ), (421149/1048576:ℚ), (-214805/1048576:ℚ)]

private def mixed_100101011 : ℚ := (-733973/131072:ℚ)

private def form_100101011 : CornerBilinear := cornerBilinearOf 0 shift_100101011 mixed_100101011

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011) (cross:=mixed_100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011) (ps:=profiles) box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt170 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw388,pw81,pw19] (by decide +kernel) (gx:=gap26Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw742 := cornerPower qLo qHi (5564667/33554432:ℚ) (579744695868,579744695882) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (2823941/33554432:ℚ) (197848556247,197848556255) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (36378373/33554432:ℚ) (11366367439783,11366367439796) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (27989765/33554432:ℚ) (7502105886747,7502105886764) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw176,pw150,![pw742,pw743,pw744,pw745]⟩

private def shift_1001011 : Fin 3 → ℚ := ![(16375283/16777216:ℚ), (201525/524288:ℚ), (-484215/2097152:ℚ)]

private def mixed_1001011 : ℚ := (-1352329/524288:ℚ)

private def form_1001011 : CornerBilinear := cornerBilinearOf 0 shift_1001011 mixed_1001011

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011) (cross:=mixed_1001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011) (ps:=profiles) box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt169 pt168 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw300,pw71,pw18] (by decide +kernel) (gx:=gap17Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw746 := cornerPower qLo qHi (1285473/4194304:ℚ) (1534504269107,1534504269129) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (811679/4194304:ℚ) (740431573608,740431573624) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (5005983/4194304:ℚ) (13236459107744,13236459107772) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (2908831/4194304:ℚ) (5598656439653,5598656439678) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw176,pw61,![pw746,pw747,pw748,pw749]⟩

private def shift_10011 : Fin 3 → ℚ := ![(7965833/8388608:ℚ), (561233/2097152:ℚ), (-524813/4194304:ℚ)]

private def mixed_10011 : ℚ := (-957665/1048576:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt166 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw256,pw348,pw586,pw57] (by decide +kernel) (gx:=gap68Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw750 := cornerPower qLo qHi (333731/33554432:ℚ) (6704170334,6704170337) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (66775133/33554432:ℚ) (29763884590820,29763884591041) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw750,pw750,pw751,pw750]⟩

private def pw752 := cornerPower qLo qHi (9724997/16777216:ℚ) (4213399752521,4213399752549) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (7052219/16777216:ℚ) (2531800360101,2531800360127) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (23829435/16777216:ℚ) (17439680992642,17439680992710) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw176,pw0,![pw752,pw753,pw754,pw753]⟩

private def gap69Cap : ℚ := 4*(pw61.cert.values.hi)

private theorem gap69 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_uniform pw61 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_101 : Fin 3 → ℚ := ![(7829821/8388608:ℚ), (3706497/16777216:ℚ), (-388801/4194304:ℚ)]

private def mixed_101 : ℚ := (-755693/2097152:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt193 pt192 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw210,pw578,pw119] (by decide +kernel) (gx:=gap69Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half false false

private def box_110000 : RayRectangle := box_11000.half true false

private def box_1100000 : RayRectangle := box_110000.half false false

private def box_11000000 : RayRectangle := box_1100000.half true false

private def box_110000000 : RayRectangle := box_11000000.half false false

private def box_1100000000 : RayRectangle := box_110000000.half true false

private def box_11000000000 : RayRectangle := box_1100000000.half false false

private def box_110000000000 : RayRectangle := box_11000000000.half true false

private def box_1100000000000 : RayRectangle := box_110000000000.half false false

private def box_11000000000000 : RayRectangle := box_1100000000000.half true false

private def box_110000000000000 : RayRectangle := box_11000000000000.half false false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half true false

private def box_11000000000000000 : RayRectangle := box_1100000000000000.half false false

private def box_110000000000000000 : RayRectangle := box_11000000000000000.half true false

private def box_1100000000000000000 : RayRectangle := box_110000000000000000.half false false

private def box_11000000000000000000 : RayRectangle := box_1100000000000000000.half true false

private def pt195 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw549,pw548,pw566,pw566]⟩

private def shift_11000000000000000000 : Fin 3 → ℚ := ![(8366993/8388608:ℚ), (-657/4096:ℚ), (-28149/32768:ℚ)]

private def mixed_11000000000000000000 : ℚ := (657/4:ℚ)

private def form_11000000000000000000 : CornerBilinear := cornerBilinearOf 0 shift_11000000000000000000 mixed_11000000000000000000

private theorem check_11000000000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000000000) (cross:=mixed_11000000000000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000000000) (ps:=profiles) box_11000000000000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt183 pt155 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap58Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_11000000000000000001 : RayRectangle := box_1100000000000000000.half true true

private def pt196 : CornerPoint qLo qHi := ⟨pw546,pw516,![pw557,pw556,pw558,pw559]⟩

private def shift_11000000000000000001 : Fin 3 → ℚ := ![(8369557/8388608:ℚ), (-1865/16384:ℚ), (-33277/32768:ℚ)]

private def mixed_11000000000000000001 : ℚ := (4493/32:ℚ)

private def form_11000000000000000001 : CornerBilinear := cornerBilinearOf 0 shift_11000000000000000001 mixed_11000000000000000001

private theorem check_11000000000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000000000001) (cross:=mixed_11000000000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000000000001) (ps:=profiles) box_11000000000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt183 pt184 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private theorem check_1100000000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000000000 :=
  adaptiveCornerCheck_split box_1100000000000000000 true check_11000000000000000000 check_11000000000000000001

private def box_1100000000000000001 : RayRectangle := box_110000000000000000.half false true

private def pt197 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw534,pw533,pw545,pw545]⟩

private def shift_1100000000000000001 : Fin 3 → ℚ := ![(16746367/16777216:ℚ), (-17637/32768:ℚ), (-10797/16384:ℚ)]

private def mixed_1100000000000000001 : ℚ := (315/32:ℚ)

private def form_1100000000000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000000001 mixed_1100000000000000001

private theorem check_1100000000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000000001) (cross:=mixed_1100000000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000000001) (ps:=profiles) box_1100000000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt196 pt156 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap59Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private theorem check_110000000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000000 :=
  adaptiveCornerCheck_split box_110000000000000000 false check_1100000000000000000 check_1100000000000000001

private def box_110000000000000001 : RayRectangle := box_11000000000000000.half true true

private def pt198 : CornerPoint qLo qHi := ⟨pw516,pw475,![pw542,pw541,pw543,pw544]⟩

private def shift_110000000000000001 : Fin 3 → ℚ := ![(16739623/16777216:ℚ), (-2799/4096:ℚ), (-67063/65536:ℚ)]

private def mixed_110000000000000001 : ℚ := (42649/256:ℚ)

private def form_110000000000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000000000001 mixed_110000000000000001

private theorem check_110000000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000001) (cross:=mixed_110000000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000001) (ps:=profiles) box_110000000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt185 pt197 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap57Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_11000000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000000 :=
  adaptiveCornerCheck_split box_11000000000000000 true check_110000000000000000 check_110000000000000001

private def box_11000000000000001 : RayRectangle := box_1100000000000000.half false true

private def box_110000000000000010 : RayRectangle := box_11000000000000001.half true false

private def pt199 : CornerPoint qLo qHi := ⟨pw475,pw516,![pw542,pw541,pw544,pw543]⟩

private def shift_110000000000000010 : Fin 3 → ℚ := ![(16751761/16777216:ℚ), (-10167/16384:ℚ), (-28461/32768:ℚ)]

private def mixed_110000000000000010 : ℚ := (8127/128:ℚ)

private def form_110000000000000010 : CornerBilinear := cornerBilinearOf 0 shift_110000000000000010 mixed_110000000000000010

private theorem check_110000000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000010) (cross:=mixed_110000000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000010) (ps:=profiles) box_110000000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt197 pt157 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap60Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_110000000000000011 : RayRectangle := box_11000000000000001.half true true

private def pt200 : CornerPoint qLo qHi := ⟨pw475,pw475,![pw531,pw530,pw532,pw532]⟩

private def shift_110000000000000011 : Fin 3 → ℚ := ![(8362329/8388608:ℚ), (-29819/65536:ℚ), (-29819/65536:ℚ)]

private def mixed_110000000000000011 : ℚ := (5405/256:ℚ)

private def form_110000000000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000000000011 mixed_110000000000000011

private theorem check_110000000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000000011) (cross:=mixed_110000000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000000011) (ps:=profiles) box_110000000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt197 pt198 pt199 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap60Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_11000000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000001 :=
  adaptiveCornerCheck_split box_11000000000000001 true check_110000000000000010 check_110000000000000011

private theorem check_1100000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000000 :=
  adaptiveCornerCheck_split box_1100000000000000 false check_11000000000000000 check_11000000000000001

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pt201 : CornerPoint qLo qHi := ⟨pw475,pw287,![pw513,pw512,pw515,pw514]⟩

private def shift_1100000000000001 : Fin 3 → ℚ := ![(16731417/16777216:ℚ), (-74383/131072:ℚ), (-3935/4096:ℚ)]

private def mixed_1100000000000001 : ℚ := (5993/64:ℚ)

private def form_1100000000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000001 mixed_1100000000000001

private theorem check_1100000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000001) (cross:=mixed_1100000000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000001) (ps:=profiles) box_1100000000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt187 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap56Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_110000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000000 :=
  adaptiveCornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def box_1100000000000010 : RayRectangle := box_110000000000001.half true false

private def pt202 : CornerPoint qLo qHi := ⟨pw287,pw475,![pw513,pw512,pw514,pw515]⟩

private def shift_1100000000000010 : Fin 3 → ℚ := ![(16713847/16777216:ℚ), (-21711/65536:ℚ), (-56813/131072:ℚ)]

private def mixed_1100000000000010 : ℚ := (6695/512:ℚ)

private def form_1100000000000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000010 mixed_1100000000000010

private theorem check_1100000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000010) (cross:=mixed_1100000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000010) (ps:=profiles) box_1100000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt200 pt158 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap61Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_1100000000000011 : RayRectangle := box_110000000000001.half true true

private def pt203 : CornerPoint qLo qHi := ⟨pw287,pw287,![pw506,pw505,pw507,pw507]⟩

private def shift_1100000000000011 : Fin 3 → ℚ := ![(16692985/16777216:ℚ), (-35951/131072:ℚ), (-35951/131072:ℚ)]

private def mixed_1100000000000011 : ℚ := (5919/1024:ℚ)

private def form_1100000000000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000011 mixed_1100000000000011

private theorem check_1100000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000011) (cross:=mixed_1100000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000011) (ps:=profiles) box_1100000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt200 pt201 pt202 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw21] (by decide +kernel) (gx:=gap61Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_110000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000001 :=
  adaptiveCornerCheck_split box_110000000000001 true check_1100000000000010 check_1100000000000011

private theorem check_11000000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000000 :=
  adaptiveCornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def box_110000000000010 : RayRectangle := box_11000000000001.half false false

private def pw755 := cornerPower qLo qHi (1109369/33554432:ℚ) (44997402748,44997402753) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (201351/33554432:ℚ) (3009792086,3009792089) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (33493639/33554432:ℚ) (9971299304583,9971299304586) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (32707207/33554432:ℚ) (9602774304499,9602774304505) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw475,pw17,![pw755,pw756,pw757,pw758]⟩

private def shift_110000000000010 : Fin 3 → ℚ := ![(16658911/16777216:ℚ), (105911/65536:ℚ), (-89667/131072:ℚ)]

private def mixed_110000000000010 : ℚ := (-94429/2048:ℚ)

private def form_110000000000010 : CornerBilinear := cornerBilinearOf 0 shift_110000000000010 mixed_110000000000010

private theorem check_110000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000010) (cross:=mixed_110000000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000010) (ps:=profiles) box_110000000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt188 pt201 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw22,pw21] (by decide +kernel) (gx:=gap56Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private def box_110000000000011 : RayRectangle := box_11000000000001.half false true

private def pw759 := cornerPower qLo qHi (553127/16777216:ℚ) (44797309926,44797309930) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (233305/16777216:ℚ) (11403763627,11403763630) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (16748377/16777216:ℚ) (9972769172373,9972769172376) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (16486233/16777216:ℚ) (9726502928259,9726502928263) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw287,pw17,![pw759,pw760,pw761,pw762]⟩

private def shift_110000000000011 : Fin 3 → ℚ := ![(8526573/8388608:ℚ), (-182413/131072:ℚ), (-432063/262144:ℚ)]

private def mixed_110000000000011 : ℚ := (39575/512:ℚ)

private def form_110000000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000000011 mixed_110000000000011

private theorem check_110000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000011) (cross:=mixed_110000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000011) (ps:=profiles) box_110000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt201 pt204 pt203 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw21,pw21] (by decide +kernel) (gx:=gap61Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_11000000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000001 :=
  adaptiveCornerCheck_split box_11000000000001 false check_110000000000010 check_110000000000011

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def box_11000000000010 : RayRectangle := box_1100000000001.half true false

private def box_110000000000100 : RayRectangle := box_11000000000010.half true false

private def pt206 : CornerPoint qLo qHi := ⟨pw17,pw475,![pw509,pw508,pw510,pw511]⟩

private def shift_110000000000100 : Fin 3 → ℚ := ![(16681143/16777216:ℚ), (-13535/65536:ℚ), (-19741/65536:ℚ)]

private def mixed_110000000000100 : ℚ := (9449/2048:ℚ)

private def form_110000000000100 : CornerBilinear := cornerBilinearOf 0 shift_110000000000100 mixed_110000000000100

private theorem check_110000000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000100) (cross:=mixed_110000000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000100) (ps:=profiles) box_110000000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt202 pt159 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap62Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_110000000000101 : RayRectangle := box_11000000000010.half true true

private def pt207 : CornerPoint qLo qHi := ⟨pw17,pw287,![pw485,pw484,pw486,pw487]⟩

private def shift_110000000000101 : Fin 3 → ℚ := ![(16671707/16777216:ℚ), (-791/4096:ℚ), (-15023/65536:ℚ)]

private def mixed_110000000000101 : ℚ := (5933/2048:ℚ)

private def form_110000000000101 : CornerBilinear := cornerBilinearOf 0 shift_110000000000101 mixed_110000000000101

private theorem check_110000000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000000101) (cross:=mixed_110000000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000000101) (ps:=profiles) box_110000000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt202 pt203 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw445,pw445,pw21,pw22] (by decide +kernel) (gx:=gap62Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private theorem check_11000000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000010 :=
  adaptiveCornerCheck_split box_11000000000010 true check_110000000000100 check_110000000000101

private def box_11000000000011 : RayRectangle := box_1100000000001.half true true

private def pt208 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw478,pw477,pw479,pw479]⟩

private def shift_11000000000011 : Fin 3 → ℚ := ![(16811087/16777216:ℚ), (-122767/262144:ℚ), (-12467/16384:ℚ)]

private def mixed_11000000000011 : ℚ := (84009/4096:ℚ)

private def form_11000000000011 : CornerBilinear := cornerBilinearOf 0 shift_11000000000011 mixed_11000000000011

private theorem check_11000000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000000011) (cross:=mixed_11000000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000000011) (ps:=profiles) box_11000000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt203 pt205 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw21,pw22] (by decide +kernel) (gx:=gap62Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_split box_1100000000001 true check_11000000000010 check_11000000000011

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def box_1100000000010 : RayRectangle := box_110000000001.half false false

private def pw763 := cornerPower qLo qHi (2043867/33554432:ℚ) (118522121274,118522121281) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (577573/33554432:ℚ) (15991878639,15991878643) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (33607717/33554432:ℚ) (10025181157740,10025181157743) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (32034853/33554432:ℚ) (9291786284785,9291786284792) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw287,pw15,![pw763,pw764,pw765,pw766]⟩

private def shift_1100000000010 : Fin 3 → ℚ := ![(16494613/16777216:ℚ), (188053/131072:ℚ), (-97185/262144:ℚ)]

private def mixed_1100000000010 : ℚ := (-218955/8192:ℚ)

private def form_1100000000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000000010 mixed_1100000000010

private theorem check_1100000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000010) (cross:=mixed_1100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000010) (ps:=profiles) box_1100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt189 pt205 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw22,pw21] (by decide +kernel) (gx:=gap55Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_1100000000011 : RayRectangle := box_110000000001.half false true

private def pw767 := cornerPower qLo qHi (1094873/16777216:ℚ) (132207152795,132207152802) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (477991/16777216:ℚ) (35543252588,35543252592) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (16730919/16777216:ℚ) (9956298016565,9956298016568) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (16206631/16777216:ℚ) (9466349348017,9466349348024) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw767,pw768,pw769,pw770]⟩

private def shift_1100000000011 : Fin 3 → ℚ := ![(8448241/8388608:ℚ), (-25763/262144:ℚ), (-484339/524288:ℚ)]

private def mixed_1100000000011 : ℚ := (35507/4096:ℚ)

private def form_1100000000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000000011 mixed_1100000000011

private theorem check_1100000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000011) (cross:=mixed_1100000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000011) (ps:=profiles) box_1100000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt205 pt209 pt208 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw445,pw22,pw21] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_split box_110000000001 false check_1100000000010 check_1100000000011

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def box_1100000000100 : RayRectangle := box_110000000010.half true false

private def pt211 : CornerPoint qLo qHi := ⟨pw15,pw287,![pw481,pw480,pw482,pw483]⟩

private def shift_1100000000100 : Fin 3 → ℚ := ![(2080381/2097152:ℚ), (-70185/524288:ℚ), (-12633/65536:ℚ)]

private def mixed_1100000000100 : ℚ := (1471/1024:ℚ)

private def form_1100000000100 : CornerBilinear := cornerBilinearOf 0 shift_1100000000100 mixed_1100000000100

private theorem check_1100000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000100) (cross:=mixed_1100000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000100) (ps:=profiles) box_1100000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt207 pt160 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw445,pw21,pw22] (by decide +kernel) (gx:=gap63Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_1100000000101 : RayRectangle := box_110000000010.half true true

private def pt212 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw442,pw441,pw443,pw444]⟩

private def shift_1100000000101 : Fin 3 → ℚ := ![(2078939/2097152:ℚ), (-65959/524288:ℚ), (-9749/65536:ℚ)]

private def mixed_1100000000101 : ℚ := (3771/4096:ℚ)

private def form_1100000000101 : CornerBilinear := cornerBilinearOf 0 shift_1100000000101 mixed_1100000000101

private theorem check_1100000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000101) (cross:=mixed_1100000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000101) (ps:=profiles) box_1100000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt208 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw388,pw388,pw21,pw22] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel) hx hy)

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_split box_110000000010 true check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def box_1100000000110 : RayRectangle := box_110000000011.half false false

private def pt213 : CornerPoint qLo qHi := ⟨pw466,pw17,![pw472,pw471,pw473,pw474]⟩

private def pt214 : CornerPoint qLo qHi := ⟨pw466,pw15,![pw468,pw467,pw469,pw470]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw445.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw445 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000110 : Fin 3 → ℚ := ![(8746253/8388608:ℚ), (-323775/262144:ℚ), (-935899/524288:ℚ)]

private def mixed_1100000000110 : ℚ := (148397/4096:ℚ)

private def form_1100000000110 : CornerBilinear := cornerBilinearOf 0 shift_1100000000110 mixed_1100000000110

private theorem check_1100000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000110) (cross:=mixed_1100000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000110) (ps:=profiles) box_1100000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt208 pt210 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw388,pw21,pw21] (by decide +kernel) (gx:=gap70Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_1100000000111 : RayRectangle := box_110000000011.half false true

private def pt215 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw435,pw434,pw436,pw436]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw476.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw476 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000000111 : Fin 3 → ℚ := ![(2075627/2097152:ℚ), (-27945/262144:ℚ), (-28835/262144:ℚ)]

private def mixed_1100000000111 : ℚ := (4051/8192:ℚ)

private def form_1100000000111 : CornerBilinear := cornerBilinearOf 0 shift_1100000000111 mixed_1100000000111

private theorem check_1100000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000111) (cross:=mixed_1100000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000111) (ps:=profiles) box_1100000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt213 pt214 pt212 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw388,pw21,pw22] (by decide +kernel) (gx:=gap71Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_split box_110000000011 false check_1100000000110 check_1100000000111

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def box_11000000010 : RayRectangle := box_1100000001.half false false

private def pw771 := cornerPower qLo qHi (3571833/33554432:ℚ) (287114660473,287114660483) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (1671047/33554432:ℚ) (86133542361,86133542366) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (34176903/33554432:ℚ) (10295618964387,10295618964392) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (31031175/33554432:ℚ) (8834620008001,8834620008011) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw17,pw69,![pw771,pw772,pw773,pw774]⟩

private def shift_11000000010 : Fin 3 → ℚ := ![(8160339/8388608:ℚ), (173167/524288:ℚ), (-214805/1048576:ℚ)]

private def mixed_11000000010 : ℚ := (-59353/16384:ℚ)

private def form_11000000010 : CornerBilinear := cornerBilinearOf 0 shift_11000000010 mixed_11000000010

private theorem check_11000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000010) (cross:=mixed_11000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000010) (ps:=profiles) box_11000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt190 pt210 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw388,pw20,pw19] (by decide +kernel) (gx:=gap54Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_11000000011 : RayRectangle := box_1100000001.half false true

private def box_110000000110 : RayRectangle := box_11000000011.half true false

private def pw775 := cornerPower qLo qHi (2972677/33554432:ℚ) (214617452007,214617452015) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (1221627/33554432:ℚ) (52424958254,52424958259) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (33727483/33554432:ℚ) (10081864827714,10081864827718) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (31630331/33554432:ℚ) (9106506588879,9106506588887) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw17,pw401,![pw775,pw776,pw777,pw778]⟩

private def pw779 := cornerPower qLo qHi (3263931/33554432:ℚ) (248887913832,248887913842) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (1978949/33554432:ℚ) (112611142456,112611142462) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (33436229/33554432:ℚ) (9944223702374,9944223702378) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (32387653/33554432:ℚ) (9454497910831,9454497910837) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw15,pw401,![pw779,pw780,pw781,pw782]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw388.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000110 : Fin 3 → ℚ := ![(8196889/8388608:ℚ), (141921/262144:ℚ), (-241707/524288:ℚ)]

private def mixed_110000000110 : ℚ := (-2117/2048:ℚ)

private def form_110000000110 : CornerBilinear := cornerBilinearOf 0 shift_110000000110 mixed_110000000110

private theorem check_110000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000110) (cross:=mixed_110000000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000110) (ps:=profiles) box_110000000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt210 pt217 pt215 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw388,pw22,pw21] (by decide +kernel) (gx:=gap63Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000000111 : RayRectangle := box_11000000011.half true true

private def pw783 := cornerPower qLo qHi (4147121/33554432:ℚ) (363788529813,363788529824) (by decide +kernel)

private def pw784 := cornerPower qLo qHi (2144335/33554432:ℚ) (127888071477,127888071484) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (33601615/33554432:ℚ) (10022296320283,10022296320286) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (31504463/33554432:ℚ) (9049137711594,9049137711603) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw15,pw69,![pw783,pw784,pw785,pw786]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw410.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw410 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110000000111 : Fin 3 → ℚ := ![(15041159/16777216:ℚ), (67821/32768:ℚ), (104583/262144:ℚ)]

private def mixed_110000000111 : ℚ := (-142017/8192:ℚ)

private def form_110000000111 : CornerBilinear := cornerBilinearOf 0 shift_110000000111 mixed_110000000111

private theorem check_110000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000111) (cross:=mixed_110000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000111) (ps:=profiles) box_110000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt217 pt216 pt218 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw410,pw22,pw19] (by decide +kernel) (gx:=gap63Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_11000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000011 :=
  adaptiveCornerCheck_split box_11000000011 true check_110000000110 check_110000000111

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_split box_1100000001 false check_11000000010 check_11000000011

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def box_11000000100 : RayRectangle := box_1100000010.half true false

private def pt220 : CornerPoint qLo qHi := ⟨pw69,pw17,![pw438,pw437,pw439,pw440]⟩

private def shift_11000000100 : Fin 3 → ℚ := ![(4148719/4194304:ℚ), (-46099/524288:ℚ), (-66115/524288:ℚ)]

private def mixed_11000000100 : ℚ := (15207/32768:ℚ)

private def form_11000000100 : CornerBilinear := cornerBilinearOf 0 shift_11000000100 mixed_11000000100

private theorem check_11000000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000100) (cross:=mixed_11000000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000100) (ps:=profiles) box_11000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt212 pt161 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw410,pw410,pw21,pw20] (by decide +kernel) (gx:=gap64Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel) hx hy)

private def box_11000000101 : RayRectangle := box_1100000010.half true true

private def pt221 : CornerPoint qLo qHi := ⟨pw69,pw15,![pw385,pw384,pw386,pw387]⟩

private def shift_11000000101 : Fin 3 → ℚ := ![(2072505/2097152:ℚ), (-21701/262144:ℚ), (-51279/524288:ℚ)]

private def mixed_11000000101 : ℚ := (9813/32768:ℚ)

private def form_11000000101 : CornerBilinear := cornerBilinearOf 0 shift_11000000101 mixed_11000000101

private theorem check_11000000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000000101) (cross:=mixed_11000000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000000101) (ps:=profiles) box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt212 pt215 pt220 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw410,pw21,pw20] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_split box_1100000010 true check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def box_11000000110 : RayRectangle := box_1100000011.half false false

private def box_110000001100 : RayRectangle := box_11000000110.half true false

private def pt222 : CornerPoint qLo qHi := ⟨pw401,pw15,![pw427,pw426,pw428,pw429]⟩

private def pt223 : CornerPoint qLo qHi := ⟨pw401,pw401,![pw424,pw423,pw425,pw425]⟩

private def shift_110000001100 : Fin 3 → ℚ := ![(2251073/2097152:ℚ), (-523561/524288:ℚ), (-763519/524288:ℚ)]

private def mixed_110000001100 : ℚ := (121985/8192:ℚ)

private def form_110000001100 : CornerBilinear := cornerBilinearOf 0 shift_110000001100 mixed_110000001100

private theorem check_110000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001100) (cross:=mixed_110000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001100) (ps:=profiles) box_110000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt215 pt218 pt222 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw410,pw21,pw22] (by decide +kernel) (gx:=gap72Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000001101 : RayRectangle := box_11000000110.half true true

private def pw787 := cornerPower qLo qHi (2168391/16777216:ℚ) (390508396143,390508396155) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (1501625/16777216:ℚ) (218126400080,218126400089) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (16705977/16777216:ℚ) (9932783345143,9932783345147) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (16181689/16777216:ℚ) (9443268887172,9443268887178) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw401,pw69,![pw787,pw788,pw789,pw790]⟩

private def shift_110000001101 : Fin 3 → ℚ := ![(17552401/16777216:ℚ), (-170485/524288:ℚ), (-305729/262144:ℚ)]

private def mixed_110000001101 : ℚ := (63139/8192:ℚ)

private def form_110000001101 : CornerBilinear := cornerBilinearOf 0 shift_110000001101 mixed_110000001101

private theorem check_110000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001101) (cross:=mixed_110000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001101) (ps:=profiles) box_110000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt218 pt219 pt223 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw410,pw22,pw21] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_11000000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000110 :=
  adaptiveCornerCheck_split box_11000000110 true check_110000001100 check_110000001101

private def box_11000000111 : RayRectangle := box_1100000011.half false true

private def box_110000001110 : RayRectangle := box_11000000111.half true false

private def pt225 : CornerPoint qLo qHi := ⟨pw69,pw401,![pw420,pw419,pw421,pw422]⟩

private def shift_110000001110 : Fin 3 → ℚ := ![(8275217/8388608:ℚ), (-37511/524288:ℚ), (-10135/131072:ℚ)]

private def mixed_110000001110 : ℚ := (2977/16384:ℚ)

private def form_110000001110 : CornerBilinear := cornerBilinearOf 0 shift_110000001110 mixed_110000001110

private theorem check_110000001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001110) (cross:=mixed_110000001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001110) (ps:=profiles) box_110000001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt222 pt223 pt221 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw300,pw300,pw21,pw22] (by decide +kernel) (gx:=gap73Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel) hx hy)

private def box_110000001111 : RayRectangle := box_11000000111.half true true

private def pt226 : CornerPoint qLo qHi := ⟨pw69,pw69,![pw378,pw377,pw379,pw379]⟩

private def shift_110000001111 : Fin 3 → ℚ := ![(18983899/16777216:ℚ), (-647651/524288:ℚ), (-851695/524288:ℚ)]

private def mixed_110000001111 : ℚ := (206357/16384:ℚ)

private def form_110000001111 : CornerBilinear := cornerBilinearOf 0 shift_110000001111 mixed_110000001111

private theorem check_110000001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000001111) (cross:=mixed_110000001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000001111) (ps:=profiles) box_110000001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt223 pt224 pt225 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw369,pw300,pw21,pw22] (by decide +kernel) (gx:=gap73Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private theorem check_11000000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000111 :=
  adaptiveCornerCheck_split box_11000000111 true check_110000001110 check_110000001111

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_split box_1100000011 false check_11000000110 check_11000000111

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw791 := cornerPower qLo qHi (6523009/33554432:ℚ) (745784133992,745784134008) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (3962751/33554432:ℚ) (338490212029,338490212040) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (35420031/33554432:ℚ) (10895448335673,10895448335682) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (29128575/33554432:ℚ) (7991618052488,7991618052503) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw15,pw150,![pw791,pw792,pw793,pw794]⟩

private def shift_110000010 : Fin 3 → ℚ := ![(16375283/16777216:ℚ), (-80181/262144:ℚ), (-484215/2097152:ℚ)]

private def mixed_110000010 : ℚ := (205479/131072:ℚ)

private def form_110000010 : CornerBilinear := cornerBilinearOf 0 shift_110000010 mixed_110000010

private theorem check_110000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000010) (cross:=mixed_110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000010) (ps:=profiles) box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt191 pt219 pt227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw300,pw39,pw19] (by decide +kernel) (gx:=gap53Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def box_1100000110 : RayRectangle := box_110000011.half true false

private def box_11000001100 : RayRectangle := box_1100000110.half false false

private def pw795 := cornerPower qLo qHi (2649987/16777216:ℚ) (536649035376,536649035390) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (1544317/16777216:ℚ) (228036879999,228036880008) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (17272957/16777216:ℚ) (10472363234077,10472363234084) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (15175805/16777216:ℚ) (8529942480883,8529942480895) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw15,pw317,![pw795,pw796,pw797,pw798]⟩

private def pw799 := cornerPower qLo qHi (2926749/16777216:ℚ) (628157262936,628157262950) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (1791843/16777216:ℚ) (288626245645,288626245655) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (16996195/16777216:ℚ) (10207660245761,10207660245766) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (15423331/16777216:ℚ) (8751505076941,8751505076952) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw401,pw317,![pw799,pw800,pw801,pw802]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw300.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000001100 : Fin 3 → ℚ := ![(13859671/16777216:ℚ), (1062353/524288:ℚ), (623449/1048576:ℚ)]

private def mixed_11000001100 : ℚ := (-363863/32768:ℚ)

private def form_11000001100 : CornerBilinear := cornerBilinearOf 0 shift_11000001100 mixed_11000001100

private theorem check_11000001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001100) (cross:=mixed_11000001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001100) (ps:=profiles) box_11000001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt219 pt228 pt224 pt229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw300,pw22,pw19] (by decide +kernel) (gx:=gap72Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_11000001101 : RayRectangle := box_1100000110.half false true

private def pw803 := cornerPower qLo qHi (6401767/33554432:ℚ) (723933516910,723933516926) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (4083993/33554432:ℚ) (355050745359,355050745369) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (33444121/33554432:ℚ) (9947944102428,9947944102432) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (31346969/33554432:ℚ) (8977542790501,8977542790510) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw69,pw317,![pw803,pw804,pw805,pw806]⟩

private def shift_11000001101 : Fin 3 → ℚ := ![(15302851/16777216:ℚ), (581293/524288:ℚ), (68567/524288:ℚ)]

private def mixed_11000001101 : ℚ := (-100879/16384:ℚ)

private def form_11000001101 : CornerBilinear := cornerBilinearOf 0 shift_11000001101 mixed_11000001101

private theorem check_11000001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001101) (cross:=mixed_11000001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001101) (ps:=profiles) box_11000001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt224 pt229 pt226 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw300,pw22,pw21] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private theorem check_1100000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000110 :=
  adaptiveCornerCheck_split box_1100000110 false check_11000001100 check_11000001101

private def box_1100000111 : RayRectangle := box_110000011.half true true

private def pw807 := cornerPower qLo qHi (940071/4194304:ℚ) (934475771712,934475771730) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (632793/4194304:ℚ) (499016141883,499016141896) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (4302809/4194304:ℚ) (10413114974057,10413114974063) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (3778521/4194304:ℚ) (8475022661448,8475022661461) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw69,pw150,![pw807,pw808,pw809,pw810]⟩

private def gap75Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw326.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100000111 : Fin 3 → ℚ := ![(8280421/8388608:ℚ), (-365919/1048576:ℚ), (-278693/1048576:ℚ)]

private def mixed_1100000111 : ℚ := (52117/32768:ℚ)

private def form_1100000111 : CornerBilinear := cornerBilinearOf 0 shift_1100000111 mixed_1100000111

private theorem check_1100000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000111) (cross:=mixed_1100000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000111) (ps:=profiles) box_1100000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt228 pt227 pt230 pt231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw369,pw20,pw18] (by decide +kernel) (gx:=gap64Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private theorem check_110000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000011 :=
  adaptiveCornerCheck_split box_110000011 true check_1100000110 check_1100000111

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pt232 : CornerPoint qLo qHi := ⟨pw150,pw15,![pw381,pw380,pw382,pw383]⟩

private def shift_110000100 : Fin 3 → ℚ := ![(16858807/16777216:ℚ), (-448327/2097152:ℚ), (-414199/1048576:ℚ)]

private def mixed_110000100 : ℚ := (346845/131072:ℚ)

private def form_110000100 : CornerBilinear := cornerBilinearOf 0 shift_110000100 mixed_110000100

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100) (cross:=mixed_110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100) (ps:=profiles) box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt221 pt162 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw326,pw369,pw19,pw81] (by decide +kernel) (gx:=gap65Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pt233 : CornerPoint qLo qHi := ⟨pw150,pw69,![pw302,pw301,pw303,pw304]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(16512269/16777216:ℚ), (-28561/524288:ℚ), (-67661/1048576:ℚ)]

private def mixed_110000101 : ℚ := (6381/65536:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt221 pt226 pt232 pt233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw326,pw21,pw39] (by decide +kernel) (gx:=gap65Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def box_110000110 : RayRectangle := box_11000011.half false false

private def box_1100001100 : RayRectangle := box_110000110.half true false

private def box_11000011000 : RayRectangle := box_1100001100.half false false

private def pt234 : CornerPoint qLo qHi := ⟨pw360,pw69,![pw366,pw365,pw367,pw368]⟩

private def pw811 := cornerPower qLo qHi (810319/4194304:ℚ) (738466197890,738466197906) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (631473/4194304:ℚ) (497367293493,497367293506) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (4170417/4194304:ℚ) (9909885202317,9909885202320) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (4039345/4194304:ℚ) (9420794198283,9420794198290) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw360,pw317,![pw811,pw812,pw813,pw814]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw300.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw300 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011000 : Fin 3 → ℚ := ![(21468247/16777216:ℚ), (-120007/65536:ℚ), (-1270655/524288:ℚ)]

private def mixed_11000011000 : ℚ := (467853/32768:ℚ)

private def form_11000011000 : CornerBilinear := cornerBilinearOf 0 shift_11000011000 mixed_11000011000

private theorem check_11000011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011000) (cross:=mixed_11000011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011000) (ps:=profiles) box_11000011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt226 pt230 pt234 pt235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw369,pw21,pw22] (by decide +kernel) (gx:=gap76Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_11000011001 : RayRectangle := box_1100001100.half false true

private def pt236 : CornerPoint qLo qHi := ⟨pw317,pw69,![pw353,pw352,pw354,pw355]⟩

private def pt237 : CornerPoint qLo qHi := ⟨pw317,pw317,![pw350,pw349,pw351,pw351]⟩

private def gap77Cap : ℚ := cornerBlendUpper qHi (5/32:ℚ) (3/16:ℚ) pw369.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw369 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011001 : Fin 3 → ℚ := ![(18383217/16777216:ℚ), (-171525/262144:ℚ), (-1002785/1048576:ℚ)]

private def mixed_11000011001 : ℚ := (40037/8192:ℚ)

private def form_11000011001 : CornerBilinear := cornerBilinearOf 0 shift_11000011001 mixed_11000011001

private theorem check_11000011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011001) (cross:=mixed_11000011001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011001) (ps:=profiles) box_11000011001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt234 pt235 pt236 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw348,pw326,pw21,pw22] (by decide +kernel) (gx:=gap77Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private theorem check_1100001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001100 :=
  adaptiveCornerCheck_split box_1100001100 false check_11000011000 check_11000011001

private def box_1100001101 : RayRectangle := box_110000110.half true true

private def pw815 := cornerPower qLo qHi (4296803/16777216:ℚ) (1154454112230,1154454112249) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (3043229/16777216:ℚ) (668239526954,668239526969) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (16674717/16777216:ℚ) (9903341214303,9903341214307) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (15626141/16777216:ℚ) (8934600296810,8934600296820) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw317,pw150,![pw815,pw816,pw817,pw818]⟩

private def shift_1100001101 : Fin 3 → ℚ := ![(689691/1048576:ℚ), (1198487/524288:ℚ), (1140493/1048576:ℚ)]

private def mixed_1100001101 : ℚ := (-605359/65536:ℚ)

private def form_1100001101 : CornerBilinear := cornerBilinearOf 0 shift_1100001101 mixed_1100001101

private theorem check_1100001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001101) (cross:=mixed_1100001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001101) (ps:=profiles) box_1100001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt230 pt231 pt237 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw326,pw22,pw21] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private theorem check_110000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000110 :=
  adaptiveCornerCheck_split box_110000110 true check_1100001100 check_1100001101

private def box_110000111 : RayRectangle := box_11000011.half false true

private def box_1100001110 : RayRectangle := box_110000111.half true false

private def pt239 : CornerPoint qLo qHi := ⟨pw150,pw317,![pw341,pw340,pw342,pw343]⟩

private def shift_1100001110 : Fin 3 → ℚ := ![(16472763/16777216:ℚ), (-24641/524288:ℚ), (-13349/262144:ℚ)]

private def mixed_1100001110 : ℚ := (3833/65536:ℚ)

private def form_1100001110 : CornerBilinear := cornerBilinearOf 0 shift_1100001110 mixed_1100001110

private theorem check_1100001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100001110) (cross:=mixed_1100001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100001110) (ps:=profiles) box_1100001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt236 pt237 pt233 pt239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw158,pw348,pw21,pw20] (by decide +kernel) (gx:=gap75Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel) hx hy)

private def box_1100001111 : RayRectangle := box_110000111.half true true

private def box_11000011110 : RayRectangle := box_1100001111.half false false

private def pt240 : CornerPoint qLo qHi := ⟨pw335,pw317,![pw345,pw344,pw346,pw347]⟩

private def pw819 := cornerPower qLo qHi (8631437/33554432:ℚ) (1162519523808,1162519523828) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (7097203/33554432:ℚ) (852481526890,852481526907) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (33311603/33554432:ℚ) (9885541380439,9885541380442) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (32263027/33554432:ℚ) (9396901247298,9396901247305) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw335,pw150,![pw819,pw820,pw821,pw822]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw326.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw326 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011110 : Fin 3 → ℚ := ![(6861621/4194304:ℚ), (-1536751/524288:ℚ), (-927599/262144:ℚ)]

private def mixed_11000011110 : ℚ := (252901/16384:ℚ)

private def form_11000011110 : CornerBilinear := cornerBilinearOf 0 shift_11000011110 mixed_11000011110

private theorem check_11000011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011110) (cross:=mixed_11000011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011110) (ps:=profiles) box_11000011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt237 pt238 pt240 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw348,pw21,pw21] (by decide +kernel) (gx:=gap78Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_11000011111 : RayRectangle := box_1100001111.half false true

private def pt242 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw290,pw289,pw291,pw291]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw348.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw348 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000011111 : Fin 3 → ℚ := ![(9826111/8388608:ℚ), (-423285/524288:ℚ), (-1114425/1048576:ℚ)]

private def mixed_11000011111 : ℚ := (134949/32768:ℚ)

private def form_11000011111 : CornerBilinear := cornerBilinearOf 0 shift_11000011111 mixed_11000011111

private theorem check_11000011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011111) (cross:=mixed_11000011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011111) (ps:=profiles) box_11000011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt240 pt241 pt239 pt242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw288,pw158,pw21,pw22] (by decide +kernel) (gx:=gap79Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private theorem check_1100001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001111 :=
  adaptiveCornerCheck_split box_1100001111 false check_11000011110 check_11000011111

private theorem check_110000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000111 :=
  adaptiveCornerCheck_split box_110000111 true check_1100001110 check_1100001111

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_split box_11000011 false check_110000110 check_110000111

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw823 := cornerPower qLo qHi (12523203/33554432:ℚ) (2096917838756,2096917838781) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (8448317/33554432:ℚ) (1123672240414,1123672240434) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (37808445/33554432:ℚ) (12082665460493,12082665460511) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (25225533/33554432:ℚ) (6362210371121,6362210371144) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw69,pw61,![pw823,pw824,pw825,pw826]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(7965833/8388608:ℚ), (424769/2097152:ℚ), (-524813/4194304:ℚ)]

private def mixed_1100010 : ℚ := (-141759/262144:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt191 pt192 pt231 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw288,pw175,pw38] (by decide +kernel) (gx:=gap52Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def box_110001100 : RayRectangle := box_11000110.half false false

private def pw827 := cornerPower qLo qHi (2526753/8388608:ℚ) (1492908092259,1492908092281) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (1667551/8388608:ℚ) (772632960755,772632960771) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (9007583/8388608:ℚ) (11194493814978,11194493814990) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (6910431/8388608:ℚ) (7354790455727,7354790455745) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw69,pw160,![pw827,pw828,pw829,pw830]⟩

private def pw831 := cornerPower qLo qHi (10791231/33554432:ℚ) (1656236742325,1656236742348) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (8083137/33554432:ℚ) (1047668308999,1047668309018) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (35346113/33554432:ℚ) (10859431950160,10859431950169) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (29054657/33554432:ℚ) (7959499045709,7959499045724) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw317,pw160,![pw831,pw832,pw833,pw834]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw158.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110001100 : Fin 3 → ℚ := ![(2266361/2097152:ℚ), (-200525/262144:ℚ), (-633465/1048576:ℚ)]

private def mixed_110001100 : ℚ := (388819/131072:ℚ)

private def form_110001100 : CornerBilinear := cornerBilinearOf 0 shift_110001100 mixed_110001100

private theorem check_110001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110001100) (cross:=mixed_110001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110001100) (ps:=profiles) box_110001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt231 pt244 pt238 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw158,pw39,pw18] (by decide +kernel) (gx:=gap74Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_110001101 : RayRectangle := box_11000110.half false true

private def box_1100011010 : RayRectangle := box_110001101.half true false

private def pw835 := cornerPower qLo qHi (2423769/8388608:ℚ) (1397623909779,1397623909800) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (1770535/8388608:ℚ) (849615643851,849615643868) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (8586279/8388608:ℚ) (10376049806394,10376049806400) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (7537703/8388608:ℚ) (8440673452533,8440673452546) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw317,pw247,![pw835,pw836,pw837,pw838]⟩

private def pw839 := cornerPower qLo qHi (2687631/8388608:ℚ) (1646345295076,1646345295099) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (2030961/8388608:ℚ) (1056043037452,1056043037471) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (8322417/8388608:ℚ) (9875226174594,9875226174598) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (7798129/8388608:ℚ) (8907534331028,8907534331038) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw150,pw247,![pw839,pw840,pw841,pw842]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw158.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100011010 : Fin 3 → ℚ := ![(3304117/8388608:ℚ), (380291/131072:ℚ), (888313/524288:ℚ)]

private def mixed_1100011010 : ℚ := (-38115/4096:ℚ)

private def form_1100011010 : CornerBilinear := cornerBilinearOf 0 shift_1100011010 mixed_1100011010

private theorem check_1100011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011010) (cross:=mixed_1100011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011010) (ps:=profiles) box_1100011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt238 pt246 pt242 pt247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw158,pw22,pw21] (by decide +kernel) (gx:=gap75Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1100011011 : RayRectangle := box_110001101.half true true

private def pw843 := cornerPower qLo qHi (2960353/8388608:ℚ) (1918880453874,1918880453898) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (2282527/8388608:ℚ) (1270755342362,1270755342382) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (8573983/8388608:ℚ) (10352508643101,10352508643107) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (7525407/8388608:ℚ) (8418860541958,8418860541971) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw150,pw160,![pw843,pw844,pw845,pw846]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw256.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw256 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100011011 : Fin 3 → ℚ := ![(1976033/2097152:ℚ), (-33207/1048576:ℚ), (-15845/262144:ℚ)]

private def mixed_1100011011 : ℚ := (5267/65536:ℚ)

private def form_1100011011 : CornerBilinear := cornerBilinearOf 0 shift_1100011011 mixed_1100011011

private theorem check_1100011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011011) (cross:=mixed_1100011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011011) (ps:=profiles) box_1100011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt246 pt245 pt247 pt248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw288,pw20,pw18] (by decide +kernel) (gx:=gap75Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private theorem check_110001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001101 :=
  adaptiveCornerCheck_split box_110001101 true check_1100011010 check_1100011011

private theorem check_11000110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000110 :=
  adaptiveCornerCheck_split box_11000110 false check_110001100 check_110001101

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw847 := cornerPower qLo qHi (7155765/16777216:ℚ) (2590971956513,2590971956540) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (5427147/16777216:ℚ) (1671603637321,1671603637344) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (18010059/16777216:ℚ) (11189464428266,11189464428278) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (13815755/16777216:ℚ) (7350483473487,7350483473505) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw150,pw61,![pw847,pw848,pw849,pw850]⟩

private def gap83Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw169.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11000111 : Fin 3 → ℚ := ![(3872849/4194304:ℚ), (524533/2097152:ℚ), (-33139/262144:ℚ)]

private def mixed_11000111 : ℚ := (-53927/262144:ℚ)

private def form_11000111 : CornerBilinear := cornerBilinearOf 0 shift_11000111 mixed_11000111

private theorem check_11000111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000111) (cross:=mixed_11000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000111) (ps:=profiles) box_11000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt244 pt243 pt248 pt249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw261,pw93,pw38] (by decide +kernel) (gx:=gap65Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw851 := cornerPower qLo qHi (5957159/16777216:ℚ) (1937639354677,1937639354701) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (4528601/16777216:ℚ) (1254709900849,1254709900869) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (12917209/16777216:ℚ) (6607323810294,6607323810316) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (19208665/16777216:ℚ) (12392524754285,12392524754306) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw61,pw69,![pw851,pw852,pw853,pw854]⟩

private def shift_1100100 : Fin 3 → ℚ := ![(4131947/4194304:ℚ), (-565635/4194304:ℚ), (65321/262144:ℚ)]

private def mixed_1100100 : ℚ := (-142607/262144:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 0 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt233 pt163 pt250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw288,pw18,pw175] (by decide +kernel) (gx:=gap66Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw855 := cornerPower qLo qHi (4614117/16777216:ℚ) (1292469857746,1292469857767) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (3774491/16777216:ℚ) (940077837060,940077837078) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (14260251/16777216:ℚ) (7728819702047,7728819702063) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (18454555/16777216:ℚ) (11630317832158,11630317832173) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw160,pw69,![pw855,pw856,pw857,pw858]⟩

private def pt252 : CornerPoint qLo qHi := ⟨pw160,pw150,![pw244,pw243,pw245,pw246]⟩

private def shift_11001010 : Fin 3 → ℚ := ![(8597947/8388608:ℚ), (-461745/2097152:ℚ), (-472553/2097152:ℚ)]

private def mixed_11001010 : ℚ := (49957/65536:ℚ)

private def form_11001010 : CornerBilinear := cornerBilinearOf 0 shift_11001010 mixed_11001010

private theorem check_11001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001010) (cross:=mixed_11001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001010) (ps:=profiles) box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt233 pt242 pt251 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw256,pw21,pw81] (by decide +kernel) (gx:=gap80Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw859 := cornerPower qLo qHi (3389533/8388608:ℚ) (2378142938103,2378142938129) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (2901923/8388608:ℚ) (1859199194379,1859199194403) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (7096227/8388608:ℚ) (7670661529009,7670661529026) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (9193379/8388608:ℚ) (11562670552333,11562670552347) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw61,pw150,![pw859,pw860,pw861,pw862]⟩

private def shift_11001011 : Fin 3 → ℚ := ![(4639169/4194304:ℚ), (-915339/2097152:ℚ), (-426145/1048576:ℚ)]

private def mixed_11001011 : ℚ := (326407/262144:ℚ)

private def form_11001011 : CornerBilinear := cornerBilinearOf 0 shift_11001011 mixed_11001011

private theorem check_11001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001011) (cross:=mixed_11001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001011) (ps:=profiles) box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt251 pt252 pt250 pt253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw169,pw18,pw93] (by decide +kernel) (gx:=gap83Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel) hx hy)

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def box_110011000 : RayRectangle := box_11001100.half false false

private def box_1100110000 : RayRectangle := box_110011000.half true false

private def box_11001100000 : RayRectangle := box_1100110000.half false false

private def pt254 : CornerPoint qLo qHi := ⟨pw278,pw150,![pw284,pw283,pw285,pw286]⟩

private def pw863 := cornerPower qLo qHi (10785959/33554432:ℚ) (1654954459712,1654954459735) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (9136985/33554432:ℚ) (1272272741039,1272272741060) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (33254233/33554432:ℚ) (9858570824500,9858570824504) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (32205657/33554432:ℚ) (9370431036099,9370431036106) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw278,pw247,![pw863,pw864,pw865,pw866]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (9/32:ℚ) pw158.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw158 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001100000 : Fin 3 → ℚ := ![(17538221/8388608:ℚ), (-1018681/262144:ℚ), (-2352339/524288:ℚ)]

private def mixed_11001100000 : ℚ := (505243/32768:ℚ)

private def form_11001100000 : CornerBilinear := cornerBilinearOf 0 shift_11001100000 mixed_11001100000

private theorem check_11001100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001100000) (cross:=mixed_11001100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001100000) (ps:=profiles) box_11001100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt242 pt247 pt254 pt255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw288,pw21,pw21] (by decide +kernel) (gx:=gap84Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_11001100001 : RayRectangle := box_1100110000.half false true

private def pt256 : CornerPoint qLo qHi := ⟨pw247,pw150,![pw271,pw270,pw272,pw273]⟩

private def pt257 : CornerPoint qLo qHi := ⟨pw247,pw247,![pw267,pw266,pw268,pw268]⟩

private def gap85Cap : ℚ := cornerBlendUpper qHi (9/32:ℚ) (5/16:ℚ) pw288.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw288 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001100001 : Fin 3 → ℚ := ![(21462313/16777216:ℚ), (-524681/524288:ℚ), (-325629/262144:ℚ)]

private def mixed_11001100001 : ℚ := (127225/32768:ℚ)

private def form_11001100001 : CornerBilinear := cornerBilinearOf 0 shift_11001100001 mixed_11001100001

private theorem check_11001100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001100001) (cross:=mixed_11001100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001100001) (ps:=profiles) box_11001100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt254 pt255 pt256 pt257 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw261,pw256,pw21,pw22] (by decide +kernel) (gx:=gap85Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private theorem check_1100110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110000 :=
  adaptiveCornerCheck_split box_1100110000 false check_11001100000 check_11001100001

private def box_1100110001 : RayRectangle := box_110011000.half true true

private def pw867 := cornerPower qLo qHi (100661/262144:ℚ) (2193637579992,2193637580017) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (79563/262144:ℚ) (1510987303481,1510987303503) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (259787/262144:ℚ) (9857867424929,9857867424933) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (243403/262144:ℚ) (8890824253279,8890824253289) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw247,pw160,![pw867,pw868,pw869,pw870]⟩

private def shift_1100110001 : Fin 3 → ℚ := ![(343977/4194304:ℚ), (1787441/524288:ℚ), (584339/262144:ℚ)]

private def mixed_1100110001 : ℚ := (-594917/65536:ℚ)

private def form_1100110001 : CornerBilinear := cornerBilinearOf 0 shift_1100110001 mixed_1100110001

private theorem check_1100110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110001) (cross:=mixed_1100110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110001) (ps:=profiles) box_1100110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt247 pt248 pt257 pt258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw256,pw22,pw21] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private theorem check_110011000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011000 :=
  adaptiveCornerCheck_split box_110011000 true check_1100110000 check_1100110001

private def box_110011001 : RayRectangle := box_11001100.half false true

private def box_1100110010 : RayRectangle := box_110011001.half true false

private def pt259 : CornerPoint qLo qHi := ⟨pw160,pw247,![pw263,pw262,pw264,pw265]⟩

private def shift_1100110010 : Fin 3 → ℚ := ![(16396633/16777216:ℚ), (-18113/524288:ℚ), (-38151/1048576:ℚ)]

private def mixed_1100110010 : ℚ := (1577/65536:ℚ)

private def form_1100110010 : CornerBilinear := cornerBilinearOf 0 shift_1100110010 mixed_1100110010

private theorem check_1100110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110010) (cross:=mixed_1100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110010) (ps:=profiles) box_1100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt256 pt257 pt252 pt259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw261,pw21,pw20] (by decide +kernel) (gx:=gap82Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1100110011 : RayRectangle := box_110011001.half true true

private def pt260 : CornerPoint qLo qHi := ⟨pw160,pw160,![pw241,pw240,pw242,pw242]⟩

private def shift_1100110011 : Fin 3 → ℚ := ![(17323649/8388608:ℚ), (-769849/262144:ℚ), (-922071/262144:ℚ)]

private def mixed_1100110011 : ℚ := (610211/65536:ℚ)

private def form_1100110011 : CornerBilinear := cornerBilinearOf 0 shift_1100110011 mixed_1100110011

private theorem check_1100110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110011) (cross:=mixed_1100110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110011) (ps:=profiles) box_1100110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt257 pt258 pt259 pt260 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw269,pw169,pw21,pw22] (by decide +kernel) (gx:=gap82Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel) hx hy)

private theorem check_110011001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011001 :=
  adaptiveCornerCheck_split box_110011001 true check_1100110010 check_1100110011

private theorem check_11001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001100 :=
  adaptiveCornerCheck_split box_11001100 false check_110011000 check_110011001

private def box_11001101 : RayRectangle := box_1100110.half true true

private def box_110011010 : RayRectangle := box_11001101.half false false

private def pw871 := cornerPower qLo qHi (15049667/33554432:ℚ) (2805947890166,2805947890193) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (12213309/33554432:ℚ) (2015272286837,2015272286862) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (35281981/33554432:ℚ) (10828219444623,10828219444632) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (28990525/33554432:ℚ) (7931670968157,7931670968173) (by decide +kernel)

private def pt261 : CornerPoint qLo qHi := ⟨pw247,pw61,![pw871,pw872,pw873,pw874]⟩

private def shift_110011010 : Fin 3 → ℚ := ![(10089825/8388608:ℚ), (-909797/1048576:ℚ), (-796601/1048576:ℚ)]

private def mixed_110011010 : ℚ := (305059/131072:ℚ)

private def form_110011010 : CornerBilinear := cornerBilinearOf 0 shift_110011010 mixed_110011010

private theorem check_110011010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011010) (cross:=mixed_110011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011010) (ps:=profiles) box_110011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt248 pt249 pt258 pt261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw169,pw39,pw18] (by decide +kernel) (gx:=gap81Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110011011 : RayRectangle := box_11001101.half false true

private def pw875 := cornerPower qLo qHi (16081041/33554432:ℚ) (3116781394978,3116781395005) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (13279087/33554432:ℚ) (2301034557767,2301034557793) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (34250607/33554432:ℚ) (10330832008256,10330832008261) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (30056303/33554432:ℚ) (8398777532594,8398777532607) (by decide +kernel)

private def pt262 : CornerPoint qLo qHi := ⟨pw160,pw61,![pw875,pw876,pw877,pw878]⟩

private def shift_110011011 : Fin 3 → ℚ := ![(4251295/16777216:ℚ), (1137937/524288:ℚ), (2755433/2097152:ℚ)]

private def mixed_110011011 : ℚ := (-141167/32768:ℚ)

private def form_110011011 : CornerBilinear := cornerBilinearOf 0 shift_110011011 mixed_110011011

private theorem check_110011011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011011) (cross:=mixed_110011011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011011) (ps:=profiles) box_110011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt258 pt261 pt260 pt262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw269,pw20,pw21] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private theorem check_11001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001101 :=
  adaptiveCornerCheck_split box_11001101 false check_110011010 check_110011011

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pt263 : CornerPoint qLo qHi := ⟨pw61,pw160,![pw166,pw165,pw167,pw168]⟩

private def shift_11001110 : Fin 3 → ℚ := ![(4560139/4194304:ℚ), (-688207/2097152:ℚ), (-347115/1048576:ℚ)]

private def mixed_11001110 : ℚ := (212841/262144:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 0 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt252 pt260 pt253 pt263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw215,pw210,pw21,pw81] (by decide +kernel) (gx:=gap83Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def box_110011110 : RayRectangle := box_11001111.half false false

private def pt264 : CornerPoint qLo qHi := ⟨pw201,pw160,![pw230,pw229,pw231,pw232]⟩

private def pw879 := cornerPower qLo qHi (534617/1048576:ℚ) (3438015971743,3438015971771) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (448423/1048576:ℚ) (2601885979721,2601885979748) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (1038247/1048576:ℚ) (9844323666895,9844323666899) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (972711/1048576:ℚ) (8877787113874,8877787113884) (by decide +kernel)

private def pt265 : CornerPoint qLo qHi := ⟨pw201,pw61,![pw879,pw880,pw881,pw882]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw169.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw169 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110011110 : Fin 3 → ℚ := ![(18912781/16777216:ℚ), (-167707/1048576:ℚ), (-916945/2097152:ℚ)]

private def mixed_110011110 : ℚ := (47395/131072:ℚ)

private def form_110011110 : CornerBilinear := cornerBilinearOf 0 shift_110011110 mixed_110011110

private theorem check_110011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011110) (cross:=mixed_110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011110) (ps:=profiles) box_110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt260 pt262 pt264 pt265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw210,pw22,pw22] (by decide +kernel) (gx:=gap86Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_110011111 : RayRectangle := box_11001111.half false true

private def box_1100111110 : RayRectangle := box_110011111.half true false

private def pt266 : CornerPoint qLo qHi := ⟨pw201,pw201,![pw234,pw233,pw235,pw235]⟩

private def pw883 := cornerPower qLo qHi (16570467/33554432:ℚ) (3268462360500,3268462360528) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (14886813/33554432:ℚ) (2757975500618,2757975500645) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (31664029/33554432:ℚ) (9121888364519,9121888364528) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (33761181/33554432:ℚ) (10097834901829,10097834901833) (by decide +kernel)

private def pt267 : CornerPoint qLo qHi := ⟨pw61,pw201,![pw883,pw884,pw885,pw886]⟩

private def gap87Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw210.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw210 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100111110 : Fin 3 → ℚ := ![(2041797/2097152:ℚ), (-7275/262144:ℚ), (-30325/1048576:ℚ)]

private def mixed_1100111110 : ℚ := (823/65536:ℚ)

private def form_1100111110 : CornerBilinear := cornerBilinearOf 0 shift_1100111110 mixed_1100111110

private theorem check_1100111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100111110) (cross:=mixed_1100111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100111110) (ps:=profiles) box_1100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt264 pt266 pt263 pt267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw70,pw215,pw21,pw20] (by decide +kernel) (gx:=gap87Cap) (gy:=gap86Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) hp (by decide +kernel) hx hy)

private def box_1100111111 : RayRectangle := box_110011111.half true true

private def pt268 : CornerPoint qLo qHi := ⟨pw61,pw61,![pw147,pw146,pw148,pw148]⟩

private def shift_1100111111 : Fin 3 → ℚ := ![(46407727/16777216:ℚ), (-3789241/1048576:ℚ), (-2163259/524288:ℚ)]

private def mixed_1100111111 : ℚ := (268993/32768:ℚ)

private def form_1100111111 : CornerBilinear := cornerBilinearOf 0 shift_1100111111 mixed_1100111111

private theorem check_1100111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100111111) (cross:=mixed_1100111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100111111) (ps:=profiles) box_1100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt266 pt265 pt267 pt268 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw70,pw21,pw22] (by decide +kernel) (gx:=gap87Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private theorem check_110011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011111 :=
  adaptiveCornerCheck_split box_110011111 true check_1100111110 check_1100111111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_split box_11001111 false check_110011110 check_110011111

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw887 := cornerPower qLo qHi (22329637/33554432:ℚ) (5244094270508,5244094270534) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (19613403/33554432:ℚ) (4269643311953,4269643311981) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (44779227/33554432:ℚ) (15799310016479,15799310016531) (by decide +kernel)

private def pt269 : CornerPoint qLo qHi := ⟨pw0,pw150,![pw887,pw888,pw888,pw889]⟩

private def pw890 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(1922415/2097152:ℚ), (8599/4194304:ℚ), (805573/4194304:ℚ)]

private def mixed_11010 : ℚ := (-400095/2097152:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt253 pt164 pt269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw149,pw16,pw890] (by decide +kernel) (gx:=gap67Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw891 := cornerPower qLo qHi (9105491/16777216:ℚ) (3795987367064,3795987367092) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (7671725/16777216:ℚ) (2893257953197,2893257953224) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (11866029/16777216:ℚ) (5775620815426,5775620815450) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (20254637/16777216:ℚ) (13478984476713,13478984476743) (by decide +kernel)

private def pt270 : CornerPoint qLo qHi := ⟨pw29,pw150,![pw891,pw892,pw893,pw894]⟩

private def pw895 := cornerPower qLo qHi (2537449/4194304:ℚ) (4508810590321,4508810590348) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (2181143/4194304:ℚ) (3547391013624,3547391013651) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (3229719/4194304:ℚ) (6608675347134,6608675347156) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (4802583/4194304:ℚ) (12394229376827,12394229376848) (by decide +kernel)

private def pt271 : CornerPoint qLo qHi := ⟨pw29,pw160,![pw895,pw896,pw897,pw898]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw70.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101100 : Fin 3 → ℚ := ![(3952613/4194304:ℚ), (-80681/2097152:ℚ), (227159/1048576:ℚ)]

private def mixed_1101100 : ℚ := (-9287/32768:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 0 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt253 pt263 pt270 pt271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw227,pw18,pw175] (by decide +kernel) (gx:=gap88Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw899 := cornerPower qLo qHi (22378039/33554432:ℚ) (5262122218351,5262122218376) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (19565001/33554432:ℚ) (4252955198091,4252955198118) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (27953609/33554432:ℚ) (7486751970638,7486751970655) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (36342217/33554432:ℚ) (11348467502608,11348467502620) (by decide +kernel)

private def pt272 : CornerPoint qLo qHi := ⟨pw29,pw61,![pw899,pw900,pw901,pw902]⟩

private def shift_1101101 : Fin 3 → ℚ := ![(17702975/16777216:ℚ), (-401183/2097152:ℚ), (-176523/2097152:ℚ)]

private def mixed_1101101 : ℚ := (16269/131072:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 0 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt263 pt268 pt271 pt272 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw149,pw21,pw93] (by decide +kernel) (gx:=gap88Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def pw903 := cornerPower qLo qHi (13241431/16777216:ℚ) (6872103161670,6872103161690) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (11924393/16777216:ℚ) (5820710916384,5820710916408) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (20313001/16777216:ℚ) (13540596073967,13540596073997) (by decide +kernel)

private def pt273 : CornerPoint qLo qHi := ⟨pw0,pw61,![pw903,pw904,pw904,pw905]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw37.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111 : Fin 3 → ℚ := ![(118209/131072:ℚ), (61817/4194304:ℚ), (-14249/4194304:ℚ)]

private def mixed_110111 : ℚ := (1729/131072:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 0 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt270 pt272 pt269 pt273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw119,pw57,pw642] (by decide +kernel) (gx:=gap89Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw906 := cornerPower qLo qHi (23809405/33554432:ℚ) (5805484221806,5805484221831) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (18133635/33554432:ℚ) (3770465425846,3770465425874) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (43299459/33554432:ℚ) (14979833443822,14979833443865) (by decide +kernel)

private def pt274 : CornerPoint qLo qHi := ⟨pw150,pw0,![pw906,pw907,pw908,pw907]⟩

private def shift_11100 : Fin 3 → ℚ := ![(7829821/8388608:ℚ), (498223/4194304:ℚ), (-388801/4194304:ℚ)]

private def mixed_11100 : ℚ := (-331665/2097152:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 0 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt194 pt249 pt274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw137,pw184,pw57] (by decide +kernel) (gx:=gap51Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw909 := cornerPower qLo qHi (19286235/33554432:ℚ) (4157312350645,4157312350673) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (14268197/33554432:ℚ) (2578548871460,2578548871487) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (39434021/33554432:ℚ) (12916338787807,12916338787832) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (22656805/33554432:ℚ) (5366395840461,5366395840486) (by decide +kernel)

private def pt275 : CornerPoint qLo qHi := ⟨pw150,pw29,![pw909,pw910,pw911,pw912]⟩

private def pw913 := cornerPower qLo qHi (10727987/16777216:ℚ) (4922635229988,4922635230014) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (8146381/16777216:ℚ) (3182070580160,3182070580188) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (18632141/16777216:ℚ) (11808200942932,11808200942948) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (12340685/16777216:ℚ) (6146058712947,6146058712971) (by decide +kernel)

private def pt276 : CornerPoint qLo qHi := ⟨pw160,pw29,![pw913,pw914,pw915,pw916]⟩

private def shift_1110100 : Fin 3 → ℚ := ![(7176603/8388608:ℚ), (1128097/2097152:ℚ), (20055/4194304:ℚ)]

private def mixed_1110100 : ℚ := (-100057/131072:ℚ)

private def form_1110100 : CornerBilinear := cornerBilinearOf 0 shift_1110100 mixed_1110100

private theorem check_1110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110100) (cross:=mixed_1110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110100) (ps:=profiles) box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt249 pt275 pt262 pt276 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw70,pw170,pw38] (by decide +kernel) (gx:=gap80Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def box_111010100 : RayRectangle := box_11101010.half false false

private def pw917 := cornerPower qLo qHi (1156857/2097152:ℚ) (3895153465482,3895153465510) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (940295/2097152:ℚ) (2804486144365,2804486144392) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (2251015/2097152:ℚ) (11187555114565,11187555114576) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (1726727/2097152:ℚ) (7348848464083,7348848464101) (by decide +kernel)

private def pt277 : CornerPoint qLo qHi := ⟨pw160,pw72,![pw917,pw918,pw919,pw920]⟩

private def pw921 := cornerPower qLo qHi (4814017/8388608:ℚ) (4147010445622,4147010445649) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (4098879/8388608:ℚ) (3213936942399,3213936942427) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (8817471/8388608:ℚ) (10822335654094,10822335654103) (by decide +kernel)

private def pw924 := cornerPower qLo qHi (7244607/8388608:ℚ) (7926425886279,7926425886294) (by decide +kernel)

private def pt278 : CornerPoint qLo qHi := ⟨pw201,pw72,![pw921,pw922,pw923,pw924]⟩

private def gap90Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw70.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111010100 : Fin 3 → ℚ := ![(23299405/16777216:ℚ), (-1099515/1048576:ℚ), (-2013601/2097152:ℚ)]

private def mixed_111010100 : ℚ := (280347/131072:ℚ)

private def form_111010100 : CornerBilinear := cornerBilinearOf 0 shift_111010100 mixed_111010100

private theorem check_111010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010100) (cross:=mixed_111010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010100) (ps:=profiles) box_111010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt262 pt277 pt265 pt278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw149,pw70,pw39,pw18] (by decide +kernel) (gx:=gap86Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_111010101 : RayRectangle := box_11101010.half false true

private def pw925 := cornerPower qLo qHi (20275357/33554432:ℚ) (4500281847908,4500281847935) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (17473379/33554432:ℚ) (3555203212706,3555203212734) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (34250595/33554432:ℚ) (10330826271489,10330826271494) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (30056291/33554432:ℚ) (8398772217870,8398772217883) (by decide +kernel)

private def pt279 : CornerPoint qLo qHi := ⟨pw61,pw72,![pw925,pw926,pw927,pw928]⟩

private def shift_111010101 : Fin 3 → ℚ := ![(-1589809/16777216:ℚ), (2456087/1048576:ℚ), (836587/524288:ℚ)]

private def mixed_111010101 : ℚ := (-30335/8192:ℚ)

private def form_111010101 : CornerBilinear := cornerBilinearOf 0 shift_111010101 mixed_111010101

private theorem check_111010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010101) (cross:=mixed_111010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010101) (ps:=profiles) box_111010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt265 pt278 pt268 pt279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw227,pw20,pw21] (by decide +kernel) (gx:=gap87Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private theorem check_11101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101010 :=
  adaptiveCornerCheck_split box_11101010 false check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw929 := cornerPower qLo qHi (22706077/33554432:ℚ) (5384904684141,5384904684167) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (19236963/33554432:ℚ) (4140491047698,4140491047725) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (36014179/33554432:ℚ) (11186540440569,11186540440580) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (27625571/33554432:ℚ) (7347979577408,7347979577426) (by decide +kernel)

private def pt280 : CornerPoint qLo qHi := ⟨pw61,pw29,![pw929,pw930,pw931,pw932]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw80.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101011 : Fin 3 → ℚ := ![(26028879/16777216:ℚ), (-2246203/2097152:ℚ), (-299467/262144:ℚ)]

private def mixed_11101011 : ℚ := (257771/131072:ℚ)

private def form_11101011 : CornerBilinear := cornerBilinearOf 0 shift_11101011 mixed_11101011

private theorem check_11101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101011) (cross:=mixed_11101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101011) (ps:=profiles) box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt277 pt276 pt279 pt280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw149,pw81,pw38] (by decide +kernel) (gx:=gap83Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private theorem check_1110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110101 :=
  adaptiveCornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw933 := cornerPower qLo qHi (28115661/33554432:ℚ) (7555659092254,7555659092272) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (22215987/33554432:ℚ) (5201853695844,5201853695870) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (38993203/33554432:ℚ) (12688240410618,12688240410641) (by decide +kernel)

private def pt281 : CornerPoint qLo qHi := ⟨pw61,pw0,![pw933,pw934,pw935,pw934]⟩

private def shift_111011 : Fin 3 → ℚ := ![(11821091/16777216:ℚ), (429213/524288:ℚ), (139387/1048576:ℚ)]

private def mixed_111011 : ℚ := (-443207/524288:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 0 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt275 pt274 pt280 pt281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw107,pw159,pw57] (by decide +kernel) (gx:=gap66Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half false false

private def box_11110000 : RayRectangle := box_1111000.half true false

private def box_111100000 : RayRectangle := box_11110000.half false false

private def pt282 : CornerPoint qLo qHi := ⟨pw128,pw61,![pw134,pw133,pw135,pw136]⟩

private def pw936 := cornerPower qLo qHi (5322767/8388608:ℚ) (4862804203114,4862804203141) (by decide +kernel)

private def pw937 := cornerPower qLo qHi (4638705/8388608:ℚ) (3910209368701,3910209368729) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (8308721/8388608:ℚ) (9849480683477,9849480683481) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (7784433/8388608:ℚ) (8882751174259,8882751174269) (by decide +kernel)

private def pt283 : CornerPoint qLo qHi := ⟨pw128,pw72,![pw936,pw937,pw938,pw939]⟩

private def gap92Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw70.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw70 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100000 : Fin 3 → ℚ := ![(19974167/16777216:ℚ), (-119705/524288:ℚ), (-243043/524288:ℚ)]

private def mixed_111100000 : ℚ := (54455/131072:ℚ)

private def form_111100000 : CornerBilinear := cornerBilinearOf 0 shift_111100000 mixed_111100000

private theorem check_111100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100000) (cross:=mixed_111100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100000) (ps:=profiles) box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt268 pt279 pt282 pt283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw137,pw22,pw22] (by decide +kernel) (gx:=gap92Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_111100001 : RayRectangle := box_11110000.half false true

private def pt284 : CornerPoint qLo qHi := ⟨pw72,pw61,![pw121,pw120,pw122,pw123]⟩

private def pt285 : CornerPoint qLo qHi := ⟨pw72,pw72,![pw117,pw116,pw118,pw118]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw137.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100001 : Fin 3 → ℚ := ![(16953727/8388608:ℚ), (-1787553/1048576:ℚ), (-4457701/2097152:ℚ)]

private def mixed_111100001 : ℚ := (55217/16384:ℚ)

private def form_111100001 : CornerBilinear := cornerBilinearOf 0 shift_111100001 mixed_111100001

private theorem check_111100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100001) (cross:=mixed_111100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100001) (ps:=profiles) box_111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt282 pt283 pt284 pt285 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw80,pw21,pw20] (by decide +kernel) (gx:=gap93Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private theorem check_11110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110000 :=
  adaptiveCornerCheck_split box_11110000 false check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half true true

private def box_111100010 : RayRectangle := box_11110001.half false false

private def pw940 := cornerPower qLo qHi (23429495/33554432:ℚ) (5659349458192,5659349458217) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (20610697/33554432:ℚ) (4618822306901,4618822306928) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (35290761/33554432:ℚ) (10832490637681,10832490637690) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (28999305/33554432:ℚ) (7935478649392,7935478649408) (by decide +kernel)

private def pt286 : CornerPoint qLo qHi := ⟨pw128,pw29,![pw940,pw941,pw942,pw943]⟩

private def shift_111100010 : Fin 3 → ℚ := ![(28472867/16777216:ℚ), (-178575/131072:ℚ), (-333989/262144:ℚ)]

private def mixed_111100010 : ℚ := (292293/131072:ℚ)

private def form_111100010 : CornerBilinear := cornerBilinearOf 0 shift_111100010 mixed_111100010

private theorem check_111100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100010) (cross:=mixed_111100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100010) (ps:=profiles) box_111100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt279 pt280 pt283 pt286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw80,pw39,pw18] (by decide +kernel) (gx:=gap92Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_111100011 : RayRectangle := box_11110001.half false true

private def pw944 := cornerPower qLo qHi (1527505/2097152:ℚ) (6051098761049,6051098761073) (by decide +kernel)

private def pw945 := cornerPower qLo qHi (1356079/2097152:ℚ) (5010665424864,5010665424890) (by decide +kernel)

private def pw946 := cornerPower qLo qHi (2142511/2097152:ℚ) (10344971450861,10344971450866) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (1880367/2097152:ℚ) (8411877224302,8411877224314) (by decide +kernel)

private def pt287 : CornerPoint qLo qHi := ⟨pw72,pw29,![pw944,pw945,pw946,pw947]⟩

private def shift_111100011 : Fin 3 → ℚ := ![(-1353949/4194304:ℚ), (2336807/1048576:ℚ), (3406949/2097152:ℚ)]

private def mixed_111100011 : ℚ := (-11973/4096:ℚ)

private def form_111100011 : CornerBilinear := cornerBilinearOf 0 shift_111100011 mixed_111100011

private theorem check_111100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100011) (cross:=mixed_111100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100011) (ps:=profiles) box_111100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt283 pt286 pt285 pt287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw138,pw20,pw21] (by decide +kernel) (gx:=gap93Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private theorem check_11110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110001 :=
  adaptiveCornerCheck_split box_11110001 false check_111100010 check_111100011

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def pt288 : CornerPoint qLo qHi := ⟨pw29,pw72,![pw100,pw99,pw101,pw102]⟩

private def shift_11110010 : Fin 3 → ℚ := ![(27786879/16777216:ℚ), (-2350991/2097152:ℚ), (-2354251/2097152:ℚ)]

private def mixed_11110010 : ℚ := (231391/131072:ℚ)

private def form_11110010 : CornerBilinear := cornerBilinearOf 0 shift_11110010 mixed_11110010

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110010) (cross:=mixed_11110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110010) (ps:=profiles) box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt284 pt285 pt272 pt288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw107,pw21,pw39] (by decide +kernel) (gx:=gap91Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def pt289 : CornerPoint qLo qHi := ⟨pw94,pw72,![pw104,pw103,pw105,pw106]⟩

private def pw948 := cornerPower qLo qHi (25447703/33554432:ℚ) (6451250959683,6451250959705) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (22786793/33554432:ℚ) (5415276141023,5415276141049) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (33272553/33554432:ℚ) (9867180394337,9867180394341) (by decide +kernel)

private def pw951 := cornerPower qLo qHi (31175401/33554432:ℚ) (8899789119444,8899789119454) (by decide +kernel)

private def pt290 : CornerPoint qLo qHi := ⟨pw94,pw29,![pw948,pw949,pw950,pw951]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw80.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw80 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100110 : Fin 3 → ℚ := ![(660497/524288:ℚ), (-318363/1048576:ℚ), (-1023271/2097152:ℚ)]

private def mixed_111100110 : ℚ := (29943/65536:ℚ)

private def form_111100110 : CornerBilinear := cornerBilinearOf 0 shift_111100110 mixed_111100110

private theorem check_111100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100110) (cross:=mixed_111100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100110) (ps:=profiles) box_111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt285 pt287 pt289 pt290 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw107,pw22,pw22] (by decide +kernel) (gx:=gap94Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private def box_111100111 : RayRectangle := box_11110011.half false true

private def pt291 : CornerPoint qLo qHi := ⟨pw29,pw29,![pw59,pw58,pw60,pw60]⟩

private def gap95Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw107.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw107 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111100111 : Fin 3 → ℚ := ![(4487403/2097152:ℚ), (-1660483/1048576:ℚ), (-1988831/1048576:ℚ)]

private def mixed_111100111 : ℚ := (328467/131072:ℚ)

private def form_111100111 : CornerBilinear := cornerBilinearOf 0 shift_111100111 mixed_111100111

private theorem check_111100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111100111) (cross:=mixed_111100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111100111) (ps:=profiles) box_111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt289 pt290 pt288 pt291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw37,pw21,pw20] (by decide +kernel) (gx:=gap95Cap) (gy:=gap91Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel) hx hy)

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_split box_11110011 false check_111100110 check_111100111

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 true check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 false check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw952 := cornerPower qLo qHi (15302889/16777216:ℚ) (8643434523386,8643434523398) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (14057239/16777216:ℚ) (7555155217676,7555155217693) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (18251543/16777216:ℚ) (11428189599950,11428189599964) (by decide +kernel)

private def pt292 : CornerPoint qLo qHi := ⟨pw0,pw29,![pw952,pw953,pw953,pw954]⟩

private def shift_111101 : Fin 3 → ℚ := ![(6219759/8388608:ℚ), (719471/4194304:ℚ), (166421/524288:ℚ)]

private def mixed_111101 : ℚ := (-314995/1048576:ℚ)

private def form_111101 : CornerBilinear := cornerBilinearOf 0 shift_111101 mixed_111101

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111101) (cross:=mixed_111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111101) (ps:=profiles) box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt272 pt291 pt273 pt292 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw57,pw21,pw175] (by decide +kernel) (gx:=gap89Cap) (gy:=gap88Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel) hx hy)

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw955 := cornerPower qLo qHi (29865327/33554432:ℚ) (8314352790641,8314352790654) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (24660625/33554432:ℚ) (6137873064614,6137873064637) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (37243537/33554432:ℚ) (11797783702614,11797783702630) (by decide +kernel)

private def pt293 : CornerPoint qLo qHi := ⟨pw72,pw0,![pw955,pw956,pw957,pw956]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(17047947/16777216:ℚ), (205069/1048576:ℚ), (-288157/1048576:ℚ)]

private def mixed_1111100 : ℚ := (-15663/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 0 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt280 pt281 pt287 pt293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw37,pw170,pw38] (by decide +kernel) (gx:=gap90Cap) (gy:=gap89Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half false false

private def pw958 := cornerPower qLo qHi (13450853/16777216:ℚ) (7045162887884,7045162887903) (by decide +kernel)

private def pw959 := cornerPower qLo qHi (11714971/16777216:ℚ) (5659520590703,5659520590728) (by decide +kernel)

private def pw960 := cornerPower qLo qHi (18006427/16777216:ℚ) (11185888132914,11185888132926) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (13812123/16777216:ℚ) (7347420997314,7347420997333) (by decide +kernel)

private def pt294 : CornerPoint qLo qHi := ⟨pw72,pw7,![pw958,pw959,pw960,pw961]⟩

private def pw962 := cornerPower qLo qHi (13789915/16777216:ℚ) (7328705619488,7328705619506) (by decide +kernel)

private def pw963 := cornerPower qLo qHi (12424485/16777216:ℚ) (6212338536153,6212338536176) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (17667365/16777216:ℚ) (10853889519566,10853889519575) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (14521637/16777216:ℚ) (7954557123111,7954557123126) (by decide +kernel)

private def pt295 : CornerPoint qLo qHi := ⟨pw94,pw7,![pw962,pw963,pw964,pw965]⟩

private def gap96Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw37.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111110100 : Fin 3 → ℚ := ![(18476531/8388608:ℚ), (-1936041/1048576:ℚ), (-457433/262144:ℚ)]

private def mixed_111110100 : ℚ := (329499/131072:ℚ)

private def form_111110100 : CornerBilinear := cornerBilinearOf 0 shift_111110100 mixed_111110100

private theorem check_111110100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110100) (cross:=mixed_111110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110100) (ps:=profiles) box_111110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt287 pt294 pt290 pt295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw37,pw39,pw18] (by decide +kernel) (gx:=gap94Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private def box_111110101 : RayRectangle := box_11111010.half false true

private def pw966 := cornerPower qLo qHi (28583699/33554432:ℚ) (7755981139532,7755981139549) (by decide +kernel)

private def pw967 := cornerPower qLo qHi (25942253/33554432:ℚ) (6651089645316,6651089645337) (by decide +kernel)

private def pw968 := cornerPower qLo qHi (34330861/33554432:ℚ) (10369224839548,10369224839554) (by decide +kernel)

private def pw969 := cornerPower qLo qHi (30136557/33554432:ℚ) (8434349272335,8434349272347) (by decide +kernel)

private def pt296 : CornerPoint qLo qHi := ⟨pw29,pw7,![pw966,pw967,pw968,pw969]⟩

private def shift_111110101 : Fin 3 → ℚ := ![(-2643645/8388608:ℚ), (1903991/1048576:ℚ), (2886757/2097152:ℚ)]

private def mixed_111110101 : ℚ := (-66403/32768:ℚ)

private def form_111110101 : CornerBilinear := cornerBilinearOf 0 shift_111110101 mixed_111110101

private theorem check_111110101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110101) (cross:=mixed_111110101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110101) (ps:=profiles) box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt290 pt295 pt291 pt296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw108,pw20,pw21] (by decide +kernel) (gx:=gap95Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private theorem check_11111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_split box_11111010 false check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw970 := cornerPower qLo qHi (15548487/16777216:ℚ) (8864329629440,8864329629451) (by decide +kernel)

private def pw971 := cornerPower qLo qHi (13811641/16777216:ℚ) (7347014613797,7347014613815) (by decide +kernel)

private def pw972 := cornerPower qLo qHi (18005945/16777216:ℚ) (11185413557149,11185413557161) (by decide +kernel)

private def pt297 : CornerPoint qLo qHi := ⟨pw29,pw0,![pw970,pw971,pw972,pw971]⟩

private def gap97Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(8698233/4194304:ℚ), (-2737263/2097152:ℚ), (-3118199/2097152:ℚ)]

private def mixed_11111011 : ℚ := (225173/131072:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 0 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt294 pt293 pt296 pt297 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw57,pw81,pw38] (by decide +kernel) (gx:=gap91Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw973 := cornerPower qLo qHi (13759217/16777216:ℚ) (7302864470880,7302864470899) (by decide +kernel)

private def pw974 := cornerPower qLo qHi (12455183/16777216:ℚ) (6236684076330,6236684076353) (by decide +kernel)

private def pw975 := cornerPower qLo qHi (16649487/16777216:ℚ) (9879601951108,9879601951112) (by decide +kernel)

private def pw976 := cornerPower qLo qHi (15600911/16777216:ℚ) (8911746706070,8911746706080) (by decide +kernel)

private def pt298 : CornerPoint qLo qHi := ⟨pw29,pw47,![pw973,pw974,pw975,pw976]⟩

private def pt299 : CornerPoint qLo qHi := ⟨pw7,pw29,![pw34,pw33,pw35,pw36]⟩

private def pw977 := cornerPower qLo qHi (29381719/33554432:ℚ) (8101975918045,8101975918059) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (27241385/33554432:ℚ) (7186676120115,7186676120134) (by decide +kernel)

private def pw979 := cornerPower qLo qHi (31435689/33554432:ℚ) (9017848045454,9017848045463) (by decide +kernel)

private def pw980 := cornerPower qLo qHi (33532841/33554432:ℚ) (9989803289060,9989803289063) (by decide +kernel)

private def pt300 : CornerPoint qLo qHi := ⟨pw7,pw47,![pw977,pw978,pw979,pw980]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw37.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw37 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111000 : Fin 3 → ℚ := ![(9650115/4194304:ℚ), (-1619717/1048576:ℚ), (-117935/65536:ℚ)]

private def mixed_111111000 : ℚ := (267177/131072:ℚ)

private def form_111111000 : CornerBilinear := cornerBilinearOf 0 shift_111111000 mixed_111111000

private theorem check_111111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111000) (cross:=mixed_111111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111000) (ps:=profiles) box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt291 pt298 pt299 pt300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw56,pw21,pw22] (by decide +kernel) (gx:=gap96Cap) (gy:=gap98Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) hp (by decide +kernel) hx hy)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pt301 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw27,pw26,pw28,pw28]⟩

private def gap99Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw56.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw56 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111001 : Fin 3 → ℚ := ![(14332567/16777216:ℚ), (113131/1048576:ℚ), (-20199/1048576:ℚ)]

private def mixed_111111001 : ℚ := (585/131072:ℚ)

private def form_111111001 : CornerBilinear := cornerBilinearOf 0 shift_111111001 mixed_111111001

private theorem check_111111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111001) (cross:=mixed_111111001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111001) (ps:=profiles) box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt298 pt296 pt300 pt301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw57,pw22,pw21] (by decide +kernel) (gx:=gap96Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw981 := cornerPower qLo qHi (16328435/16777216:ℚ) (9579360930311,9579360930316) (by decide +kernel)

private def pw982 := cornerPower qLo qHi (15128845/16777216:ℚ) (8488145199157,8488145199170) (by decide +kernel)

private def pw983 := cornerPower qLo qHi (17225997/16777216:ℚ) (10427273312474,10427273312480) (by decide +kernel)

private def pt302 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw981,pw982,pw982,pw983]⟩

private def shift_11111101 : Fin 3 → ℚ := ![(10289659/8388608:ℚ), (-332757/1048576:ℚ), (-146255/524288:ℚ)]

private def mixed_11111101 : ℚ := (78885/262144:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt299 pt301 pt292 pt302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw38,pw19,pw39] (by decide +kernel) (gx:=gap97Cap) (gy:=gap96Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half false false

private def pw984 := cornerPower qLo qHi (29584993/33554432:ℚ) (8190996748274,8190996748288) (by decide +kernel)

private def pw985 := cornerPower qLo qHi (27038111/33554432:ℚ) (7101865574969,7101865574988) (by decide +kernel)

private def pw986 := cornerPower qLo qHi (33329567/33554432:ℚ) (9893992134322,9893992134325) (by decide +kernel)

private def pw987 := cornerPower qLo qHi (31232415/33554432:ℚ) (8925599853217,8925599853227) (by decide +kernel)

private def pt303 : CornerPoint qLo qHi := ⟨pw47,pw7,![pw984,pw985,pw986,pw987]⟩

private def pw988 := cornerPower qLo qHi (31712943/33554432:ℚ) (9144232671307,9144232671316) (by decide +kernel)

private def pw989 := cornerPower qLo qHi (29104465/33554432:ℚ) (7981136478140,7981136478155) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (35395921/33554432:ℚ) (10883695953903,10883695953913) (by decide +kernel)

private def pt304 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw988,pw989,pw990,pw989]⟩

private def shift_111111100 : Fin 3 → ℚ := ![(25084635/8388608:ℚ), (-2649993/1048576:ℚ), (-5040023/2097152:ℚ)]

private def mixed_111111100 : ℚ := (385325/131072:ℚ)

private def form_111111100 : CornerBilinear := cornerBilinearOf 0 shift_111111100 mixed_111111100

private theorem check_111111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111100) (cross:=mixed_111111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111100) (ps:=profiles) box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt296 pt297 pt303 pt304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw16,pw39,pw18] (by decide +kernel) (gx:=gap98Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_111111101 : RayRectangle := box_11111110.half false true

private def pw991 := cornerPower qLo qHi (32711387/33554432:ℚ) (9604719506773,9604719506778) (by decide +kernel)

private def pw992 := cornerPower qLo qHi (30203173/33554432:ℚ) (8463918235397,8463918235410) (by decide +kernel)

private def pw993 := cornerPower qLo qHi (34397477/33554432:ℚ) (10401133272792,10401133272798) (by decide +kernel)

private def pt305 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw991,pw992,pw993,pw992]⟩

private def shift_111111101 : Fin 3 → ℚ := ![(815693/16777216:ℚ), (286609/262144:ℚ), (218837/262144:ℚ)]

private def mixed_111111101 : ℚ := (-68519/65536:ℚ)

private def form_111111101 : CornerBilinear := cornerBilinearOf 0 shift_111111101 mixed_111111101

private theorem check_111111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111101) (cross:=mixed_111111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111101) (ps:=profiles) box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt303 pt304 pt301 pt305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw38,pw20,pw19] (by decide +kernel) (gx:=gap99Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_split box_11111110 false check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw994 := cornerPower qLo qHi (7911971/8388608:ℚ) (9114517628747,9114517628756) (by decide +kernel)

private def pw995 := cornerPower qLo qHi (7292381/8388608:ℚ) (8009431840097,8009431840112) (by decide +kernel)

private def pw996 := cornerPower qLo qHi (8340957/8388608:ℚ) (9910116827151,9910116827155) (by decide +kernel)

private def pw997 := cornerPower qLo qHi (7816669/8388608:ℚ) (8941123371928,8941123371937) (by decide +kernel)

private def pt306 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw994,pw995,pw996,pw997]⟩

private def pw998 := cornerPower qLo qHi (33679935/33554432:ℚ) (10059346867953,10059346867956) (by decide +kernel)

private def pw999 := cornerPower qLo qHi (31331777/33554432:ℚ) (8970647789973,8970647789983) (by decide +kernel)

private def pw1000 := cornerPower qLo qHi (33428929/33554432:ℚ) (9940782836754,9940782836757) (by decide +kernel)

private def pt307 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw998,pw999,pw999,pw1000]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw16.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111110 : Fin 3 → ℚ := ![(2256879/1048576:ℚ), (-2611199/2097152:ℚ), (-1401849/1048576:ℚ)]

private def mixed_111111110 : ℚ := (44605/32768:ℚ)

private def form_111111110 : CornerBilinear := cornerBilinearOf 0 shift_111111110 mixed_111111110

private theorem check_111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111110) (cross:=mixed_111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111110) (ps:=profiles) box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt301 pt306 pt302 pt307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw18,pw21,pw22] (by decide +kernel) (gx:=gap97Cap) (gy:=gap100Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) hp (by decide +kernel) hx hy)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def pt308 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw2,pw1,pw1,pw1]⟩

private def gap101Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111111111 : Fin 3 → ℚ := ![(4930791/4194304:ℚ), (-565889/2097152:ℚ), (-309389/1048576:ℚ)]

private def mixed_111111111 : ℚ := (21033/65536:ℚ)

private def form_111111111 : CornerBilinear := cornerBilinearOf 0 shift_111111111 mixed_111111111

private theorem check_111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111111) (cross:=mixed_111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111111) (ps:=profiles) box_111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt306 pt305 pt307 pt308 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw19,pw22,pw21] (by decide +kernel) (gx:=gap97Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamThinStrip111010Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(47/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (69/1600:ℚ), (27/1600:ℚ)], ![(303/640:ℚ), (303/640:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(773/1600:ℚ), (71/160:ℚ), (69/1600:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (29/800:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (71/160:ℚ), (69/1600:ℚ), (37/1600:ℚ)], ![(49/100:ℚ), (9/20:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (731/1600:ℚ), (69/1600:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (49/100:ℚ), (1/100:ℚ), (1/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(36513321/500000000:ℚ), (230244219/500000000:ℚ), (11662123/25000000:ℚ)], ![(2396527/40000000:ℚ), (468791451/1000000000:ℚ), (235647687/500000000:ℚ)], ![(14979571/250000000:ℚ), (468340697/1000000000:ℚ), (471741019/1000000000:ℚ)], ![(53057907/1000000000:ℚ), (117912803/250000000:ℚ), (475290881/1000000000:ℚ)], ![(18271309/250000000:ℚ), (57558113/125000000:ℚ), (23322493/50000000:ℚ)], ![(33076793/500000000:ℚ), (116590201/250000000:ℚ), (46748561/100000000:ℚ)], ![(13230907/200000000:ℚ), (461680859/1000000000:ℚ), (236082303/500000000:ℚ)], ![(29972379/500000000:ℚ), (234841369/500000000:ℚ), (58796563/125000000:ℚ)], ![(26527117/500000000:ℚ), (18591521/40000000:ℚ), (482157741/1000000000:ℚ)], ![(19989949/1000000000:ℚ), (489867571/1000000000:ℚ), (6126781/12500000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaSeamThinStrip111010Chart0.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

