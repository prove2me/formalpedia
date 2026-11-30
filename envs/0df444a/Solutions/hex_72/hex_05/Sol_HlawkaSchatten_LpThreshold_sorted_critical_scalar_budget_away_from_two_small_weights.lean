-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_two_small_weights
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T07:52:11.610454+00:00
-- url     : https://prove2.me/submissions/a8950fe0-37ba-46ac-8c63-492b5533961f

import Theorems.hex_a7.hex_8a.Thm_HlawkaSchatten_LpThreshold_sorted_critical_scalar_budget_away_from_edge_and_uniform_ball
import Theorems.hex_1b.hex_d6.Thm_HlawkaSchatten_LpThreshold_uniform_far_ray_first_band
import Theorems.hex_b9.hex_85.Thm_HlawkaSchatten_LpThreshold_uniform_far_ray_second_band
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators NNReal Topology
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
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
private def RatInterval.radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2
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


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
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
set_option autoImplicit false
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
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
theorem edge_moment_scale (q c x : ℝ) : moment q (c*x)=moment q c*moment q x := by
  unfold moment
  rw [abs_mul,Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
local notation "qC" => criticalQ
theorem criticalQ_between_one_two : 1<qC ∧ qC<2 := by
  obtain ⟨ha,hb⟩ := criticalQ_rational_bounds
  constructor
  · exact (by norm_num : (1:ℝ)<((39624/25000:ℚ):ℝ)).trans_le ha
  · exact hb.trans_lt (by norm_num)
end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
open Set
set_option autoImplicit false
private def walshSwap (i : Fin 4) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![1,0,3,2],![2,3,0,1],![3,2,1,0]] i

def walshEquiv (i : Fin 4) : Fin 4 ≃ Fin 4 where
  toFun := walshSwap i
  invFun := walshSwap i
  left_inv j := by fin_cases i <;> fin_cases j <;> rfl
  right_inv j := by fin_cases i <;> fin_cases j <;> rfl
end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def rayLeft : Fin 3 → Fin 3 := ![1,0,0]
def rayRight : Fin 3 → Fin 3 := ![2,2,1]

def walshSign {R : Type*} [One R] [Neg R] : Fin 4 → Fin 3 → R :=
  ![![1,1,1],![1,-1,-1],![-1,1,-1],![-1,-1,1]]

noncomputable def walshImbalance (w : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![w 0+w 1-1/2,w 0+w 2-1/2,w 0+w 3-1/2]

private theorem walsh_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl
private theorem walsh_vec_four_two {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 2=c := rfl
private theorem walsh_vec_four_three {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 3=d := rfl

theorem walshSign_abs (i : Fin 4) (j : Fin 3) : |(walshSign i j:ℝ)|=1 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [walshSign,walsh_vec_three_two,walsh_vec_four_two,walsh_vec_four_three]

theorem walshSign_sq (i : Fin 4) (j : Fin 3) : (walshSign i j:ℝ)^2=1 := by
  rw [←sq_abs,walshSign_abs,one_pow]

theorem walshSign_products (i : Fin 4) (j : Fin 3) :
    (walshSign i (rayLeft j):ℝ)*walshSign i (rayRight j)=walshSign i j ∧
    (walshSign i j:ℝ)*walshSign i (rayLeft j)=walshSign i (rayRight j) ∧
    (walshSign i j:ℝ)*walshSign i (rayRight j)=walshSign i (rayLeft j) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rayLeft,rayRight,walshSign,walsh_vec_three_two,walsh_vec_four_two,walsh_vec_four_three]

theorem walshSign_sum {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (j : Fin 3) :
    (∑ i,w i*walshSign i j)=2*walshImbalance w j := by
  rw [Fin.sum_univ_four] at hW
  rw [Fin.sum_univ_four]
  fin_cases j
  · change w 0*1+w 1*1+w 2*(-1)+w 3*(-1)=2*(w 0+w 1-1/2)
    linarith only [hW]
  · change w 0*1+w 1*(-1)+w 2*1+w 3*(-1)=2*(w 0+w 2-1/2)
    linarith only [hW]
  · change w 0*1+w 1*(-1)+w 2*(-1)+w 3*1=2*(w 0+w 3-1/2)
    linarith only [hW]

theorem walshImbalance_norm2 {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) :
    (∑ j,(walshImbalance w j)^2)=∑ i,(w i-1/4)^2 := by
  rw [Fin.sum_univ_four] at hW
  simp only [Fin.sum_univ_three,Fin.sum_univ_four,walshImbalance,Matrix.cons_val_zero,
    Matrix.cons_val_one,walsh_vec_three_two]
  linear_combination (2*w 0-1/2)*hW

theorem walshImbalance_abs_le {w : Fin 4 → ℝ} {R : ℝ}
    (hW : ∑ i,w i=1) (hR : 0≤R) (hD : ∑ i,(w i-1/4)^2≤R^2) (j : Fin 3) :
    |walshImbalance w j|≤R := by
  have h := Finset.single_le_sum (s:=Finset.univ) (fun k _ => sq_nonneg (walshImbalance w k))
    (Finset.mem_univ j)
  rw [walshImbalance_norm2 hW] at h
  have H : |walshImbalance w j|^2≤R^2 := by rw [sq_abs]; exact h.trans hD
  exact (sq_le_sq₀ (abs_nonneg _) hR).mp H

theorem walshCenter_chart (i : Fin 4) (j : Fin 3) (b c : ℝ) :
    signCenters (rayPoint j b c 0) (rayPoint j b c 1) (rayPoint j b c 2) i=
      walshSign i j+walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c := by
  fin_cases i <;> fin_cases j <;>
    simp [rayPoint,rayLeft,rayRight,signCenters,walshSign,walsh_vec_three_two,
      walsh_vec_four_two,walsh_vec_four_three] <;> ring

theorem walshPair_secondMoment {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (j : Fin 3) (b c : ℝ) :
    (∑ i,w i*(walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c)^2)=
      b^2+c^2+4*walshImbalance w j*b*c := by
  have he (i : Fin 4) :
      (walshSign i (rayLeft j)*b+walshSign i (rayRight j)*c)^2=b^2+c^2+2*b*c*walshSign i j := by
    calc
      _ = (walshSign i (rayLeft j):ℝ)^2*b^2+(walshSign i (rayRight j):ℝ)^2*c^2+
          2*b*c*(walshSign i (rayLeft j)*walshSign i (rayRight j)) := by ring
      _ = _ := by rw [walshSign_sq,walshSign_sq,(walshSign_products i j).1,one_mul,one_mul]
  calc
    _ = ∑ i,(w i*(b^2+c^2)+(2*b*c)*(w i*walshSign i j)) := by
      exact Finset.sum_congr rfl fun i _ => by rw [he]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hW,walshSign_sum hW,one_mul]
      ring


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
namespace HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

private def box_0 : RatInterval := ⟨(4953/3125:ℚ), (396241/250000:ℚ)⟩

private theorem bounded_0 : box_0.Contains criticalQ := RatInterval.contains_of_endpoints (show (⟨(39624/25000:ℚ), (396241/250000:ℚ)⟩ : RatInterval).Contains criticalQ from criticalQ_rational_bounds) (by decide +kernel) (by decide +kernel)

private def box_1 : RatInterval := ⟨(1:ℚ), (1:ℚ)⟩

private theorem bounded_1 : box_1.Contains (((1:ℚ)):ℝ) := RatInterval.point_contains (1:ℚ)

private def box_2 : RatInterval := ⟨(2:ℚ), (2:ℚ)⟩

private theorem bounded_2 : box_2.Contains (((2:ℚ)):ℝ) := RatInterval.point_contains (2:ℚ)

private def box_3 : RatInterval := ⟨(3:ℚ), (3:ℚ)⟩

private theorem bounded_3 : box_3.Contains (((3:ℚ)):ℝ) := RatInterval.point_contains (3:ℚ)

private def box_4 : RatInterval := ⟨(13/200:ℚ), (13/200:ℚ)⟩

private theorem bounded_4 : box_4.Contains (((13/200:ℚ)):ℝ) := RatInterval.point_contains (13/200:ℚ)

private def box_5 : RatInterval := ⟨(7/25:ℚ), (7/25:ℚ)⟩

private theorem bounded_5 : box_5.Contains (((7/25:ℚ)):ℝ) := RatInterval.point_contains (7/25:ℚ)

private def box_6 : RatInterval := ⟨(7/4:ℚ), (7/4:ℚ)⟩

private theorem bounded_6 : box_6.Contains (((7/4:ℚ)):ℝ) := RatInterval.point_contains (7/4:ℚ)

private def box_7 : RatInterval := ⟨(67/50:ℚ), (67/50:ℚ)⟩

private theorem bounded_7 : box_7.Contains (((67/50:ℚ)):ℝ) := RatInterval.point_contains (67/50:ℚ)

private def box_8 : RatInterval := ⟨(103759/250000:ℚ), (1297/3125:ℚ)⟩

private theorem bounded_8 : box_8.Contains ((((2:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_0) (by decide +kernel) (by decide +kernel)

private def box_9 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_9 : box_9.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_10 : RatInterval := ⟨(17095069098269/10000000000000:ℚ), (2136898249453/1250000000000:ℚ)⟩

private theorem bounded_10 : box_10.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_9 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_11 : RatInterval := ⟨(27095069098269/10000000000000:ℚ), (3386898249453/1250000000000:ℚ)⟩

private theorem bounded_11 : box_11.Contains ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_10) (by decide +kernel) (by decide +kernel)

private def box_12 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_12 : box_12.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_13 : RatInterval := ⟨(91/800:ℚ), (91/800:ℚ)⟩

private theorem bounded_13 : box_13.Contains ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_6 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_14 : RatInterval := ⟨(709/800:ℚ), (709/800:ℚ)⟩

private theorem bounded_14 : box_14.Contains ((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_13) (by decide +kernel) (by decide +kernel)

private def lower_15 : PowerIntervalCertificate := ⟨⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩, ⟨709, 400, -1⟩, ⟨9511165642871, 5000000000000, -1⟩, ⟨2377792559251, 1250000000000, -1⟩⟩
private def upper_15 : PowerIntervalCertificate := ⟨⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩, ⟨709, 400, -1⟩, ⟨9511165642871, 5000000000000, -1⟩, ⟨2377792559251, 1250000000000, -1⟩⟩

private def box_15 : RatInterval := ⟨(9511165642871/10000000000000:ℚ), (2377792559251/2500000000000:ℚ)⟩

private theorem bounded_15 : box_15.Contains (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_15) (right:=upper_15) bounded_14 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_16 : RatInterval := ⟨(1230048428161/2000000000000:ℚ), (3075143583681/5000000000000:ℚ)⟩

private theorem bounded_16 : box_16.Contains ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_12 bounded_15 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_17 : RatInterval := ⟨(1651/3125:ℚ), (2641606666667/5000000000000:ℚ)⟩

private theorem bounded_17 : box_17.Contains (criticalQ / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_18 : RatInterval := ⟨(7/2:ℚ), (7/2:ℚ)⟩

private theorem bounded_18 : box_18.Contains ((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_19 : RatInterval := ⟨(1345365468301/1250000000000:ℚ), (2690750635721/2500000000000:ℚ)⟩

private theorem bounded_19 : box_19.Contains (((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_16 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_20 : RatInterval := ⟨(9417558278107/5000000000000:ℚ), (18835254450047/10000000000000:ℚ)⟩

private theorem bounded_20 : box_20.Contains ((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_19 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_21 : RatInterval := ⟨(9417558278107/10000000000000:ℚ), (147150425391/156250000000:ℚ)⟩

private theorem bounded_21 : box_21.Contains (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_20 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_22 : RatInterval := ⟨(399724574609/156250000000:ℚ), (25582441721893/10000000000000:ℚ)⟩

private theorem bounded_22 : box_22.Contains (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_18 bounded_21) (by decide +kernel) (by decide +kernel)

private def box_23 : RatInterval := ⟨(540627167379/400000000000:ℚ), (2703149944087/2000000000000:ℚ)⟩

private theorem bounded_23 : box_23.Contains ((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_17 bounded_22 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_24 : RatInterval := ⟨(1828/3125:ℚ), (146241/250000:ℚ)⟩

private theorem bounded_24 : box_24.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_25 : RatInterval := ⟨(9054084/9765625:ℚ), (57946680081/62500000000:ℚ)⟩

private theorem bounded_25 : box_25.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_24 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_26 : RatInterval := ⟨(13/100:ℚ), (13/100:ℚ)⟩

private theorem bounded_26 : box_26.Contains ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_27 : RatInterval := ⟨(113/100:ℚ), (113/100:ℚ)⟩

private theorem bounded_27 : box_27.Contains ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_26) (by decide +kernel) (by decide +kernel)

private def box_28 : RatInterval := ⟨(255777873/244140625:ℚ), (2095351951729/2000000000000:ℚ)⟩

private theorem bounded_28 : box_28.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_25 bounded_27 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_29 : RatInterval := ⟨(6:ℚ), (6:ℚ)⟩

private theorem bounded_29 : box_29.Contains (((6:ℚ)):ℝ) := RatInterval.point_contains (6:ℚ)

private def box_30 : RatInterval := ⟨(91/800:ℚ), (91/800:ℚ)⟩

private theorem bounded_30 : box_30.Contains ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_6 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_31 : RatInterval := ⟨(709/800:ℚ), (709/800:ℚ)⟩

private theorem bounded_31 : box_31.Contains ((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_30) (by decide +kernel) (by decide +kernel)

private def box_32 : RatInterval := ⟨(97/160:ℚ), (97/160:ℚ)⟩

private theorem bounded_32 : box_32.Contains (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_31 bounded_5) (by decide +kernel) (by decide +kernel)

private def lower_33 : PowerIntervalCertificate := ⟨⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩, ⟨97, 80, -1⟩, ⟨8124409082289, 5000000000000, -1⟩, ⟨8124425346167, 5000000000000, -1⟩⟩
private def upper_33 : PowerIntervalCertificate := ⟨⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩, ⟨97, 80, -1⟩, ⟨8124409082289, 5000000000000, -1⟩, ⟨8124425346167, 5000000000000, -1⟩⟩

private def box_33 : RatInterval := ⟨(8124409082289/10000000000000:ℚ), (8124425346167/10000000000000:ℚ)⟩

private theorem bounded_33 : box_33.Contains ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_33) (right:=upper_33) bounded_32 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_34 : RatInterval := ⟨(24373227246867/5000000000000:ℚ), (24373276038501/5000000000000:ℚ)⟩

private theorem bounded_34 : box_34.Contains ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_29 bounded_33 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_35 : RatInterval := ⟨(537302703047/2500000000000:ℚ), (537308808787/2500000000000:ℚ)⟩

private theorem bounded_35 : box_35.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_28 bounded_34 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_36 : RatInterval := ⟨(3333333333333/10000000000000:ℚ), (1666666666667/5000000000000:ℚ)⟩

private theorem bounded_36 : box_36.Contains ((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_37 : RatInterval := ⟨(871/10000:ℚ), (871/10000:ℚ)⟩

private theorem bounded_37 : box_37.Contains ((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_38 : RatInterval := ⟨(11323/2000000:ℚ), (11323/2000000:ℚ)⟩

private theorem bounded_38 : box_38.Contains (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_37 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_39 : RatInterval := ⟨(3276718333333/10000000000000:ℚ), (1638359166667/5000000000000:ℚ)⟩

private theorem bounded_39 : box_39.Contains (((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_36 bounded_38) (by decide +kernel) (by decide +kernel)

private def lower_40 : PowerIntervalCertificate := ⟨⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩, ⟨28, 25, -2⟩, ⟨2947938870957, 2500000000000, -1⟩, ⟨5895907762993, 5000000000000, -1⟩⟩
private def upper_40 : PowerIntervalCertificate := ⟨⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩, ⟨28, 25, -2⟩, ⟨2947938870957, 2500000000000, -1⟩, ⟨5895907762993, 5000000000000, -1⟩⟩

private def box_40 : RatInterval := ⟨(2947938870957/5000000000000:ℚ), (5895907762993/10000000000000:ℚ)⟩

private theorem bounded_40 : box_40.Contains ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_40) (right:=upper_40) bounded_5 bounded_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_41 : RatInterval := ⟨(633574209513/5000000000000:ℚ), (1267169270741/10000000000000:ℚ)⟩

private theorem bounded_41 : box_41.Contains ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_35 bounded_40 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_42 : RatInterval := ⟨(31399204103/156250000000:ℚ), (502392478577/2500000000000:ℚ)⟩

private theorem bounded_42 : box_42.Contains ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_39 bounded_41) (by decide +kernel) (by decide +kernel)

private def box_43 : RatInterval := ⟨(9906/3125:ℚ), (396241/125000:ℚ)⟩

private theorem bounded_43 : box_43.Contains ((((2:ℚ)):ℝ) * criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_0 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_44 : RatInterval := ⟨(3302/3125:ℚ), (10566426666667/10000000000000:ℚ)⟩

private theorem bounded_44 : box_44.Contains (((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_43 bounded_3 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_45 : RatInterval := ⟨(1230048428161/1000000000000:ℚ), (3075143583681/2500000000000:ℚ)⟩

private theorem bounded_45 : box_45.Contains ((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_16 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_46 : RatInterval := ⟨(21525847492817/10000000000000:ℚ), (21526005085767/10000000000000:ℚ)⟩

private theorem bounded_46 : box_46.Contains (((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_45 bounded_6 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_47 : RatInterval := ⟨(1399180087033/10000000000000:ℚ), (55967613223/400000000000:ℚ)⟩

private theorem bounded_47 : box_47.Contains ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_46 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_48 : RatInterval := ⟨(11399180087033/10000000000000:ℚ), (455967613223/400000000000:ℚ)⟩

private theorem bounded_48 : box_48.Contains ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_1 bounded_47) (by decide +kernel) (by decide +kernel)

private def box_49 : RatInterval := ⟨(6022414823581/5000000000000:ℚ), (12044870868741/10000000000000:ℚ)⟩

private theorem bounded_49 : box_49.Contains ((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_44 bounded_48 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_50 : RatInterval := ⟨(1261858313501/2000000000000:ℚ), (630930749041/1000000000000:ℚ)⟩

private theorem bounded_50 : box_50.Contains ((((1:ℚ)):ℝ) / criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_0 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_51 : RatInterval := ⟨(369069250959/1000000000000:ℚ), (738141686499/2000000000000:ℚ)⟩

private theorem bounded_51 : box_51.Contains ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_50) (by decide +kernel) (by decide +kernel)

private def box_52 : RatInterval := ⟨(369069250959/500000000000:ℚ), (738141686499/1000000000000:ℚ)⟩

private theorem bounded_52 : box_52.Contains ((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_51 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_53 : RatInterval := ⟨(88785/32768:ℚ), (44393/16384:ℚ)⟩

private theorem bounded_53 : box_53.Contains ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints bounded_11 (by decide +kernel) (by decide +kernel)

private def lower_54 : PowerIntervalCertificate := ⟨⟨(16555017732439/10000000000000:ℚ), (3311022345783/2000000000000:ℚ)⟩, ⟨6022414823581, 5000000000000, 0⟩, ⟨16555017732439, 10000000000000, 0⟩, ⟨3311022345783, 2000000000000, 0⟩⟩
private def upper_54 : PowerIntervalCertificate := ⟨⟨(16555171245223/10000000000000:ℚ), (16555265244299/10000000000000:ℚ)⟩, ⟨12044870868741, 10000000000000, 0⟩, ⟨16555171245223, 10000000000000, 0⟩, ⟨16555265244299, 10000000000000, 0⟩⟩

private def box_54 : RatInterval := ⟨(16555017732439/10000000000000:ℚ), (16555265244299/10000000000000:ℚ)⟩

private theorem bounded_54 : box_54.Contains (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_rpow_of_certificates (left:=lower_54) (right:=upper_54) bounded_49 bounded_53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_55 : RatInterval := ⟨(1527486998531/1250000000000:ℚ), (6110065703933/5000000000000:ℚ)⟩

private theorem bounded_55 : box_55.Contains (((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_52 bounded_54 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_56 : RatInterval := ⟨(7095069098269/10000000000000:ℚ), (886898249453/1250000000000:ℚ)⟩

private theorem bounded_56 : box_56.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_2) (by decide +kernel) (by decide +kernel)

private def box_57 : RatInterval := ⟨(23249/32768:ℚ), (11625/16384:ℚ)⟩

private theorem bounded_57 : box_57.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints bounded_56 (by decide +kernel) (by decide +kernel)

private def lower_58 : PowerIntervalCertificate := ⟨⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩, ⟨26, 25, -4⟩, ⟨359469494209, 312500000000, -3⟩, ⟨1437997923543, 1250000000000, -3⟩⟩
private def upper_58 : PowerIntervalCertificate := ⟨⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩, ⟨26, 25, -4⟩, ⟨359469494209, 312500000000, -3⟩, ⟨1437997923543, 1250000000000, -3⟩⟩

private def box_58 : RatInterval := ⟨(359469494209/2500000000000:ℚ), (1437997923543/10000000000000:ℚ)⟩

private theorem bounded_58 : box_58.Contains ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_58) (right:=upper_58) bounded_4 bounded_57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_59 : RatInterval := ⟨(219633991509/1250000000000:ℚ), (878626179497/5000000000000:ℚ)⟩

private theorem bounded_59 : box_59.Contains ((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_55 bounded_58 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_60 : RatInterval := ⟨(637010976449/2000000000000:ℚ), (1592547984831/5000000000000:ℚ)⟩

private theorem bounded_60 : box_60.Contains (criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_42 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_61 : RatInterval := ⟨(17095069098269/10000000000000:ℚ), (2136898249453/1250000000000:ℚ)⟩

private theorem bounded_61 : box_61.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_62 : RatInterval := ⟨(56017/32768:ℚ), (28009/16384:ℚ)⟩

private theorem bounded_62 : box_62.Contains (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints bounded_61 (by decide +kernel) (by decide +kernel)

private def lower_63 : PowerIntervalCertificate := ⟨⟨(1414365435023/10000000000000:ℚ), (707207409679/5000000000000:ℚ)⟩, ⟨637010976449, 500000000000, -2⟩, ⟨1414365435023, 1250000000000, -3⟩, ⟨707207409679, 625000000000, -3⟩⟩
private def upper_63 : PowerIntervalCertificate := ⟨⟨(11049973643/78125000000:ℚ), (1414446011171/10000000000000:ℚ)⟩, ⟨1592547984831, 1250000000000, -2⟩, ⟨11049973643, 9765625000, -3⟩, ⟨1414446011171, 1250000000000, -3⟩⟩

private def box_63 : RatInterval := ⟨(1414365435023/10000000000000:ℚ), (1414446011171/10000000000000:ℚ)⟩

private theorem bounded_63 : box_63.Contains ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_63) (right:=upper_63) bounded_60 bounded_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_64 : RatInterval := ⟨(6211166485659/5000000000000:ℚ), (12424316343431/10000000000000:ℚ)⟩

private theorem bounded_64 : box_64.Contains (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_59 bounded_63 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_65 : RatInterval := ⟨(4627167379/400000000000:ℚ), (23149944087/2000000000000:ℚ)⟩

private theorem bounded_65 : box_65.Contains (((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) - (((67/50:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_23 bounded_7) (by decide +kernel) (by decide +kernel)

private def box_66 : RatInterval := ⟨(975683656569/10000000000000:ℚ), (488833514341/5000000000000:ℚ)⟩

private theorem bounded_66 : box_66.Contains ((((67/50:ℚ)):ℝ) - (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_7 bounded_64) (by decide +kernel) (by decide +kernel)

theorem uniform_numeric_axis : 0<(((criticalQ / (((3:ℚ)):ℝ)) * (((((2:ℚ)):ℝ) * (((7/4:ℚ)):ℝ)) - (((((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) * (((7/4:ℚ)):ℝ)) * (((7/4:ℚ)):ℝ)) / (((2:ℚ)):ℝ)))) - (((67/50:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_65.lo:ℝ) := by norm_num [box_65]
  exact h.trans_le bounded_65.1

theorem uniform_numeric_floor : 0<((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_42.lo:ℝ) := by norm_num [box_42]
  exact h.trans_le bounded_42.1

theorem uniform_numeric_penalty : 0<((((67/50:ℚ)):ℝ) - (((((((2:ℚ)):ℝ) * ((((1:ℚ)):ℝ) - ((((1:ℚ)):ℝ) / criticalQ))) * (((((((2:ℚ)):ℝ) * criticalQ) / (((3:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) + ((((((2:ℚ)):ℝ) * ((criticalQ - (((1:ℚ)):ℝ)) / (((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * (((7/4:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) * ((((13/200:ℚ)):ℝ) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((2:ℚ)):ℝ)))) / ((criticalQ * ((((((1:ℚ)):ℝ) / (((3:ℚ)):ℝ)) - (((((67/50:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)) * (((13/200:ℚ)):ℝ))) - ((((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((13/200:ℚ)):ℝ)))) / ((((6:ℚ)):ℝ) * ((((((1:ℚ)):ℝ) - ((((7/4:ℚ)):ℝ) * (((13/200:ℚ)):ℝ))) - (((7/25:ℚ)):ℝ)) ^ ((((2:ℚ)):ℝ) - criticalQ)))) * ((((7/25:ℚ)):ℝ) ^ ((((2:ℚ)):ℝ) - criticalQ))))) ^ (((((1:ℚ)):ℝ) + ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) - (((1:ℚ)):ℝ))))) := by
  have h : (0:ℝ)<(box_66.lo:ℝ) := by norm_num [box_66]
  exact h.trans_le bounded_66.1


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

local notation "qC" => criticalQ
local notation "uniformR" => (13/200:ℝ)
local notation "uniformK" => (7/4:ℝ)
local notation "uniformA" => (67/50:ℝ)

theorem criticalQ_two_power : (2:ℝ)^qC=3 := by
  have h := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
    show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h],
    Real.exp_log (show (0:ℝ)<3 by norm_num)]

theorem critical_scale_half (x : ℝ) : moment qC (x/2)=moment qC x/3 := by
  unfold moment
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),Real.div_rpow (abs_nonneg x) (by norm_num),
    criticalQ_two_power]

theorem uniform_axis_bound {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (hD : ∑ i,(w i-1/4)^2≤uniformR^2) (j : Fin 3) :
    (∑ i,w i*moment qC ((walshSign i j-uniformK*walshImbalance w j)/2))≤
      1/3-uniformA*(walshImbalance w j)^2 := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let η := walshImbalance w j
  let h := uniformK*η
  let B := (1:ℝ)-uniformK*uniformR
  let C := qC*(qC-1)/2*B^(qC-2)
  have hB : 0<B := by norm_num [B]
  have hη : |η|≤uniformR := walshImbalance_abs_le hW (by norm_num) hD j
  have hh : |h|≤uniformK*uniformR := by
    dsimp [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uniformK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  have hOne : moment qC 1=1 := by simp [moment]
  have hJ : signedMoment qC 1=1 := by simp [signedMoment]
  have point (i : Fin 4) :
      moment qC ((walshSign i j-h)/2)≤(1-qC*(walshSign i j)*h+C*h^2)/3 := by
    let s : ℝ := walshSign i j
    have hS : |s|=1 := walshSign_abs i j
    have hS₂ : s^2=1 := walshSign_sq i j
    have hs : s*h≤uniformK*uniformR := by
      have H := le_abs_self (s*h)
      rw [abs_mul,hS,one_mul] at H
      exact H.trans hh
    have hSide : B≤1+ -(s*h) := by dsimp [B]; linarith only [hs]
    have HH := moment_taylor_upper_smooth hq hq₂.le hB
      (Or.inl ⟨show B≤(1:ℝ) by norm_num [B],hSide⟩)
    rw [hOne,hJ,mul_one,neg_sq,mul_pow,hS₂,one_mul] at HH
    have he : s-h=s*(1+ -(s*h)) := by nlinarith only [hS₂,congrArg (fun t : ℝ => h*t) hS₂]
    change moment qC ((s-h)/2)≤(1-qC*s*h+C*h^2)/3
    change moment qC (1+ -(s*h))≤1+qC* -(s*h)+C*h^2 at HH
    rw [critical_scale_half,he,edge_moment_scale,moment,hS,Real.one_rpow,one_mul]
    exact div_le_div_of_nonneg_right (by nlinarith only [HH]) (by norm_num)
  calc
    _ ≤ ∑ i,w i*((1-qC*(walshSign i j)*h+C*h^2)/3) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
    _ = (1-2*qC*η*h+C*h^2)/3 := by
      calc
        _ = ∑ i,((w i*(1+C*h^2))-(qC*h)*(w i*walshSign i j))/3 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.mul_sum,hW,
            walshSign_sum hW,one_mul]
          change _ = (1-2*qC*η*h+C*h^2)/3
          ring
    _ ≤ _ := by
      have H := uniform_numeric_axis
      push_cast at H
      have hp : B^(qC-2)=1/B^(2-qC) := by
        rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hB.le,one_div]
      have E : (1-2*qC*η*h+C*h^2)/3=
          1/3-(qC/3*(2*uniformK-(qC-1)/B^(2-qC)*uniformK*uniformK/2))*η^2 := by
        dsimp only [h,C]
        rw [hp]
        ring
      rw [E]
      have HH : uniformA≤qC/3*(2*uniformK-(qC-1)/B^(2-qC)*uniformK*uniformK/2) := by
        dsimp [B]
        linarith only [H]
      nlinarith only [mul_le_mul_of_nonneg_right HH (sq_nonneg η)]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uA" => (67/50:ℝ)
local notation "uS" => (7/25:ℝ)

noncomputable def uniformP : ℝ := 1+1/(qC-1)
noncomputable def uniformAxisCurvature : ℝ := (qC-1)/(1-uK*uR)^(2-qC)
noncomputable def uniformTailCurvature : ℝ :=
  qC*(qC-1)*(1+2*uR)/(6*(1-uK*uR-uS)^(2-qC))
noncomputable def uniformFloor : ℝ :=
  1/3-uA*uR*uR-uniformTailCurvature*uS^(2-qC)
noncomputable def uniformGradient (r s : ℝ) : ℝ :=
  (2*qC/3)*((1+uniformAxisCurvature*uK*uR)*|r|+uniformAxisCurvature*uK*uR*|s|)
noncomputable def uniformPenalty (g : ℝ) : ℝ :=
  (1-1/qC)*g^uniformP/(qC*uniformFloor)^(uniformP-1)

noncomputable def uniformCoefficients (w : Fin 4 → ℝ) (j : Fin 3) : ℝ :=
  let η := walshImbalance w
  1/3-uA*(η j)^2+
    uniformPenalty (uniformGradient (η (rayRight j)) (η (rayLeft j)))+
    uniformPenalty (uniformGradient (η (rayLeft j)) (η (rayRight j)))

theorem uniform_qp_conjugate : Real.HolderConjugate qC uniformP := by
  have hq := criticalQ_between_one_two.1
  have H := Real.HolderConjugate.conjExponent hq
  have E : Real.conjExponent qC=uniformP := by
    unfold Real.conjExponent uniformP
    field_simp [sub_ne_zero.mpr hq.ne'] <;> ring
  rwa [E] at H

theorem uniformP_gt_two : 2<uniformP := by
  have hq := criticalQ_between_one_two
  unfold uniformP
  have H : 1<1/(qC-1) := (lt_div_iff₀ (sub_pos.mpr hq.1)).mpr (by linarith only [hq.2])
  linarith only [H]

theorem uniformAxisCurvature_nonneg : 0≤uniformAxisCurvature := by
  unfold uniformAxisCurvature
  exact div_nonneg (sub_nonneg.mpr criticalQ_between_one_two.1.le)
    (Real.rpow_nonneg (by norm_num) _)

theorem uniformTailCurvature_nonneg : 0≤uniformTailCurvature := by
  have hq := criticalQ_between_one_two.1
  unfold uniformTailCurvature
  exact div_nonneg (mul_nonneg (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)) (by norm_num))
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))

theorem uniformFloor_positive : 0<uniformFloor := by
  unfold uniformFloor uniformTailCurvature
  simpa only [Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] using uniform_numeric_floor

theorem uniformGradient_nonneg (r s : ℝ) : 0≤uniformGradient r s := by
  unfold uniformGradient
  have hc := uniformAxisCurvature_nonneg
  have hq := criticalQ_between_one_two.1
  positivity

theorem uniformPenalty_nonneg {g : ℝ} (hg : 0≤g) : 0≤uniformPenalty g := by
  unfold uniformPenalty
  have hq := criticalQ_between_one_two.1
  have hq₀ := zero_lt_one.trans hq
  have h := sub_nonneg.mpr ((div_le_one hq₀).mpr hq.le)
  exact div_nonneg (mul_nonneg h (Real.rpow_nonneg hg _))
    (Real.rpow_nonneg (mul_nonneg hq₀.le uniformFloor_positive.le) _)

theorem uniform_weighted_young {g v : ℝ} (hg : 0≤g) (hv : 0≤v) :
    g*v≤uniformFloor*v^qC+uniformPenalty g := by
  let m := uniformFloor
  let p := uniformP
  let c := qC*m
  have hc : 0<c := mul_pos (zero_lt_one.trans criticalQ_between_one_two.1) uniformFloor_positive
  have hpq := uniform_qp_conjugate
  have hroot := Real.rpow_pos_of_pos hc (1/qC)
  have powq : (c^(1/qC))^qC=c := by
    rw [←Real.rpow_mul hc.le,div_mul_cancel₀ _ hpq.ne_zero,Real.rpow_one]
  have p_div_q : p/qC=p-1 := by
    have H := hpq.inv_add_inv_eq_one
    have hh := congrArg (fun t : ℝ => p*t) H
    have pp : p*(1/p)=1 := mul_one_div_cancel hpq.symm.ne_zero
    change p*(qC⁻¹+p⁻¹)=p*1 at hh
    rw [mul_one,mul_add,show p*p⁻¹=1 by simpa only [one_div] using pp] at hh
    rw [div_eq_mul_inv]
    linarith only [hh]
  have powp : (c^(1/qC))^p=c^(p-1) := by
    rw [←Real.rpow_mul hc.le,show 1/qC*p=p/qC by ring,p_div_q]
  have left : (c^(1/qC)*v)^qC/qC=m*v^qC := by
    rw [Real.mul_rpow hroot.le hv,powq]
    dsimp [c]
    field_simp [hpq.ne_zero]
  have right : (g/c^(1/qC))^p/p=uniformPenalty g := by
    rw [Real.div_rpow hg hroot.le,powp]
    have coef : 1/p=1-1/qC := by
      have H := hpq.inv_add_inv_eq_one
      simpa only [one_div,eq_sub_iff_add_eq,add_comm] using H
    unfold uniformPenalty
    change _=(1-1/qC)*g^p/c^(p-1)
    rw [←coef]
    ring
  have H := Real.young_inequality_of_nonneg (mul_nonneg hroot.le hv) (div_nonneg hg hroot.le) hpq
  change (c^(1/qC)*v)*(g/c^(1/qC))≤(c^(1/qC)*v)^qC/qC+(g/c^(1/qC))^p/p at H
  rw [left,right] at H
  have eq : (c^(1/qC)*v)*(g/c^(1/qC))=g*v := by field_simp [hroot.ne'] <;> ring
  rwa [eq] at H

theorem uniform_coefficients_floor (w : Fin 4 → ℝ) (j : Fin 3) :
    1/3-uA*(walshImbalance w j)^2≤uniformCoefficients w j := by
  unfold uniformCoefficients
  have hL := uniformPenalty_nonneg (uniformGradient_nonneg
    (walshImbalance w (rayRight j)) (walshImbalance w (rayLeft j)))
  have hR := uniformPenalty_nonneg (uniformGradient_nonneg
    (walshImbalance w (rayLeft j)) (walshImbalance w (rayRight j)))
  linarith only [hL,hR]

theorem uniform_coefficients_ge_tail
    {w : Fin 4 → ℝ} (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) : uniformFloor+uniformTailCurvature*uS^(2-qC)≤uniformCoefficients w j := by
  have H := walshImbalance_abs_le hW (by norm_num) hD j
  have H' : (walshImbalance w j)^2≤uR^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have J := mul_le_mul_of_nonneg_left H' (by norm_num : (0:ℝ)≤uA)
  have K := uniform_coefficients_floor w j
  unfold uniformFloor
  linarith only [J,K]

noncomputable def uniformGradientMass : ℝ :=
  (2*qC/3)*(1+2*uniformAxisCurvature*uK*uR)

noncomputable def uniformPenaltyFactor : ℝ :=
  (1-1/qC)/(qC*uniformFloor)^(uniformP-1)

private theorem uniformPenalty_eq_factor (g : ℝ) :
    uniformPenalty g=uniformPenaltyFactor*g^uniformP := by
  unfold uniformPenalty uniformPenaltyFactor
  ring

private theorem uniformPenaltyFactor_nonneg : 0≤uniformPenaltyFactor := by
  rw [←mul_one uniformPenaltyFactor,←Real.one_rpow uniformP,←uniformPenalty_eq_factor]
  exact uniformPenalty_nonneg zero_le_one

private theorem uniformGradientMass_nonneg : 0≤uniformGradientMass := by
  unfold uniformGradientMass
  have hc := uniformAxisCurvature_nonneg
  have hq := criticalQ_between_one_two.1
  positivity

private theorem uniform_pair_penalty (x y : ℝ) :
    uniformPenalty (uniformGradient x y)+uniformPenalty (uniformGradient y x)≤
      uniformPenaltyFactor*uniformGradientMass^uniformP*(|x|^uniformP+|y|^uniformP) := by
  let s := uniformAxisCurvature*uK*uR
  let A := (1+s)/(1+2*s)
  let B := s/(1+2*s)
  have hs : 0≤s := mul_nonneg (mul_nonneg uniformAxisCurvature_nonneg (by norm_num)) (by norm_num)
  have hs' : 0<1+2*s := by linarith only [hs]
  have ha : 0≤A := div_nonneg (by linarith only [hs]) hs'.le
  have hb : 0≤B := div_nonneg hs hs'.le
  have hsum : A+B=1 := by dsimp [A,B]; field_simp [hs'.ne'] <;> ring
  have e (u v : ℝ) : uniformGradient u v=uniformGradientMass*(A * |u| + B * |v|) := by
    have H : uniformGradientMass=(2*qC/3)*(1+2*s) := by
      unfold uniformGradientMass
      dsimp [s]
      ring
    rw [H]
    unfold uniformGradient
    change (2*qC/3)*((1+s) * |u| + s * |v|) = _
    dsimp only [A,B]
    field_simp [hs'.ne'] <;> ring
  have hp : 1≤uniformP := (by norm_num : (1:ℝ)≤2).trans uniformP_gt_two.le
  have convex_power (u v : ℝ) :
      (A * |u| + B * |v|)^uniformP≤A*|u|^uniformP+B*|v|^uniformP := by
    have hu := abs_nonneg u
    have hv := abs_nonneg v
    have H := (moment_convex hp).2 (mem_univ |u|) (mem_univ |v|) ha hb hsum
    simpa only [smul_eq_mul,moment,abs_abs,abs_of_nonneg (add_nonneg (mul_nonneg ha hu) (mul_nonneg hb hv))]
      using H
  simp only [uniformPenalty_eq_factor,e,
    Real.mul_rpow uniformGradientMass_nonneg (add_nonneg (mul_nonneg ha (abs_nonneg _))
      (mul_nonneg hb (abs_nonneg _)))]
  have H := add_le_add (convex_power x y) (convex_power y x)
  have U : A*|x|^uniformP+B*|y|^uniformP+(A*|y|^uniformP+B*|x|^uniformP)=
      |x|^uniformP+|y|^uniformP := by
    calc
      _ = (A+B)*(|x|^uniformP+|y|^uniformP) := by ring
      _ = _ := by rw [hsum,one_mul]
  rw [U] at H
  have G := mul_le_mul_of_nonneg_left H (mul_nonneg uniformPenaltyFactor_nonneg
    (Real.rpow_nonneg uniformGradientMass_nonneg uniformP))
  nlinarith only [G]

private theorem uniform_imbalance_power {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) (j : Fin 3) :
    |walshImbalance w j|^uniformP≤uR^(uniformP-2)*(walshImbalance w j)^2 := by
  let x := walshImbalance w j
  have h := walshImbalance_abs_le hW (by norm_num) hD j
  have hp := uniformP_gt_two
  by_cases h0 : x=0
  · change |x|^uniformP≤uR^(uniformP-2)*x^2
    simp [h0,Real.zero_rpow (lt_trans (by norm_num : (0:ℝ)<2) hp).ne']
  · have hbase : 0 < |x| := abs_pos.mpr h0
    have hq : |x|^uniformP=|x|^(uniformP-2)*x^2 := by
      calc
        _ = |x|^(uniformP-2)*|x|^((2:ℕ):ℝ) := by rw [←Real.rpow_add hbase]; congr 1; push_cast; ring
        _ = _ := by rw [Real.rpow_natCast,sq_abs]
    change |x|^uniformP≤uR^(uniformP-2)*x^2
    rw [hq]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbase.le h (sub_nonneg.mpr hp.le))
      (sq_nonneg _)

theorem uniform_coefficients_sum {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) : (∑ j,uniformCoefficients w j)≤1 := by
  let η := walshImbalance w
  let P := fun i j => uniformPenalty (uniformGradient (η i) (η j))
  let A := uniformPenaltyFactor*uniformGradientMass^uniformP
  have hA : 0≤A := mul_nonneg uniformPenaltyFactor_nonneg (Real.rpow_nonneg uniformGradientMass_nonneg _)
  have hGain : 2*A*uR^(uniformP-2)≤uA := by
    have H := uniform_numeric_penalty
    push_cast at H
    have V : 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
        (qC*uniformFloor)^(uniformP-1)≤uA := (sub_pos.mp H).le
    calc
      _ = 2*(1-1/qC)*uniformGradientMass^uniformP*uR^(uniformP-2)/
          (qC*uniformFloor)^(uniformP-1) := by dsimp [A,uniformPenaltyFactor]; ring
      _ ≤ _ := V
  have p01 : P 0 1+P 1 0≤A*(|η 0|^uniformP+|η 1|^uniformP) := uniform_pair_penalty _ _
  have p02 : P 0 2+P 2 0≤A*(|η 0|^uniformP+|η 2|^uniformP) := uniform_pair_penalty _ _
  have p12 : P 1 2+P 2 1≤A*(|η 1|^uniformP+|η 2|^uniformP) := uniform_pair_penalty _ _
  have hp (j : Fin 3) : |η j|^uniformP≤uR^(uniformP-2)*(η j)^2 :=
    uniform_imbalance_power hW hD j
  have H := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hp 0) (hp 1)) (hp 2))
    (mul_nonneg (by norm_num : (0:ℝ)≤2) hA)
  have G := mul_le_mul_of_nonneg_right hGain (add_nonneg (add_nonneg
    (sq_nonneg (η 0)) (sq_nonneg (η 1))) (sq_nonneg (η 2)))
  rw [Fin.sum_univ_three]
  change (1/3-uA*(η 0)^2+P 2 1+P 1 2)+
    (1/3-uA*(η 1)^2+P 2 0+P 0 2)+(1/3-uA*(η 2)^2+P 1 0+P 0 1)≤1
  nlinarith only [p01,p02,p12,H,G]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1750000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)

private theorem uniform_axis_root_shift {z : ℝ} (hz : |z|≤uK*uR) :
    |(1+z)^(qC-1)-1|≤uniformAxisCurvature*|z| := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let B := (1:ℝ)-uK*uR
  have hB : 0<B := by norm_num [B]
  have h1 : B≤1 := by norm_num [B]
  have hz' : B≤1+z := by
    dsimp only [B]
    linarith only [(abs_le.mp hz).1]
  have H := signedMoment_lipschitz_separated hq hq₂.le hB (Or.inl ⟨h1,hz'⟩)
  simp only [signedMoment,if_pos (hB.le.trans hz'),if_pos zero_le_one,Real.one_rpow,add_sub_cancel_left] at H
  have eq : (qC-1)*B^(qC-2)=uniformAxisCurvature := by
    rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hB.le,←div_eq_mul_inv]
    rfl
  exact H.trans_eq (by rw [eq])

theorem uniform_chart_gradient {w : Fin 4 → ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j k l : Fin 3) (hSign : ∀ i,(walshSign i k:ℝ)*walshSign i j=walshSign i l) :
    |(qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-uK*walshImbalance w j))|≤
      uniformGradient (walshImbalance w l) (walshImbalance w k) := by
  let η := walshImbalance w
  let h := uK*η j
  let R := qC-1
  let f := (1-h)^R
  let g := (1+h)^R
  let A := (f+g)/2
  let B := (f-g)/2
  let E := uniformAxisCurvature*uK*uR
  have hη : |η j|≤uR := walshImbalance_abs_le hW (by norm_num) hD j
  have hh : |h|≤uK*uR := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hh
  have hc := uniformAxisCurvature_nonneg
  have ef : |f-1|≤E := by
    have H := uniform_axis_root_shift (z:= -h) (by simpa only [abs_neg] using hh)
    have G := mul_le_mul_of_nonneg_left hh hc
    simp only [abs_neg,←sub_eq_add_neg] at H
    exact H.trans (by dsimp [E]; linarith only [G])
  have eg : |g-1|≤E := by
    have H := (uniform_axis_root_shift hh).trans (mul_le_mul_of_nonneg_left hh hc)
    exact H.trans_eq (by dsimp [E]; ring)
  have hA₀ : 0≤A := div_nonneg
    (add_nonneg (Real.rpow_nonneg (by linarith only [hhi]) _) (Real.rpow_nonneg (by linarith only [hlo]) _))
    (by norm_num)
  have hA : |A|≤1+E := by
    rw [abs_of_nonneg hA₀]
    have H := (le_abs_self (f-1)).trans ef
    have G := (le_abs_self (g-1)).trans eg
    dsimp only [A]
    linarith only [H,G]
  have hB : |B|≤E := by
    have H : f-g=(f-1)-(g-1) := by ring
    unfold B
    rw [H,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have J := (abs_sub (f-1) (g-1)).trans (add_le_add ef eg)
    linarith only [J]
  have form (i : Fin 4) : signedMoment qC (walshSign i j-h)=walshSign i j*A+B := by
    have hs : (walshSign i j:ℝ)=1 ∨ (walshSign i j:ℝ)= -1 :=
      abs_eq_abs.mp (by rw [walshSign_abs,abs_one])
    rcases hs with he | he
    · rw [he,signedMoment,if_pos (by linarith only [hhi] : 0≤1-h)]
      dsimp [A,B,f,g,R]
      ring
    · rw [he,signedMoment,if_neg (by linarith only [hlo] : ¬(0:ℝ)≤ -1-h),
        show -(-1-h)=1+h by ring]
      dsimp [A,B,f,g,R]
      ring
  have H : (∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-h))=
      2*A*η l+2*B*η k := by
    calc
      _ = ∑ i,(A*(w i*walshSign i l)+B*(w i*walshSign i k)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [form]
        calc
          _ = A*w i*(walshSign i k*walshSign i j)+B*(w i*walshSign i k) := by ring
          _ = _ := by rw [hSign]; ring
      _ = _ := by
        rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,walshSign_sum hW l,walshSign_sum hW k]
        change _=2*A*η l+2*B*η k
        ring
  have hq : 0≤qC/3 := div_nonneg (zero_lt_one.trans criticalQ_between_one_two.1).le (by norm_num)
  change |(qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (walshSign i j-h))|≤_
  rw [H,abs_mul,abs_of_nonneg hq]
  have bound : |2*A*η l+2*B*η k|≤2*(1+E) * |η l| + 2*E * |η k| := by
    calc
      _ ≤ 2 * |A| * |η l| + 2 * |B| * |η k| := by
        simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] using
          abs_add_le (2*A*η l) (2*B*η k)
      _ ≤ 2*(1+E) * |η l| + 2*E * |η k| :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (by norm_num)) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (abs_nonneg _))
  calc
    _ ≤ (qC/3)*(2*(1+E) * |η l| + 2*E * |η k|) := mul_le_mul_of_nonneg_left bound hq
    _ = _ := by
      unfold uniformGradient
      dsimp [E,η]
      ring


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2200000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uS" => (7/25:ℝ)

theorem uniform_tail_square {v : ℝ} (hv : |v|≤uS) :
    v^2≤uS^(2-qC)*moment qC v := by
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  calc
    _ = |v|^((2-qC)+qC) := by
      rw [show (2-qC)+qC=(2:ℝ) by ring, show (2:ℝ)=(2:ℕ) by norm_num,
        Real.rpow_natCast,sq_abs]
    _ = |v|^(2-qC)*moment qC v := by
      rw [Real.rpow_add_of_nonneg (abs_nonneg _) (sub_nonneg.mpr hq₂.le)
        (zero_lt_one.trans hq).le, moment]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) hv (sub_nonneg.mpr hq₂.le))
      (Real.rpow_nonneg (abs_nonneg _) _)

theorem uniform_chart_taylor {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hw : ∀ i,0≤w i) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) (b c : ℝ) (hTail : |b|+|c|≤uS) :
    let h := uK*walshImbalance w j
    let x := fun i : Fin 4 => walshSign i j-h
    (∑ i,w i*moment qC ((signCenters (rayPoint j b c 0) (rayPoint j b c 1)
      (rayPoint j b c 2) i-h)/2))≤
    (∑ i,w i*moment qC (x i/2))+
      (qC/3)*(∑ i,w i*walshSign i (rayLeft j)*signedMoment qC (x i))*b+
      (qC/3)*(∑ i,w i*walshSign i (rayRight j)*signedMoment qC (x i))*c+
      uniformTailCurvature*(b^2+c^2) := by
  dsimp only
  obtain ⟨hq,hq₂⟩ := criticalQ_between_one_two
  let h := uK*walshImbalance w j
  let x := fun i : Fin 4 => (walshSign i j:ℝ)-h
  let d := fun i : Fin 4 => (walshSign i (rayLeft j):ℝ)*b+walshSign i (rayRight j)*c
  let D := (1:ℝ)-uK*uR-uS
  let C := qC*(qC-1)/6*D^(qC-2)
  have hD₀ : 0<D := by norm_num [D]
  have hC : 0≤C := mul_nonneg (div_nonneg
    (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)) (by norm_num))
    (Real.rpow_nonneg hD₀.le _)
  have hη := walshImbalance_abs_le hW (by norm_num : (0:ℝ)≤uR) hD j
  have hh : |h|≤uK*uR := by
    dsimp only [h]
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<uK)]
    exact mul_le_mul_of_nonneg_left hη (by norm_num)
  have hd (i : Fin 4) : |d i|≤uS := by
    dsimp only [d]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,walshSign_abs,walshSign_abs,one_mul,one_mul]
    exact hTail
  have point (i : Fin 4) : moment qC ((x i+d i)/2)≤
      moment qC (x i/2)+(qC/3)*signedMoment qC (x i)*d i+C*(d i)^2 := by
    have hSep : (D≤x i ∧ D≤x i+d i) ∨ (x i≤ -D ∧ x i+d i≤ -D) := by
      have hs : (walshSign i j:ℝ)=1 ∨ (walshSign i j:ℝ)= -1 :=
        abs_eq_abs.mp (by rw [walshSign_abs,abs_one])
      obtain ⟨hlo,hhi⟩ := abs_le.mp hh
      obtain ⟨dlo,dhi⟩ := abs_le.mp (hd i)
      dsimp only [x,D]
      rcases hs with hs | hs
      · rw [hs]
        left
        constructor <;> linarith only [hhi,dlo]
      · rw [hs]
        right
        constructor <;> linarith only [hlo,dhi]
    have T := moment_taylor_upper_smooth hq hq₂.le hD₀ hSep
    rw [critical_scale_half,critical_scale_half]
    dsimp only [C]
    linarith only [T]
  have second : (∑ i,w i*(d i)^2)≤(1+2*uR)*(b^2+c^2) := by
    dsimp only [d]
    rw [walshPair_secondMoment hW]
    have T : walshImbalance w j*b*c≤uR*(|b| * |c|) := by
      calc
        _ ≤ |walshImbalance w j*b*c| := le_abs_self _
        _ = |walshImbalance w j| * (|b| * |c|) := by rw [abs_mul,abs_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hη (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have V := sq_nonneg (|b|-|c|)
    have E₁ := sq_abs b
    have E₂ := sq_abs c
    nlinarith only [T,V,E₁,E₂]
  have curvature : C*(1+2*uR)=uniformTailCurvature := by
    unfold uniformTailCurvature
    dsimp only [C,D]
    rw [show qC-2= -(2-qC) by ring,Real.rpow_neg hD₀.le]
    ring
  change (∑ i,w i*moment qC ((signCenters (rayPoint j b c 0) (rayPoint j b c 1)
    (rayPoint j b c 2) i-h)/2))≤_
  calc
    _ = ∑ i,w i*moment qC ((x i+d i)/2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [walshCenter_chart]
      congr 2
      dsimp [x,d]
      ring
    _ ≤ ∑ i,w i*(moment qC (x i/2)+(qC/3)*signedMoment qC (x i)*d i+C*(d i)^2) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i))
    _ = (∑ i,w i*moment qC (x i/2))+
        (qC/3)*(∑ i,w i*walshSign i (rayLeft j)*signedMoment qC (x i))*b+
        (qC/3)*(∑ i,w i*walshSign i (rayRight j)*signedMoment qC (x i))*c+
        C*(∑ i,w i*(d i)^2) := by
      calc
        _ = ∑ i,(w i*moment qC (x i/2)+
          (qC/3*(w i*walshSign i (rayLeft j)*signedMoment qC (x i)))*b+
          (qC/3*(w i*walshSign i (rayRight j)*signedMoment qC (x i)))*c+
          C*(w i*(d i)^2)) := by
          apply Finset.sum_congr rfl
          intro i _
          conv_lhs => rw [show d i=(walshSign i (rayLeft j):ℝ)*b+walshSign i (rayRight j)*c from rfl]
          dsimp only [d]
          ring
        _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left second hC
      rw [←mul_assoc,curvature] at H
      linarith only [H]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2000000

def uniformRadius : ℚ := 13/200
def uniformAxisGain : ℚ := 67/50
def uniformTailSplit : ℚ := 7/25

structure PowerRangeWitness where
  lower : PowerIntervalCertificate
  upper : PowerIntervalCertificate

def PowerRangeWitness.result (data : PowerRangeWitness) : RatInterval :=
  ⟨data.lower.values.lo,data.upper.values.hi⟩

def PowerRangeWitness.Valid (data : PowerRangeWitness) (base exponent : RatInterval) : Prop :=
  0≤base.lo ∧ data.lower.Valid base.lo exponent.lo exponent.hi ∧
    data.upper.Valid base.hi exponent.lo exponent.hi

instance (data : PowerRangeWitness) (base exponent : RatInterval) : Decidable (data.Valid base exponent) := by
  unfold PowerRangeWitness.Valid
  infer_instance

theorem PowerRangeWitness.sound {data : PowerRangeWitness} {base exponent : RatInterval} {x q : ℝ}
    (H : data.Valid base exponent) (hE : 0<exponent.lo) (hx : base.Contains x) (hq : exponent.Contains q) :
    data.result.Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq H.1 hE H.2.1 H.2.2

def farRectRoot : RayRectangle := ⟨⟨0,1⟩,⟨0,1⟩⟩
def farExponent : RatInterval := ⟨39624/25000,396241/250000⟩

def farInputs (r : RayRectangle) : Fin (2+4) → RatInterval :=
  let A := RatInterval.point 1
  let B := RatInterval.point (-1)
  let x := r.horizontal
  let y := r.vertical
  Fin.addCases ![x,y]
    ![((A.add x).add y).absolute,((A.sub x).sub y).absolute,
      ((B.add x).sub y).absolute,((B.sub x).add y).absolute]

noncomputable def farValues (x y : ℝ) : Fin (2+4) → ℝ :=
  Fin.addCases ![x,y] ![|1+x+y|,|1-x-y|,|-1+x-y|,|-1-x+y|]

theorem farInputs_sound {r : RayRectangle} {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) (i : Fin (2+4)) :
    (farInputs r i).Contains (farValues x y i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact hx
    · exact hy
  · have hp : (RatInterval.point 1).Contains (1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    have hn : (RatInterval.point (-1)).Contains (-1:ℝ) := by
      norm_num [RatInterval.point,RatInterval.Contains]
    fin_cases j
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_add hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_sub hp hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_sub (RatInterval.contains_add hn hx) hy)
    · exact RatInterval.contains_absolute (RatInterval.contains_add (RatInterval.contains_sub hn hx) hy)

def farMomentsBound (data : Fin (2+4) → PowerRangeWitness) (i : Fin 4) : RatInterval :=
  ((data (Fin.natAdd 2 i)).result).scale (1/3)

noncomputable def farMoments (q x y : ℝ) (i : Fin 4) : ℝ :=
  (farValues x y (Fin.natAdd 2 i))^q/3

def farSlackBound (data : Fin (2+4) → PowerRangeWitness) : RatInterval :=
  (((((RatInterval.point 1).add (data 0).result).add (data 1).result).scale (1/3)).sub
    ((RatInterval.sum (farMomentsBound data)).scale (1/4))).sub
    (RatInterval.point (uniformAxisGain*uniformRadius^2))

noncomputable def farSlack (q x y : ℝ) : ℝ :=
  (1+x^q+y^q)/3-(∑ i,farMoments q x y i)/4-
      ((uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2)

def allPairs {R : Type*} [Add R] (f : Fin 4 → Fin 4 → R) : R :=
  f 0 1+f 0 2+f 0 3+f 1 2+f 1 3+f 2 3

def farVarianceUpper (data : Fin (2+4) → PowerRangeWitness) : ℚ :=
  (allPairs fun i j => ((farMomentsBound data i).sub (farMomentsBound data j)).absUpper^2)/4

noncomputable def farVariance (q x y : ℝ) : ℝ :=
  (allPairs fun i j => (farMoments q x y i-farMoments q x y j)^2)/4

def FarRectValid (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Prop :=
  (∀ i,(data i).Valid (farInputs r i) farExponent) ∧
    0≤(farSlackBound data).lo ∧
    uniformRadius^2*farVarianceUpper data≤(farSlackBound data).lo^2

instance (r : RayRectangle) (data : Fin (2+4) → PowerRangeWitness) : Decidable (FarRectValid r data) := by
  unfold FarRectValid
  infer_instance

theorem farRect_sound {r : RayRectangle} {data : Fin (2+4) → PowerRangeWitness} {x y : ℝ}
    (H : FarRectValid r data) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have hpow (i : Fin (2+4)) : (data i).result.Contains ((farValues x y i)^criticalQ) :=
    PowerRangeWitness.sound (H.1 i) (by norm_num [farExponent]) (farInputs_sound hx hy i)
      criticalQ_rational_bounds
  have hM (i : Fin 4) : (farMomentsBound data i).Contains (farMoments criticalQ x y i) := by
    have hm := RatInterval.contains_scale (hpow (Fin.natAdd 2 i)) (1/3)
    convert hm using 1 <;> first | rfl | simp only [farMoments,one_div,Rat.cast_div,Rat.cast_one] <;> ring
  have hh (i j : Fin 4) :
      (farMoments criticalQ x y i-farMoments criticalQ x y j)^2≤
        (((farMomentsBound data i).sub (farMomentsBound data j)).absUpper:ℝ)^2 := by
    have H := RatInterval.abs_le_upper (RatInterval.contains_sub (hM i) (hM j))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) H 2
  have hv : farVariance criticalQ x y≤(farVarianceUpper data:ℝ) := by
    unfold farVariance farVarianceUpper
    simp only [allPairs,Rat.cast_div,Rat.cast_ofNat,Rat.cast_add,Rat.cast_pow]
    exact div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (hh 0 1) (hh 0 2)) (hh 0 3)) (hh 1 2)) (hh 1 3)) (hh 2 3)) (by norm_num)
  have hxP : (data 0).result.Contains (x^criticalQ) := hpow 0
  have hyP : (data 1).result.Contains (y^criticalQ) := hpow 1
  have hS := RatInterval.contains_sub
    (RatInterval.contains_sub (RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (RatInterval.point_contains 1) hxP) hyP) (1/3))
      (RatInterval.contains_scale (RatInterval.contains_sum hM) (1/4)))
    (RatInterval.point_contains (uniformAxisGain*uniformRadius^2))
  have hBound : (farSlackBound data).Contains (farSlack criticalQ x y) := by
    convert hS using 1 <;> first | rfl |
      simp only [farSlack,Rat.cast_pow,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] <;> ring
  have hs : (0:ℝ)≤(farSlackBound data).lo := by exact_mod_cast H.2.1
  have hv' : (uniformRadius:ℝ)^2*(farVarianceUpper data:ℝ)≤((farSlackBound data).lo:ℝ)^2 := by
    exact_mod_cast H.2.2
  exact ⟨hs.trans hBound.1,(mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans
    (hv'.trans (pow_le_pow_left₀ hs hBound.1 2))⟩

inductive UniformFarTree where
  | excluded
  | leaf (data : Fin (2+4) → PowerRangeWitness)
  | split (axis : Bool) (first last : UniformFarTree)

def UniformFarTree.Valid (r : RayRectangle) : UniformFarTree → Prop
  | .excluded => r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit
  | .leaf data => FarRectValid r data
  | .split axis first last => first.Valid (r.half axis false) ∧ last.Valid (r.half axis true)

instance UniformFarTree.validDecidable (r : RayRectangle) (tree : UniformFarTree) :
    Decidable (tree.Valid r) :=
  match tree with
  | .excluded => inferInstanceAs
      (Decidable (r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit))
  | .leaf data => inferInstanceAs (Decidable (FarRectValid r data))
  | .split axis first last =>
    @instDecidableAnd _ _ (UniformFarTree.validDecidable (r.half axis false) first)
      (UniformFarTree.validDecidable (r.half axis true) last)

theorem UniformFarTree.sound {tree : UniformFarTree} {r : RayRectangle} {x y : ℝ}
    (H : tree.Valid r) (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y)
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  induction tree generalizing r with
  | excluded =>
    have h : r.horizontal.hi<r.vertical.lo ∨ r.horizontal.hi+r.vertical.hi<uniformTailSplit := H
    rcases h with h | h
    · have J : (r.horizontal.hi:ℝ)<r.vertical.lo := by exact_mod_cast h
      exact False.elim ((hx.2.trans_lt J).not_ge (hy.1.trans hOrder))
    · have J : (r.horizontal.hi:ℝ)+(r.vertical.hi:ℝ)<uniformTailSplit := by exact_mod_cast h
      exact False.elim (((add_le_add hx.2 hy.2).trans_lt J).not_ge hTail)
  | leaf data => exact farRect_sound H hx hy
  | split axis first last left right =>
    obtain ⟨side,Hx,Hy⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 Hx Hy
    · exact right H.2 Hx Hy


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem uniformFar_weighted {w : Fin 4 → ℝ} {x y : ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (hFar : 0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2) :
    (∑ i,w i*farMoments criticalQ x y i)≤
      (1+x^criticalQ+y^criticalQ)/3-(uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2 := by
  let m := farMoments criticalQ x y
  let μ : ℝ := (∑ i,m i)/4
  let f := fun i => w i-1/4
  let g := fun i => m i-μ
  have hV : (∑ i,(g i)^2)=farVariance criticalQ x y := by
    unfold farVariance allPairs
    change (∑ i,(m i-μ)^2)=_
    simp only [Fin.sum_univ_four,μ]
    change _=((m 0-m 1)^2+(m 0-m 2)^2+(m 0-m 3)^2+
      (m 1-m 2)^2+(m 1-m 3)^2+(m 2-m 3)^2)/4
    ring
  have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hNN : 0≤farVariance criticalQ x y := by
    rw [←hV]
    exact Finset.sum_nonneg fun i _ => sq_nonneg (g i)
  have H' : (∑ i,f i*g i)^2≤(farSlack criticalQ x y)^2 :=
    H.trans (by rw [hV]; exact (mul_le_mul_of_nonneg_right hD hNN).trans hFar.2)
  have hT : ∑ i,f i*g i≤farSlack criticalQ x y := by
    have h : |∑ i,f i*g i|≤farSlack criticalQ x y :=
      (sq_le_sq₀ (abs_nonneg _) hFar.1).mp (by rw [sq_abs]; exact H')
    exact (le_abs_self _).trans h
  have eq : (∑ i,f i*g i)=(∑ i,w i*m i)-μ := by
    rw [Fin.sum_univ_four] at hW
    simp only [f,g,μ,Fin.sum_univ_four]
    linear_combination -((m 0+m 1+m 2+m 3)/4)*hW
  rw [eq] at hT
  change _≤_
  dsimp only [m,μ] at hT
  unfold farSlack at hT
  linarith only [hT]

theorem uniform_budget_floor {q : ℝ} {w : Fin 4 → ℝ} {a x : Fin 3 → ℝ}
    (hq : 0<q) (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (ha : ∀ j,(1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j)
    (hx : ∀ j,|x j|≤1) :
    (∑ j,moment q (x j))/3-(uniformAxisGain:ℝ)*(uniformRadius:ℝ)^2≤
      ∑ j,a j*moment q (x j) := by
  have hA : (0:ℝ)≤uniformAxisGain := by norm_num [uniformAxisGain]
  have hP (j : Fin 3) : 0≤moment q (x j) := Real.rpow_nonneg (abs_nonneg _) _
  have hP₁ (j : Fin 3) : moment q (x j)≤1 := by
    unfold moment
    exact (Real.rpow_le_rpow (abs_nonneg _) (hx j) hq.le).trans_eq (Real.one_rpow _)
  have h (j : Fin 3) :
      moment q (x j)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j*moment q (x j) := by
    have M := mul_le_mul_of_nonneg_right (ha j) (hP j)
    have H := mul_le_of_le_one_right (mul_nonneg hA (sq_nonneg (walshImbalance w j))) (hP₁ j)
    nlinarith only [M,H]
  have J := Finset.sum_le_sum (s:=Finset.univ) fun j _ => h j
  rw [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum,walshImbalance_norm2 hW] at J
  have K := mul_le_mul_of_nonneg_left hD hA
  linarith only [J,K]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1700000

theorem farMoments_formula (q x y : ℝ) (i : Fin 4) :
    farMoments q x y i=|signCenters (1:ℝ) x y i|^q/3 := by
  fin_cases i <;> rfl

private def chartRows (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,2,3,1]] j

private def chartRowsInv (j : Fin 3) : Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,3,1,2]] j

private def chartRowPerm (j : Fin 3) : Fin 4 ≃ Fin 4 where
  toFun := chartRows j
  invFun := chartRowsInv j
  left_inv i := by fin_cases j <;> fin_cases i <;> rfl
  right_inv i := by fin_cases j <;> fin_cases i <;> rfl

private theorem orient_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl
private theorem orient_vec_four_two {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 2=c := rfl
private theorem orient_vec_four_three {R : Type*} (a b c d : R) :
    (![a,b,c,d] : Fin 4 → R) 3=d := rfl

private theorem chart_farMoments (j : Fin 3) (x y : ℝ) (i : Fin 4) :
    moment criticalQ ((signCenters (rayPoint j x y 0) (rayPoint j x y 1)
      (rayPoint j x y 2) i)/2)=farMoments criticalQ x y (chartRowPerm j i) := by
  rw [critical_scale_half,farMoments_formula,moment]
  apply congrArg (fun t : ℝ => t^criticalQ/3)
  apply abs_eq_abs.mpr
  fin_cases j <;> fin_cases i <;>
    norm_num [rayPoint,signCenters,chartRowPerm,chartRows,Matrix.vecHead,Matrix.vecTail,
      orient_vec_three_two,orient_vec_four_two,orient_vec_four_three] <;>
    first | left; ring | right; ring

private theorem farMoments_flip_left (q x y : ℝ) (i : Fin 4) :
    farMoments q (-x) y i=farMoments q x y (walshEquiv 2 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · right; change 1+ -x+y= -(-1+x-y); ring
  · right; change 1- -x-y= -(-1-x+y); ring
  · right; change -1+ -x-y= -(1+x+y); ring
  · right; change -1- -x+y= -(1-x-y); ring

private theorem farMoments_flip_right (q x y : ℝ) (i : Fin 4) :
    farMoments q x (-y) i=farMoments q x y (walshEquiv 3 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · right; change 1+x+ -y= -(-1-x+y); ring
  · right; change 1-x- -y= -(-1+x-y); ring
  · right; change -1+x- -y= -(1-x-y); ring
  · right; change -1-x+ -y= -(1+x+y); ring

private theorem farMoments_swap (q x y : ℝ) (i : Fin 4) :
    farMoments q y x i=farMoments q x y (Equiv.swap 2 3 i) := by
  rw [farMoments_formula,farMoments_formula]
  apply congrArg (fun t : ℝ => t^q/3)
  apply abs_eq_abs.mpr
  fin_cases i
  · left; change 1+y+x=1+x+y; ring
  · left; change 1-y-x=1-x-y; ring
  · left; change -1+y-x= -1-x+y; ring
  · left; change -1-y+x= -1+x-y; ring

private theorem farMoments_abs (q x y : ℝ) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q x y i=farMoments q |x| |y| (e i) := by
  have left : ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q x y i=farMoments q |x| y (e i) := by
    rcases le_total 0 x with h | h
    · exact ⟨Equiv.refl _,fun i => by simp only [abs_of_nonneg h,Equiv.refl_apply]⟩
    · refine ⟨walshEquiv 2,fun i =>?_⟩
      rw [abs_of_nonpos h,←farMoments_flip_left,neg_neg]
  have right : ∃ e : Fin 4 ≃ Fin 4, ∀ i,farMoments q |x| y i=farMoments q |x| |y| (e i) := by
    rcases le_total 0 y with h | h
    · exact ⟨Equiv.refl _,fun i => by simp only [abs_of_nonneg h,Equiv.refl_apply]⟩
    · refine ⟨walshEquiv 3,fun i =>?_⟩
      rw [abs_of_nonpos h,←farMoments_flip_right,neg_neg]
  obtain ⟨e,he⟩ := left
  obtain ⟨f,hf⟩ := right
  exact ⟨e.trans f,fun i => (he i).trans (hf (e i))⟩

theorem chart_farMoment_orientation (j : Fin 3) (x y : ℝ) :
    ∃ e : Fin 4 ≃ Fin 4, ∀ i,
      moment criticalQ ((signCenters (rayPoint j x y 0) (rayPoint j x y 1) (rayPoint j x y 2) i)/2)=
      farMoments criticalQ (max |x| |y|) (min |x| |y|) (e i) := by
  obtain ⟨e,he⟩ := farMoments_abs criticalQ x y
  rcases le_total |y| |x| with h | h
  · rw [max_eq_left h,min_eq_right h]
    exact ⟨(chartRowPerm j).trans e,fun i => (chart_farMoments j x y i).trans (he _)⟩
  · rw [max_eq_right h,min_eq_left h]
    exact ⟨((chartRowPerm j).trans e).trans (Equiv.swap 2 3),fun i =>
      (chart_farMoments j x y i).trans ((he _).trans (farMoments_swap criticalQ |y| |x| _))⟩

open scoped BigOperators

theorem uniform_far_chart {w : Fin 4 → ℝ} {a : Fin 3 → ℝ}
    (hW : ∑ i,w i=1) (hD : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2)
    (ha : ∀ j,(1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤a j)
    (cert : ∀ {b c : ℝ}, 0≤b → b≤1 → 0≤c → c≤1 → c≤b →
      (uniformTailSplit:ℝ)≤b+c →
      0≤farSlack criticalQ b c ∧
        (uniformRadius:ℝ)^2*farVariance criticalQ b c≤(farSlack criticalQ b c)^2)
    (j : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1)
    (hTail : (uniformTailSplit:ℝ)≤|x|+|y|) :
    RayBudget criticalQ w a (rayPoint j x y) 0 := by
  let b := max |x| |y|
  let c := min |x| |y|
  let v := rayPoint j x y
  have hq := zero_lt_one.trans criticalQ_between_one_two.1
  have hxy : b+c=|x|+|y| := by
    rcases le_total |x| |y| with h | h <;>
      simp only [b,c,max_eq_left,max_eq_right,min_eq_left,min_eq_right,h,add_comm]
  obtain ⟨e,he⟩ := chart_farMoment_orientation j x y
  let W := fun i => w (e.symm i)
  have hWSum : ∑i,W i=1 := (e.symm.sum_comp w).trans hW
  have hWD : ∑i,(W i-1/4)^2≤(uniformRadius:ℝ)^2 :=
    (e.symm.sum_comp (fun i => (w i-1/4)^2)).trans_le hD
  have H := uniformFar_weighted hWSum hWD (cert
    ((abs_nonneg x).trans (le_max_left _ _)) (max_le hx hy)
    (le_min (abs_nonneg _) (abs_nonneg _)) ((min_le_left _ _).trans hx)
    ((min_le_left _ _).trans (le_max_left _ _)) (by rw [hxy]; exact hTail))
  have Eq : (∑ i,w i*moment criticalQ ((signCenters (v 0) (v 1) (v 2) i)/2))=
      ∑ i,W i*farMoments criticalQ b c i := by
    calc
      _ = ∑ i,w i*farMoments criticalQ b c (e i) :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun t => w i*t) (he i))
      _ = _ := by simpa only [W,Equiv.symm_apply_apply] using
        e.sum_comp (fun i => W i*farMoments criticalQ b c i)
  have hv (i : Fin 3) : |v i|≤1 := by
    fin_cases j <;> fin_cases i <;>
      first | exact hx | exact hy | change |(1:ℝ)|≤1; norm_num
  have hFloor := uniform_budget_floor hq hW hD ha hv
  have sum_moments : (∑ i,moment criticalQ (v i))=1+b^criticalQ+c^criticalQ := by
    have sv : (∑ i,moment criticalQ (v i))=1+|x|^criticalQ+|y|^criticalQ := by
      rw [Fin.sum_univ_three]
      fin_cases j <;>
        simp [v,rayPoint,moment,orient_vec_three_two] <;>
        ring
    rw [sv]
    rcases le_total |x| |y| with h | h <;>
      simp only [b,c,max_eq_left,max_eq_right,min_eq_left,min_eq_right,h] <;> ring
  rw [sum_moments] at hFloor
  unfold RayBudget
  simp only [sub_zero]
  exact Eq.trans_le (H.trans hFloor)


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 18000000

private def far_node_100000000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000000_valid : far_node_100000000.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_100000001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000001_valid : far_node_100000001.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_10000000 : UniformFarTree := .split false far_node_100000000 far_node_100000001

private theorem far_node_10000000_valid : far_node_10000000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true false) := ⟨far_node_100000000_valid, far_node_100000001_valid⟩

private def far_node_100000010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_100000010_valid : far_node_100000010.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_100000011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000011_valid : far_node_100000011.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_10000001 : UniformFarTree := .split false far_node_100000010 far_node_100000011

private theorem far_node_10000001_valid : far_node_10000001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false).half true true) := ⟨far_node_100000010_valid, far_node_100000011_valid⟩

private def far_node_1000000 : UniformFarTree := .split true far_node_10000000 far_node_10000001

private theorem far_node_1000000_valid : far_node_1000000.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false false) := ⟨far_node_10000000_valid, far_node_10000001_valid⟩

private def far_node_100000100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_100000100_valid : far_node_100000100.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_100000101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(10466414282049/5000000000000:ℚ), (20932867590443/10000000000000:ℚ)⟩, ⟨51, 32, 0⟩, ⟨10466414282049, 10000000000000, 1⟩, ⟨20932867590443, 20000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(599641372977/2500000000000:ℚ), (2398574134309/10000000000000:ℚ)⟩, ⟨13, 8, -2⟩, ⟨599641372977, 312500000000, -3⟩, ⟨2398574134309, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000101_valid : far_node_100000101.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_10000010 : UniformFarTree := .split false far_node_100000100 far_node_100000101

private theorem far_node_10000010_valid : far_node_10000010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true false) := ⟨far_node_100000100_valid, far_node_100000101_valid⟩

private def far_node_100000110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(23594063216407/10000000000000:ℚ), (5898528582597/2500000000000:ℚ)⟩, ⟨55, 32, 0⟩, ⟨23594063216407, 20000000000000, 1⟩, ⟨5898528582597, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(1504609433547/5000000000000:ℚ), (3009227987279/10000000000000:ℚ)⟩, ⟨15, 8, -2⟩, ⟨1504609433547, 1250000000000, -2⟩, ⟨3009227987279, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(785869910373/400000000000:ℚ), (19646781244047/10000000000000:ℚ)⟩, ⟨49, 32, 0⟩, ⟨785869910373, 400000000000, 0⟩, ⟨19646781244047, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_100000110_valid : far_node_100000110.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_100000111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18391015536393/10000000000000:ℚ), (2298880476913/1250000000000:ℚ)⟩, ⟨47, 32, 0⟩, ⟨18391015536393, 10000000000000, 0⟩, ⟨2298880476913, 1250000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_100000111_valid : far_node_100000111.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_10000011 : UniformFarTree := .split false far_node_100000110 far_node_100000111

private theorem far_node_10000011_valid : far_node_10000011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true).half true true) := ⟨far_node_100000110_valid, far_node_100000111_valid⟩

private def far_node_1000001 : UniformFarTree := .split true far_node_10000010 far_node_10000011

private theorem far_node_1000001_valid : far_node_1000001.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false).half false true) := ⟨far_node_10000010_valid, far_node_10000011_valid⟩

private def far_node_100000 : UniformFarTree := .split false far_node_1000000 far_node_1000001

private theorem far_node_100000_valid : far_node_100000.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true false) := ⟨far_node_1000000_valid, far_node_1000001_valid⟩

private def far_node_100001000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(23594063216407/10000000000000:ℚ), (5898528582597/2500000000000:ℚ)⟩, ⟨55, 32, 0⟩, ⟨23594063216407, 20000000000000, 1⟩, ⟨5898528582597, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(83697312251/625000000000:ℚ), (66958189549/500000000000:ℚ)⟩, ⟨9, 8, -2⟩, ⟨83697312251, 78125000000, -3⟩, ⟨66958189549, 62500000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4376932933999/10000000000000:ℚ), (2188471030369/5000000000000:ℚ)⟩, ⟨19, 16, -1⟩, ⟨4376932933999, 2500000000000, -2⟩, ⟨2188471030369, 1250000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(2145770198003/1250000000000:ℚ), (8583092496823/5000000000000:ℚ)⟩, ⟨45, 32, 0⟩, ⟨2145770198003, 1250000000000, 0⟩, ⟨8583092496823, 5000000000000, 0⟩⟩⟩
]

private theorem far_node_100001000_valid : far_node_100001000.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false).half false false) := by decide +kernel

private def far_node_100001001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1834757697149/5000000000000:ℚ), (1834762339259/5000000000000:ℚ)⟩, ⟨17, 16, -1⟩, ⟨1834757697149, 1250000000000, -2⟩, ⟨1834762339259, 1250000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(4449751604301/2000000000000:ℚ), (5562200731133/2500000000000:ℚ)⟩, ⟨53, 32, 0⟩, ⟨4449751604301, 4000000000000, 1⟩, ⟨5562200731133, 5000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(368121668059/2000000000000:ℚ), (92030810111/500000000000:ℚ)⟩, ⟨11, 8, -2⟩, ⟨368121668059, 250000000000, -3⟩, ⟨92030810111, 62500000000, -3⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(2564669791229/5000000000000:ℚ), (320584264041/625000000000:ℚ)⟩, ⟨21, 16, -1⟩, ⟨2564669791229, 2500000000000, -1⟩, ⟨320584264041, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(15972748507963/10000000000000:ℚ), (15972767385479/10000000000000:ℚ)⟩, ⟨43, 32, 0⟩, ⟨15972748507963, 10000000000000, 0⟩, ⟨15972767385479, 10000000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_100001001_valid : far_node_100001001.Valid ((((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false).half false true) := by decide +kernel

private def far_node_10000100 : UniformFarTree := .split false far_node_100001000 far_node_100001001

private theorem far_node_10000100_valid : far_node_10000100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true false) := ⟨far_node_100001000_valid, far_node_100001001_valid⟩

private def far_node_10000101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10000101_valid : far_node_10000101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false).half true true) := by decide +kernel

private def far_node_1000010 : UniformFarTree := .split true far_node_10000100 far_node_10000101

private theorem far_node_1000010_valid : far_node_1000010.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false false) := ⟨far_node_10000100_valid, far_node_10000101_valid⟩

private def far_node_10000110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10000110_valid : far_node_10000110.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true).half true false) := by decide +kernel

private def far_node_10000111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10000111_valid : far_node_10000111.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true).half true true) := by decide +kernel

private def far_node_1000011 : UniformFarTree := .split true far_node_10000110 far_node_10000111

private theorem far_node_1000011_valid : far_node_1000011.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true).half false true) := ⟨far_node_10000110_valid, far_node_10000111_valid⟩

private def far_node_100001 : UniformFarTree := .split false far_node_1000010 far_node_1000011

private theorem far_node_100001_valid : far_node_100001.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false false).half true true) := ⟨far_node_1000010_valid, far_node_1000011_valid⟩

private def far_node_10000 : UniformFarTree := .split true far_node_100000 far_node_100001

private theorem far_node_10000_valid : far_node_10000.Valid ((((((farRectRoot).half false true).half true false).half false false).half true false).half false false) := ⟨far_node_100000_valid, far_node_100001_valid⟩

private def far_node_10001000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_10001000_valid : far_node_10001000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false).half true false) := by decide +kernel

private def far_node_10001001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001001_valid : far_node_10001001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false).half true true) := by decide +kernel

private def far_node_1000100 : UniformFarTree := .split true far_node_10001000 far_node_10001001

private theorem far_node_1000100_valid : far_node_1000100.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false false) := ⟨far_node_10001000_valid, far_node_10001001_valid⟩

private def far_node_10001010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_10001010_valid : far_node_10001010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true).half true false) := by decide +kernel

private def far_node_10001011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_10001011_valid : far_node_10001011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true).half true true) := by decide +kernel

private def far_node_1000101 : UniformFarTree := .split true far_node_10001010 far_node_10001011

private theorem far_node_1000101_valid : far_node_1000101.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false).half false true) := ⟨far_node_10001010_valid, far_node_10001011_valid⟩

private def far_node_100010 : UniformFarTree := .split false far_node_1000100 far_node_1000101

private theorem far_node_100010_valid : far_node_100010.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true false) := ⟨far_node_1000100_valid, far_node_1000101_valid⟩

private def far_node_10001100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001100_valid : far_node_10001100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false).half true false) := by decide +kernel

private def far_node_10001101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10001101_valid : far_node_10001101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false).half true true) := by decide +kernel

private def far_node_1000110 : UniformFarTree := .split true far_node_10001100 far_node_10001101

private theorem far_node_1000110_valid : far_node_1000110.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false false) := ⟨far_node_10001100_valid, far_node_10001101_valid⟩

private def far_node_10001110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001110_valid : far_node_10001110.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true).half true false) := by decide +kernel

private def far_node_10001111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_10001111_valid : far_node_10001111.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true).half true true) := by decide +kernel

private def far_node_1000111 : UniformFarTree := .split true far_node_10001110 far_node_10001111

private theorem far_node_1000111_valid : far_node_1000111.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true).half false true) := ⟨far_node_10001110_valid, far_node_10001111_valid⟩

private def far_node_100011 : UniformFarTree := .split false far_node_1000110 far_node_1000111

private theorem far_node_100011_valid : far_node_100011.Valid (((((((farRectRoot).half false true).half true false).half false false).half true false).half false true).half true true) := ⟨far_node_1000110_valid, far_node_1000111_valid⟩

private def far_node_10001 : UniformFarTree := .split true far_node_100010 far_node_100011

private theorem far_node_10001_valid : far_node_10001.Valid ((((((farRectRoot).half false true).half true false).half false false).half true false).half false true) := ⟨far_node_100010_valid, far_node_100011_valid⟩

private def far_node_1000 : UniformFarTree := .split false far_node_10000 far_node_10001

private theorem far_node_1000_valid : far_node_1000.Valid (((((farRectRoot).half false true).half true false).half false false).half true false) := ⟨far_node_10000_valid, far_node_10001_valid⟩

private def far_node_10010000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10010000_valid : far_node_10010000.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false).half true false) := by decide +kernel

private def far_node_10010001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_10010001_valid : far_node_10010001.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false).half true true) := by decide +kernel

private def far_node_1001000 : UniformFarTree := .split true far_node_10010000 far_node_10010001

private theorem far_node_1001000_valid : far_node_1001000.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false false) := ⟨far_node_10010000_valid, far_node_10010001_valid⟩

private def far_node_10010010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_10010010_valid : far_node_10010010.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true).half true false) := by decide +kernel

private def far_node_10010011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_10010011_valid : far_node_10010011.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true).half true true) := by decide +kernel

private def far_node_1001001 : UniformFarTree := .split true far_node_10010010 far_node_10010011

private theorem far_node_1001001_valid : far_node_1001001.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false).half false true) := ⟨far_node_10010010_valid, far_node_10010011_valid⟩

private def far_node_100100 : UniformFarTree := .split false far_node_1001000 far_node_1001001

private theorem far_node_100100_valid : far_node_100100.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true false) := ⟨far_node_1001000_valid, far_node_1001001_valid⟩

private def far_node_10010100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_10010100_valid : far_node_10010100.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false).half true false) := by decide +kernel

private def far_node_10010101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_10010101_valid : far_node_10010101.Valid (((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false).half true true) := by decide +kernel

private def far_node_1001010 : UniformFarTree := .split true far_node_10010100 far_node_10010101

private theorem far_node_1001010_valid : far_node_1001010.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false false) := ⟨far_node_10010100_valid, far_node_10010101_valid⟩

private def far_node_1001011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1001011_valid : far_node_1001011.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true).half false true) := by decide +kernel

private def far_node_100101 : UniformFarTree := .split false far_node_1001010 far_node_1001011

private theorem far_node_100101_valid : far_node_100101.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false false).half true true) := ⟨far_node_1001010_valid, far_node_1001011_valid⟩

private def far_node_10010 : UniformFarTree := .split true far_node_100100 far_node_100101

private theorem far_node_10010_valid : far_node_10010.Valid ((((((farRectRoot).half false true).half true false).half false false).half true true).half false false) := ⟨far_node_100100_valid, far_node_100101_valid⟩

private def far_node_1001100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1001100_valid : far_node_1001100.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1001101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1001101_valid : far_node_1001101.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_100110 : UniformFarTree := .split false far_node_1001100 far_node_1001101

private theorem far_node_100110_valid : far_node_100110.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true false) := ⟨far_node_1001100_valid, far_node_1001101_valid⟩

private def far_node_1001110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1001110_valid : far_node_1001110.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true).half false false) := by decide +kernel

private def far_node_1001111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1001111_valid : far_node_1001111.Valid ((((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true).half false true) := by decide +kernel

private def far_node_100111 : UniformFarTree := .split false far_node_1001110 far_node_1001111

private theorem far_node_100111_valid : far_node_100111.Valid (((((((farRectRoot).half false true).half true false).half false false).half true true).half false true).half true true) := ⟨far_node_1001110_valid, far_node_1001111_valid⟩

private def far_node_10011 : UniformFarTree := .split true far_node_100110 far_node_100111

private theorem far_node_10011_valid : far_node_10011.Valid ((((((farRectRoot).half false true).half true false).half false false).half true true).half false true) := ⟨far_node_100110_valid, far_node_100111_valid⟩

private def far_node_1001 : UniformFarTree := .split false far_node_10010 far_node_10011

private theorem far_node_1001_valid : far_node_1001.Valid (((((farRectRoot).half false true).half true false).half false false).half true true) := ⟨far_node_10010_valid, far_node_10011_valid⟩

private def far_node_100 : UniformFarTree := .split true far_node_1000 far_node_1001

private theorem far_node_100_valid : far_node_100.Valid ((((farRectRoot).half false true).half true false).half false false) := ⟨far_node_1000_valid, far_node_1001_valid⟩

private def far_node_1010000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010000_valid : far_node_1010000.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1010001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010001_valid : far_node_1010001.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_101000 : UniformFarTree := .split false far_node_1010000 far_node_1010001

private theorem far_node_101000_valid : far_node_101000.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true false) := ⟨far_node_1010000_valid, far_node_1010001_valid⟩

private def far_node_1010010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_1010010_valid : far_node_1010010.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1010011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_1010011_valid : far_node_1010011.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_101001 : UniformFarTree := .split false far_node_1010010 far_node_1010011

private theorem far_node_101001_valid : far_node_101001.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false false).half true true) := ⟨far_node_1010010_valid, far_node_1010011_valid⟩

private def far_node_10100 : UniformFarTree := .split true far_node_101000 far_node_101001

private theorem far_node_10100_valid : far_node_10100.Valid ((((((farRectRoot).half false true).half true false).half false true).half true false).half false false) := ⟨far_node_101000_valid, far_node_101001_valid⟩

private def far_node_1010100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩,
    ⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩,
    ⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩⟩
]

private theorem far_node_1010100_valid : far_node_1010100.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1010101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(28527691051787/10000000000000:ℚ), (891492703893/312500000000:ℚ)⟩, ⟨31, 16, 0⟩, ⟨28527691051787, 20000000000000, 1⟩, ⟨891492703893, 625000000000, 1⟩⟩,
    ⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩,
    ⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩⟩
]

private theorem far_node_1010101_valid : far_node_1010101.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_101010 : UniformFarTree := .split false far_node_1010100 far_node_1010101

private theorem far_node_101010_valid : far_node_101010.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true false) := ⟨far_node_1010100_valid, far_node_1010101_valid⟩

private def far_node_1010110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩,
    ⟨⟨(25666126063127/10000000000000:ℚ), (25666187118513/10000000000000:ℚ)⟩, ⟨29, 16, 0⟩, ⟨25666126063127, 20000000000000, 1⟩, ⟨25666187118513, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010110_valid : far_node_1010110.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1010111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩,
    ⟨⟨(27082957995881/10000000000000:ℚ), (27083026094297/10000000000000:ℚ)⟩, ⟨15, 8, 0⟩, ⟨27082957995881, 20000000000000, 1⟩, ⟨27083026094297, 20000000000000, 1⟩⟩⟩
]

private theorem far_node_1010111_valid : far_node_1010111.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_101011 : UniformFarTree := .split false far_node_1010110 far_node_1010111

private theorem far_node_101011_valid : far_node_101011.Valid (((((((farRectRoot).half false true).half true false).half false true).half true false).half false true).half true true) := ⟨far_node_1010110_valid, far_node_1010111_valid⟩

private def far_node_10101 : UniformFarTree := .split true far_node_101010 far_node_101011

private theorem far_node_10101_valid : far_node_10101.Valid ((((((farRectRoot).half false true).half true false).half false true).half true false).half false true) := ⟨far_node_101010_valid, far_node_101011_valid⟩

private def far_node_1010 : UniformFarTree := .split false far_node_10100 far_node_10101

private theorem far_node_1010_valid : far_node_1010.Valid (((((farRectRoot).half false true).half true false).half false true).half true false) := ⟨far_node_10100_valid, far_node_10101_valid⟩

private def far_node_1011000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011000_valid : far_node_1011000.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false).half false false) := by decide +kernel

private def far_node_1011001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011001_valid : far_node_1011001.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false).half false true) := by decide +kernel

private def far_node_101100 : UniformFarTree := .split false far_node_1011000 far_node_1011001

private theorem far_node_101100_valid : far_node_101100.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true false) := ⟨far_node_1011000_valid, far_node_1011001_valid⟩

private def far_node_1011010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1011010_valid : far_node_1011010.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true).half false false) := by decide +kernel

private def far_node_1011011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1011011_valid : far_node_1011011.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true).half false true) := by decide +kernel

private def far_node_101101 : UniformFarTree := .split false far_node_1011010 far_node_1011011

private theorem far_node_101101_valid : far_node_101101.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false false).half true true) := ⟨far_node_1011010_valid, far_node_1011011_valid⟩

private def far_node_10110 : UniformFarTree := .split true far_node_101100 far_node_101101

private theorem far_node_10110_valid : far_node_10110.Valid ((((((farRectRoot).half false true).half true false).half false true).half true true).half false false) := ⟨far_node_101100_valid, far_node_101101_valid⟩

private def far_node_1011100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩,
    ⟨⟨(2291776722147/1000000000000:ℚ), (286472689853/125000000000:ℚ)⟩, ⟨27, 16, 0⟩, ⟨2291776722147, 2000000000000, 1⟩, ⟨286472689853, 250000000000, 1⟩⟩⟩
]

private theorem far_node_1011100_valid : far_node_1011100.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1011101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩,
    ⟨⟨(3034698839901/1250000000000:ℚ), (6069411265941/2500000000000:ℚ)⟩, ⟨7, 4, 0⟩, ⟨3034698839901, 2500000000000, 1⟩, ⟨6069411265941, 5000000000000, 1⟩⟩⟩
]

private theorem far_node_1011101_valid : far_node_1011101.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_101110 : UniformFarTree := .split false far_node_1011100 far_node_1011101

private theorem far_node_101110_valid : far_node_101110.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true false) := ⟨far_node_1011100_valid, far_node_1011101_valid⟩

private def far_node_1011110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩,
    ⟨⟨(20286026498039/10000000000000:ℚ), (10143031355821/5000000000000:ℚ)⟩, ⟨25, 16, 0⟩, ⟨20286026498039, 20000000000000, 1⟩, ⟨10143031355821, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011110_valid : far_node_1011110.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true).half false false) := by decide +kernel

private def far_node_1011111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩,
    ⟨⟨(2158709237189/1000000000000:ℚ), (10793567147371/5000000000000:ℚ)⟩, ⟨13, 8, 0⟩, ⟨2158709237189, 2000000000000, 1⟩, ⟨10793567147371, 10000000000000, 1⟩⟩⟩
]

private theorem far_node_1011111_valid : far_node_1011111.Valid ((((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true).half false true) := by decide +kernel

private def far_node_101111 : UniformFarTree := .split false far_node_1011110 far_node_1011111

private theorem far_node_101111_valid : far_node_101111.Valid (((((((farRectRoot).half false true).half true false).half false true).half true true).half false true).half true true) := ⟨far_node_1011110_valid, far_node_1011111_valid⟩

private def far_node_10111 : UniformFarTree := .split true far_node_101110 far_node_101111

private theorem far_node_10111_valid : far_node_10111.Valid ((((((farRectRoot).half false true).half true false).half false true).half true true).half false true) := ⟨far_node_101110_valid, far_node_101111_valid⟩

private def far_node_1011 : UniformFarTree := .split false far_node_10110 far_node_10111

private theorem far_node_1011_valid : far_node_1011.Valid (((((farRectRoot).half false true).half true false).half false true).half true true) := ⟨far_node_10110_valid, far_node_10111_valid⟩

private def far_node_101 : UniformFarTree := .split true far_node_1010 far_node_1011

private theorem far_node_101_valid : far_node_101.Valid ((((farRectRoot).half false true).half true false).half false true) := ⟨far_node_1010_valid, far_node_1011_valid⟩

private def far_node_10 : UniformFarTree := .split false far_node_100 far_node_101

private theorem far_node_10_valid : far_node_10.Valid (((farRectRoot).half false true).half true false) := ⟨far_node_100_valid, far_node_101_valid⟩

private def far_node_1100000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(29999947999009/10000000000000:ℚ), (6000006235329/2000000000000:ℚ)⟩, ⟨1, 1, 1⟩, ⟨29999947999009, 20000000000000, 1⟩, ⟨6000006235329, 4000000000000, 1⟩⟩,
    ⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(0:ℚ), (0:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1100000_valid : far_node_1100000.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1100001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(31499368449701/10000000000000:ℚ), (31499459661781/10000000000000:ℚ)⟩, ⟨33, 32, 1⟩, ⟨31499368449701, 20000000000000, 1⟩, ⟨31499459661781, 20000000000000, 1⟩⟩,
    ⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(1929004327/156250000000:ℚ), (3858051441/312500000000:ℚ)⟩, ⟨1, 1, -4⟩, ⟨1929004327, 1220703125, -7⟩, ⟨3858051441, 2441406250, -7⟩⟩,
    ⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_1100001_valid : far_node_1100001.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_110000 : UniformFarTree := .split false far_node_1100000 far_node_1100001

private theorem far_node_110000_valid : far_node_110000.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true false) := ⟨far_node_1100000_valid, far_node_1100001_valid⟩

private def far_node_1100010 : UniformFarTree := .excluded

private theorem far_node_1100010_valid : far_node_1100010.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1100011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_1100011_valid : far_node_1100011.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_110001 : UniformFarTree := .split false far_node_1100010 far_node_1100011

private theorem far_node_110001_valid : far_node_110001.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false false).half true true) := ⟨far_node_1100010_valid, far_node_1100011_valid⟩

private def far_node_11000 : UniformFarTree := .split true far_node_110000 far_node_110001

private theorem far_node_11000_valid : far_node_11000.Valid ((((((farRectRoot).half false true).half true true).half false false).half true false).half false false) := ⟨far_node_110000_valid, far_node_110001_valid⟩

private def far_node_1100100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(16512803807697/5000000000000:ℚ), (16512853595317/5000000000000:ℚ)⟩, ⟨17, 16, 1⟩, ⟨16512803807697, 10000000000000, 1⟩, ⟨16512853595317, 10000000000000, 1⟩⟩,
    ⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(370369215681/10000000000000:ℚ), (370372296341/10000000000000:ℚ)⟩, ⟨1, 1, -3⟩, ⟨370369215681, 312500000000, -5⟩, ⟨370372296341, 312500000000, -5⟩⟩,
    ⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_1100100_valid : far_node_1100100.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1100101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(34578335188603/10000000000000:ℚ), (6915688690967/2000000000000:ℚ)⟩, ⟨35, 32, 1⟩, ⟨34578335188603, 20000000000000, 1⟩, ⟨6915688690967, 4000000000000, 1⟩⟩,
    ⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩⟩,
  ⟨⟨⟨(140852053771/2000000000000:ℚ), (140852996907/2000000000000:ℚ)⟩, ⟨3, 2, -3⟩, ⟨140852053771, 125000000000, -4⟩, ⟨140852996907, 125000000000, -4⟩⟩,
    ⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1100101_valid : far_node_1100101.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_110010 : UniformFarTree := .split false far_node_1100100 far_node_1100101

private theorem far_node_110010_valid : far_node_110010.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true false) := ⟨far_node_1100100_valid, far_node_1100101_valid⟩

private def far_node_1100110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1100110_valid : far_node_1100110.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1100111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_1100111_valid : far_node_1100111.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_110011 : UniformFarTree := .split false far_node_1100110 far_node_1100111

private theorem far_node_110011_valid : far_node_110011.Valid (((((((farRectRoot).half false true).half true true).half false false).half true false).half false true).half true true) := ⟨far_node_1100110_valid, far_node_1100111_valid⟩

private def far_node_11001 : UniformFarTree := .split true far_node_110010 far_node_110011

private theorem far_node_11001_valid : far_node_11001.Valid ((((((farRectRoot).half false true).half true true).half false false).half true false).half false true) := ⟨far_node_110010_valid, far_node_110011_valid⟩

private def far_node_1100 : UniformFarTree := .split false far_node_11000 far_node_11001

private theorem far_node_1100_valid : far_node_1100.Valid (((((farRectRoot).half false true).half true true).half false false).half true false) := ⟨far_node_11000_valid, far_node_11001_valid⟩

private def far_node_11010 : UniformFarTree := .excluded

private theorem far_node_11010_valid : far_node_11010.Valid ((((((farRectRoot).half false true).half true true).half false false).half true true).half false false) := by decide +kernel

private def far_node_1101100 : UniformFarTree := .excluded

private theorem far_node_1101100_valid : far_node_1101100.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false).half false false) := by decide +kernel

private def far_node_1101101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_1101101_valid : far_node_1101101.Valid ((((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false).half false true) := by decide +kernel

private def far_node_110110 : UniformFarTree := .split false far_node_1101100 far_node_1101101

private theorem far_node_110110_valid : far_node_110110.Valid (((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true false) := ⟨far_node_1101100_valid, far_node_1101101_valid⟩

private def far_node_110111 : UniformFarTree := .excluded

private theorem far_node_110111_valid : far_node_110111.Valid (((((((farRectRoot).half false true).half true true).half false false).half true true).half false true).half true true) := by decide +kernel

private def far_node_11011 : UniformFarTree := .split true far_node_110110 far_node_110111

private theorem far_node_11011_valid : far_node_11011.Valid ((((((farRectRoot).half false true).half true true).half false false).half true true).half false true) := ⟨far_node_110110_valid, far_node_110111_valid⟩

private def far_node_1101 : UniformFarTree := .split false far_node_11010 far_node_11011

private theorem far_node_1101_valid : far_node_1101.Valid (((((farRectRoot).half false true).half true true).half false false).half true true) := ⟨far_node_11010_valid, far_node_11011_valid⟩

private def far_node_110 : UniformFarTree := .split true far_node_1100 far_node_1101

private theorem far_node_110_valid : far_node_110.Valid ((((farRectRoot).half false true).half true true).half false false) := ⟨far_node_1100_valid, far_node_1101_valid⟩

private def far_node_1110000 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(18078617167279/5000000000000:ℚ), (18078675809363/5000000000000:ℚ)⟩, ⟨9, 8, 1⟩, ⟨18078617167279, 10000000000000, 1⟩, ⟨18078675809363, 10000000000000, 1⟩⟩,
    ⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(277777200433/2500000000000:ℚ), (138889370381/1250000000000:ℚ)⟩, ⟨1, 1, -2⟩, ⟨277777200433, 156250000000, -4⟩, ⟨138889370381, 78125000000, -4⟩⟩,
    ⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110000_valid : far_node_1110000.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false).half false false) := by decide +kernel

private def far_node_1110001 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(37762000779449/10000000000000:ℚ), (18881063703807/5000000000000:ℚ)⟩, ⟨37, 32, 1⟩, ⟨37762000779449, 20000000000000, 1⟩, ⟨18881063703807, 10000000000000, 1⟩⟩,
    ⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(791271409809/5000000000000:ℚ), (1582550182581/10000000000000:ℚ)⟩, ⟨5, 4, -2⟩, ⟨791271409809, 625000000000, -3⟩, ⟨1582550182581, 1250000000000, -3⟩⟩,
    ⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110001_valid : far_node_1110001.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false).half false true) := by decide +kernel

private def far_node_111000 : UniformFarTree := .split false far_node_1110000 far_node_1110001

private theorem far_node_111000_valid : far_node_111000.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true false) := ⟨far_node_1110000_valid, far_node_1110001_valid⟩

private def far_node_1110010 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩,
    ⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩⟩
]

private theorem far_node_1110010_valid : far_node_1110010.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true).half false false) := by decide +kernel

private def far_node_1110011 : UniformFarTree := .leaf ![
  ⟨⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(2201710990731/2000000000000:ℚ), (11008557623217/10000000000000:ℚ)⟩, ⟨17, 16, 0⟩, ⟨2201710990731, 2000000000000, 0⟩, ⟨11008557623217, 10000000000000, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_1110011_valid : far_node_1110011.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true).half false true) := by decide +kernel

private def far_node_111001 : UniformFarTree := .split false far_node_1110010 far_node_1110011

private theorem far_node_111001_valid : far_node_111001.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false false).half true true) := ⟨far_node_1110010_valid, far_node_1110011_valid⟩

private def far_node_11100 : UniformFarTree := .split true far_node_111000 far_node_111001

private theorem far_node_11100_valid : far_node_11100.Valid ((((((farRectRoot).half false true).half true true).half false true).half true false).half false false) := ⟨far_node_111000_valid, far_node_111001_valid⟩

private def far_node_1110100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(7878468396711/2000000000000:ℚ), (19696239140447/5000000000000:ℚ)⟩, ⟨19, 16, 1⟩, ⟨7878468396711, 4000000000000, 1⟩, ⟨19696239140447, 10000000000000, 1⟩⟩,
    ⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(264097875277/1250000000000:ℚ), (2112791291353/10000000000000:ℚ)⟩, ⟨3, 2, -2⟩, ⟨264097875277, 156250000000, -3⟩, ⟨2112791291353, 1250000000000, -3⟩⟩,
    ⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩,
    ⟨⟨(8887347212591/5000000000000:ℚ), (888736011367/500000000000:ℚ)⟩, ⟨23, 16, 0⟩, ⟨8887347212591, 5000000000000, 0⟩, ⟨888736011367, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110100_valid : far_node_1110100.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false).half false false) := by decide +kernel

private def far_node_1110101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(41047976389313/10000000000000:ℚ), (41048122680119/10000000000000:ℚ)⟩, ⟨39, 32, 1⟩, ⟨41047976389313, 40000000000000, 2⟩, ⟨41048122680119, 40000000000000, 2⟩⟩,
    ⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(269751051157/1000000000000:ℚ), (674379857871/2500000000000:ℚ)⟩, ⟨7, 4, -2⟩, ⟨269751051157, 250000000000, -2⟩, ⟨674379857871, 625000000000, -2⟩⟩,
    ⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩,
    ⟨⟨(9507527850939/5000000000000:ℚ), (19015086541673/10000000000000:ℚ)⟩, ⟨3, 2, 0⟩, ⟨9507527850939, 5000000000000, 0⟩, ⟨19015086541673, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110101_valid : far_node_1110101.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false).half false true) := by decide +kernel

private def far_node_111010 : UniformFarTree := .split false far_node_1110100 far_node_1110101

private theorem far_node_111010_valid : far_node_111010.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true false) := ⟨far_node_1110100_valid, far_node_1110101_valid⟩

private def far_node_1110110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩,
    ⟨⟨(47918162464019/10000000000000:ℚ), (23959175977081/5000000000000:ℚ)⟩, ⟨43, 32, 1⟩, ⟨47918162464019, 40000000000000, 2⟩, ⟨23959175977081, 20000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(5521830759287/10000000000000:ℚ), (5521839035271/10000000000000:ℚ)⟩, ⟨11, 8, -1⟩, ⟨5521830759287, 5000000000000, -1⟩, ⟨5521839035271, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩,
    ⟨⟨(3847004500211/2500000000000:ℚ), (769401736947/500000000000:ℚ)⟩, ⟨21, 16, 0⟩, ⟨3847004500211, 2500000000000, 0⟩, ⟨769401736947, 500000000000, 0⟩⟩⟩
]

private theorem far_node_1110110_valid : far_node_1110110.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true).half false false) := by decide +kernel

private def far_node_1110111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(451383299151/500000000000:ℚ), (564229269597/625000000000:ℚ)⟩, ⟨15, 8, -1⟩, ⟨451383299151, 250000000000, -1⟩, ⟨564229269597, 312500000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(22217024716017/5000000000000:ℚ), (44434216679153/10000000000000:ℚ)⟩, ⟨41, 32, 1⟩, ⟨22217024716017, 20000000000000, 2⟩, ⟨44434216679153, 40000000000000, 2⟩⟩,
    ⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4017475163093/10000000000000:ℚ), (4017484409151/10000000000000:ℚ)⟩, ⟨9, 8, -1⟩, ⟨4017475163093, 2500000000000, -2⟩, ⟨4017484409151, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(7195703953649/10000000000000:ℚ), (71957099301/100000000000:ℚ)⟩, ⟨13, 8, -1⟩, ⟨7195703953649, 5000000000000, -1⟩, ⟨71957099301, 50000000000, -1⟩⟩⟩,
  ⟨⟨⟨(3282700855419/2500000000000:ℚ), (1313081244781/1000000000000:ℚ)⟩, ⟨19, 16, 0⟩, ⟨3282700855419, 2500000000000, 0⟩, ⟨1313081244781, 1000000000000, 0⟩⟩,
    ⟨⟨(16565488391699/10000000000000:ℚ), (16565509493081/10000000000000:ℚ)⟩, ⟨11, 8, 0⟩, ⟨16565488391699, 10000000000000, 0⟩, ⟨16565509493081, 10000000000000, 0⟩⟩⟩
]

private theorem far_node_1110111_valid : far_node_1110111.Valid ((((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true).half false true) := by decide +kernel

private def far_node_111011 : UniformFarTree := .split false far_node_1110110 far_node_1110111

private theorem far_node_111011_valid : far_node_111011.Valid (((((((farRectRoot).half false true).half true true).half false true).half true false).half false true).half true true) := ⟨far_node_1110110_valid, far_node_1110111_valid⟩

private def far_node_11101 : UniformFarTree := .split true far_node_111010 far_node_111011

private theorem far_node_11101_valid : far_node_11101.Valid ((((((farRectRoot).half false true).half true true).half false true).half true false).half false true) := ⟨far_node_111010_valid, far_node_111011_valid⟩

private def far_node_1110 : UniformFarTree := .split false far_node_11100 far_node_11101

private theorem far_node_1110_valid : far_node_1110.Valid (((((farRectRoot).half false true).half true true).half false true).half true false) := ⟨far_node_11100_valid, far_node_11101_valid⟩

private def far_node_111100 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(4272863273577/1000000000000:ℚ), (2136439467173/500000000000:ℚ)⟩, ⟨5, 4, 1⟩, ⟨4272863273577, 4000000000000, 2⟩, ⟨2136439467173, 2000000000000, 2⟩⟩,
    ⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(208333116829/625000000000:ℚ), (3333339111233/10000000000000:ℚ)⟩, ⟨1, 1, -1⟩, ⟨208333116829, 156250000000, -2⟩, ⟨3333339111233, 2500000000000, -2⟩⟩,
    ⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_111100_valid : far_node_111100.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false false).half true false) := by decide +kernel

private def far_node_111101 : UniformFarTree := .leaf ![
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩,
    ⟨⟨(26661995422689/5000000000000:ℚ), (53324216097629/10000000000000:ℚ)⟩, ⟨23, 16, 1⟩, ⟨26661995422689, 20000000000000, 2⟩, ⟨53324216097629, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩
]

private theorem far_node_111101_valid : far_node_111101.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false false).half true true) := by decide +kernel

private def far_node_11110 : UniformFarTree := .split true far_node_111100 far_node_111101

private theorem far_node_11110_valid : far_node_11110.Valid ((((((farRectRoot).half false true).half true true).half false true).half true true).half false false) := ⟨far_node_111100_valid, far_node_111101_valid⟩

private def far_node_111110 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(1154099349583/250000000000:ℚ), (9232830438309/2000000000000:ℚ)⟩, ⟨21, 16, 1⟩, ⟨1154099349583, 1000000000000, 2⟩, ⟨9232830438309, 8000000000000, 2⟩⟩,
    ⟨⟨(26661995422689/5000000000000:ℚ), (53324216097629/10000000000000:ℚ)⟩, ⟨23, 16, 1⟩, ⟨26661995422689, 20000000000000, 2⟩, ⟨53324216097629, 40000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(4747633392693/10000000000000:ℚ), (1186910579581/2500000000000:ℚ)⟩, ⟨5, 4, -1⟩, ⟨4747633392693, 2500000000000, -2⟩, ⟨1186910579581, 625000000000, -2⟩⟩,
    ⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩,
    ⟨⟨(3560725566689/2500000000000:ℚ), (3560728744903/2500000000000:ℚ)⟩, ⟨5, 4, 0⟩, ⟨3560725566689, 2500000000000, 0⟩, ⟨3560728744903, 2500000000000, 0⟩⟩⟩
]

private theorem far_node_111110_valid : far_node_111110.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false true).half true false) := by decide +kernel

private def far_node_111111 : UniformFarTree := .leaf ![
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1242409475823/250000000000:ℚ), (49696580124939/10000000000000:ℚ)⟩, ⟨11, 8, 1⟩, ⟨1242409475823, 1000000000000, 2⟩, ⟨49696580124939, 40000000000000, 2⟩⟩,
    ⟨⟨(57045068225467/10000000000000:ℚ), (7130664863459/1250000000000:ℚ)⟩, ⟨3, 2, 1⟩, ⟨57045068225467, 40000000000000, 2⟩, ⟨7130664863459, 5000000000000, 2⟩⟩⟩,
  ⟨⟨⟨(6338355593601/10000000000000:ℚ), (6338362887333/10000000000000:ℚ)⟩, ⟨3, 2, -1⟩, ⟨6338355593601, 5000000000000, -1⟩, ⟨6338362887333, 5000000000000, -1⟩⟩,
    ⟨⟨(1:ℚ), (1:ℚ)⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩, ⟨1, 1, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩,
  ⟨⟨⟨(1618507988929/2000000000000:ℚ), (4046272133541/5000000000000:ℚ)⟩, ⟨7, 4, -1⟩, ⟨1618507988929, 1000000000000, -1⟩, ⟨4046272133541, 2500000000000, -1⟩⟩,
    ⟨⟨(3013108084033/2500000000000:ℚ), (1506554751803/1250000000000:ℚ)⟩, ⟨9, 8, 0⟩, ⟨3013108084033, 2500000000000, 0⟩, ⟨1506554751803, 1250000000000, 0⟩⟩⟩
]

private theorem far_node_111111_valid : far_node_111111.Valid (((((((farRectRoot).half false true).half true true).half false true).half true true).half false true).half true true) := by decide +kernel

private def far_node_11111 : UniformFarTree := .split true far_node_111110 far_node_111111

private theorem far_node_11111_valid : far_node_11111.Valid ((((((farRectRoot).half false true).half true true).half false true).half true true).half false true) := ⟨far_node_111110_valid, far_node_111111_valid⟩

private def far_node_1111 : UniformFarTree := .split false far_node_11110 far_node_11111

private theorem far_node_1111_valid : far_node_1111.Valid (((((farRectRoot).half false true).half true true).half false true).half true true) := ⟨far_node_11110_valid, far_node_11111_valid⟩

private def far_node_111 : UniformFarTree := .split true far_node_1110 far_node_1111

private theorem far_node_111_valid : far_node_111.Valid ((((farRectRoot).half false true).half true true).half false true) := ⟨far_node_1110_valid, far_node_1111_valid⟩

private def far_node_11 : UniformFarTree := .split false far_node_110 far_node_111

private theorem far_node_11_valid : far_node_11.Valid (((farRectRoot).half false true).half true true) := ⟨far_node_110_valid, far_node_111_valid⟩

private def far_node_1 : UniformFarTree := .split true far_node_10 far_node_11

private theorem far_node_1_valid : far_node_1.Valid ((farRectRoot).half false true) := ⟨far_node_10_valid, far_node_11_valid⟩

theorem uniform_far_subtree_certificate {x y : ℝ}
    (hx₀ : ((1/2:ℚ):ℝ)≤x) (hx₁ : x≤((1:ℚ):ℝ))
    (hy₀ : ((0:ℚ):ℝ)≤y) (hy₁ : y≤((1:ℚ):ℝ))
    (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have ax : (((farRectRoot).half false true)).horizontal.lo=(1/2:ℚ) := by decide +kernel
  have bx : (((farRectRoot).half false true)).horizontal.hi=(1:ℚ) := by decide +kernel
  have ay : (((farRectRoot).half false true)).vertical.lo=(0:ℚ) := by decide +kernel
  have by' : (((farRectRoot).half false true)).vertical.hi=(1:ℚ) := by decide +kernel
  exact UniformFarTree.sound far_node_1_valid
    (by simpa only [RatInterval.Contains,ax,bx] using And.intro hx₀ hx₁)
    (by simpa only [RatInterval.Contains,ay,by'] using And.intro hy₀ hy₁) hOrder hTail
end

section
open HlawkaSchatten.Threshold

private theorem uniform_moments_explicit (q x y : ℝ) :
    farMoments q x y=![|1+x+y|^q/3,|1-x-y|^q/3,|-1+x-y|^q/3,|-1-x+y|^q/3] := by
  funext i
  fin_cases i <;> rfl
end

section
open HlawkaSchatten.Threshold

theorem uniform_far_sorted_certificate {x y : ℝ} (hx₀ : 0≤x) (hx₁ : x≤1)
    (hy₀ : 0≤y) (hy₁ : y≤1) (hOrder : y≤x) (hTail : (uniformTailSplit:ℝ)≤x+y) :
    0≤farSlack criticalQ x y ∧
      (uniformRadius:ℝ)^2*farVariance criticalQ x y≤(farSlack criticalQ x y)^2 := by
  have htail : (7/25:ℝ)≤x+y := by norm_num [uniformTailSplit] at hTail; exact hTail
  by_cases h₀ : x≤(1/4:ℝ)
  · simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using
      HlawkaSchatten.LpThreshold.uniform_far_ray_first_band x y hx₀ h₀ hy₀ hOrder htail
  by_cases h₁ : x≤(1/2:ℝ)
  · simpa [farSlack,farVariance,uniform_moments_explicit,allPairs,criticalQ,uniformRadius,
    uniformAxisGain,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three] using
      HlawkaSchatten.LpThreshold.uniform_far_ray_second_band x y (le_of_not_ge h₀) h₁ hy₀ hOrder htail
  exact uniform_far_subtree_certificate (x:=x) (y:=y)
    (by simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (le_of_not_ge h₁ : (1/2:ℝ)≤x))
    (by simpa only [Rat.cast_one] using hx₁)
    (by simpa only [Rat.cast_zero] using hy₀)
    (by simpa only [Rat.cast_one] using hy₁) hOrder hTail
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2200000

local notation "qC" => criticalQ
local notation "uR" => (13/200:ℝ)
local notation "uK" => (7/4:ℝ)
local notation "uA" => (67/50:ℝ)
local notation "uS" => (7/25:ℝ)

private theorem uniform_vec_three_two {R : Type*} (a b c : R) :
    (![a,b,c] : Fin 3 → R) 2=c := rfl

private theorem uniform_chart_rhs (a : Fin 3 → ℝ) (j : Fin 3) (b c : ℝ) :
    (∑ k,a k*moment qC (rayPoint j b c k))=
      a j+a (rayLeft j)*moment qC b+a (rayRight j)*moment qC c := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> simp [rayPoint,rayLeft,rayRight,uniform_vec_three_two,moment] <;> ring

theorem uniform_near_chart {w : Fin 4 → ℝ} (hW : ∑ i,w i=1)
    (hw : ∀ i,0≤w i) (hD : ∑ i,(w i-1/4)^2≤uR^2)
    (j : Fin 3) (b c : ℝ) (hTail : |b|+|c|≤uS) :
    RayBudget qC w (uniformCoefficients w) (rayPoint j b c) (uK*walshImbalance w j) := by
  let η := walshImbalance w
  let x := fun i : Fin 4 => (walshSign i j:ℝ)-uK*η j
  let L := fun k : Fin 3 => (qC/3)*(∑ i,w i*walshSign i k*signedMoment qC (x i))
  let a := uniformCoefficients w
  let S := uniformTailCurvature*uS^(2-qC)
  let gL := uniformGradient (η (rayRight j)) (η (rayLeft j))
  let gR := uniformGradient (η (rayLeft j)) (η (rayRight j))
  have hL : |L (rayLeft j)|≤gL := uniform_chart_gradient hW hD j _ _
    (fun i => by rw [mul_comm]; exact (walshSign_products i j).2.1)
  have hR : |L (rayRight j)|≤gR := uniform_chart_gradient hW hD j _ _
    (fun i => by rw [mul_comm]; exact (walshSign_products i j).2.2)
  have hB : 0≤moment qC b := Real.rpow_nonneg (abs_nonneg _) _
  have hC : 0≤moment qC c := Real.rpow_nonneg (abs_nonneg _) _
  have axis := uniform_axis_bound hW hw hD j
  change (∑ i,w i*moment qC (x i/2))≤1/3-uA*(η j)^2 at axis
  have linear {z g v : ℝ} (hg : 0≤g) (hz : |z|≤g) :
      z*v≤uniformFloor*moment qC v+uniformPenalty g := by
    calc
      _ ≤ |z| * |v| := by rw [←abs_mul]; exact le_abs_self _
      _ ≤ g*|v| := mul_le_mul_of_nonneg_right hz (abs_nonneg _)
      _ ≤ _ := uniform_weighted_young hg (abs_nonneg _)
  have lineL := linear (uniformGradient_nonneg _ _) hL (v:=b)
  have lineR := linear (uniformGradient_nonneg _ _) hR (v:=c)
  have rem : uniformTailCurvature*(b^2+c^2)≤S*(moment qC b+moment qC c) := by
    calc
      _ ≤ uniformTailCurvature*(uS^(2-qC)*moment qC b+uS^(2-qC)*moment qC c) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (uniform_tail_square (by linarith only [hTail,abs_nonneg c]))
          (uniform_tail_square (by linarith only [hTail,abs_nonneg b])))
          uniformTailCurvature_nonneg
      _ = _ := by dsimp only [S]; ring
  have payL := mul_le_mul_of_nonneg_right (uniform_coefficients_ge_tail hW hD (rayLeft j)) hB
  have payR := mul_le_mul_of_nonneg_right (uniform_coefficients_ge_tail hW hD (rayRight j)) hC
  change (uniformFloor+S)*moment qC b≤a (rayLeft j)*moment qC b at payL
  change (uniformFloor+S)*moment qC c≤a (rayRight j)*moment qC c at payR
  have coeff : a j=1/3-uA*(η j)^2+uniformPenalty gL+uniformPenalty gR := rfl
  have T := uniform_chart_taylor hW hw hD j b c hTail
  change _≤(∑ i,w i*moment qC (x i/2))+L (rayLeft j)*b+L (rayRight j)*c+
    uniformTailCurvature*(b^2+c^2) at T
  unfold RayBudget
  rw [uniform_chart_rhs]
  refine T.trans ?_
  change _≤a j+a (rayLeft j)*moment qC b+a (rayRight j)*moment qC c
  linarith only [axis,lineL,lineR,rem,payL,payR,coeff]

theorem critical_scalar_budget_uniform_ball {w : Fin 4 → ℝ}
    (hW : ∑ i,w i=1) (hw : ∀ i,0≤w i)
    (hD : ∑ i,(w i-1/4)^2≤uR^2) : ScalarBudget qC w 1 := by
  have ha (j : Fin 3) : 0≤uniformCoefficients w j := by
    have h := uniform_coefficients_ge_tail hW hD j
    exact (add_nonneg uniformFloor_positive.le
      (mul_nonneg uniformTailCurvature_nonneg (Real.rpow_nonneg (by norm_num) _))).trans h
  apply scalarBudget_of_charts (zero_lt_one.trans criticalQ_between_one_two.1) ha
    (uniform_coefficients_sum hW hD)
  intro j b c hb hc
  rcases le_total (|b|+|c|) uS with h | h
  · exact ⟨_,uniform_near_chart hW hw hD j b c h⟩
  · have hDist : ∑ i,(w i-1/4)^2≤(uniformRadius:ℝ)^2 := by
      norm_num [uniformRadius] at *
      exact hD
    have hGain (j : Fin 3) : (1:ℝ)/3-(uniformAxisGain:ℝ)*(walshImbalance w j)^2≤
        uniformCoefficients w j := by
      have eq : (uniformAxisGain:ℝ)=(67/50:ℝ) := by norm_num [uniformAxisGain]
      rw [eq]
      exact uniform_coefficients_floor w j
    have hTail : (uniformTailSplit:ℝ)≤|b|+|c| := by
      norm_num [uniformTailSplit] at *
      exact h
    exact ⟨0,uniform_far_chart hW hDist hGain (@uniform_far_sorted_certificate) j b c hb hc hTail⟩


end HlawkaSchatten.Threshold
end

theorem solution :
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 →
      1/4<w 0 → w 0<1/2 → 7/100<w 2+w 3 →
      ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
        ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
          (∑ i,w i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
            (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2) := by
  intro w hsum hpos h32 h21 h10 hquarter hhalf hedge
  by_cases hBall : (∑ i,(w i-1/4)^2)≤(13/200 : ℝ)^2
  · have hw (i : Fin 4) : 0≤w i := by
      fin_cases i
      · exact hpos.le.trans (h32.trans (h21.trans h10))
      · exact hpos.le.trans (h32.trans h21)
      · exact hpos.le.trans h32
      · exact hpos.le
    have H := HlawkaSchatten.Threshold.critical_scalar_budget_uniform_ball hsum hw hBall
    simpa only [HlawkaSchatten.Threshold.ScalarBudget, HlawkaSchatten.Threshold.criticalQ,
      HlawkaSchatten.Threshold.signCenters, HlawkaSchatten.Threshold.moment] using H
  · exact HlawkaSchatten.LpThreshold.sorted_critical_scalar_budget_away_from_edge_and_uniform_ball w hsum hpos h32 h21 h10 hquarter hhalf hedge (lt_of_not_ge hBall)

#print axioms HlawkaSchatten.Threshold.critical_scalar_budget_uniform_ball
#print axioms solution
