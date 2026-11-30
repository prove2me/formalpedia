-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g1_rational480pack0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:53:05.956336+00:00
-- url     : https://prove2.me/submissions/06061cbb-4785-4c68-aa3f-8242a788ed09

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
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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

structure PackedPowerRow where
  center : ℕ × ℕ
  left : ℕ × ℕ
  right : ℕ × ℕ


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RayProfile.omittedBeta (p : RayProfile) (j : Fin 3) : ℚ :=
  (p.coefficients j-p.weights (![2,1,0] j))/p.weights 3

def RayProfile.OmittedCoherent (p : RayProfile) : Prop :=
  0 ≤ p.weights 3 ∧ ∀ j,
    p.coefficients j = p.weights (![2,1,0] j)+p.weights 3*p.omittedBeta j

instance (p : RayProfile) : Decidable p.OmittedCoherent := by
  unfold RayProfile.OmittedCoherent
  infer_instance

def omittedCornerArgs {R : Type*} [Sub R] (x : Fin 3 → R) : Fin 4 → R :=
  ![x 0,x 1,x 2,x 2-x 0-x 1]

def omittedCornerCenter (r : RayRectangle) (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (rayPoint main ((r.horizontal.lo+r.horizontal.hi)/2) ((r.vertical.lo+r.vertical.hi)/2))

def omittedCornerX (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,1,0],![1,0,0],![1,0,0]] main)

def omittedCornerY (main : Fin 3) : Fin 4 → ℚ :=
  omittedCornerArgs (![![0,0,1],![0,0,1],![0,1,0]] main)

def RayProfile.omittedWeights (p : RayProfile) : Fin 4 → ℚ :=
  ![-p.omittedBeta 0,-p.omittedBeta 1,-p.omittedBeta 2,1]

def omittedCornerPowerRows (r : RayRectangle) (main : Fin 3)
    (data : Fin 4 → PackedPowerRow) (i : Fin 4) : PowerRowCertificate :=
  let c := omittedCornerCenter r main i
  let range := affineArgumentInterval c (omittedCornerX main i) (omittedCornerY main i)
    r.horizontal.radius r.vertical.radius
  ⟨powerIntervalFromScaled |c| (data i).center,
    powerIntervalFromScaled |range.lo| (data i).left,
    powerIntervalFromScaled |range.hi| (data i).right⟩

def OmittedCornerValid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (data : Fin 4 → PackedPowerRow) (profiles : List RayProfile) : Prop :=
  let c := omittedCornerCenter r main
  let u := omittedCornerX main
  let v := omittedCornerY main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  let powers := omittedCornerPowerRows r main data
  (∀ i,(powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => p.weights 3 = 0 ∨
      affinePowerBound p.omittedWeights u v (fun i => (powers i).center.values)
        (fun i => (powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (data : Fin 4 → PackedPowerRow)
    (profiles : List RayProfile) : Decidable (OmittedCornerValid r main lo hi data profiles) := by
  unfold OmittedCornerValid
  infer_instance

theorem omittedCornerArgs_affine (r : RayRectangle) (main : Fin 3) (x y : ℝ) (i : Fin 4) :
    omittedCornerArgs (rayPoint main x y) i =
      (omittedCornerCenter r main i:ℝ)+(omittedCornerX main i:ℝ)*
        (x-((r.horizontal.lo+r.horizontal.hi)/2:ℚ))+(omittedCornerY main i:ℝ)*
        (y-((r.vertical.lo+r.vertical.hi)/2:ℚ)) := by
  fin_cases main <;> fin_cases i <;> simp [omittedCornerCenter,omittedCornerX,omittedCornerY,
    omittedCornerArgs, rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

private theorem omittedCorner_budget {q : ℝ} {p : RayProfile} (hp : p.OmittedCoherent)
    (x : Fin 3 → ℝ) (h : p.weights 3 = 0 ∨
      moment q (x 2-x 0-x 1) - (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)) ≤ 0) :
    RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      x (x 0+x 1-x 2) := by
  have hRow (i : Fin 4) : (signCenters (x 0) (x 1) (x 2) i-(x 0+x 1-x 2))/2 =
      (![x 2,-x 1,-x 0,x 2-x 0-x 1] : Fin 4 → ℝ) i := by
    fin_cases i <;> simp [signCenters,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hCoeffs (j : Fin 3) : (p.coefficients j:ℝ) =
      (p.weights (![2,1,0] j):ℝ)+(p.weights 3:ℝ)*(p.omittedBeta j:ℝ) := by
    exact_mod_cast hp.2 j
  have hE : (p.weights 3:ℝ)*(moment q (x 2-x 0-x 1)-
      (∑ j, (p.omittedBeta j:ℝ)*moment q (x j)))≤0 := by
    rcases h with h₀ | h₁
    · simp [h₀]
    · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hp.1) h₁
  unfold RayBudget
  simp_rw [hRow,hCoeffs]
  rw [Fin.sum_univ_four,Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at hE
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons,moment_even] at ⊢
  nlinarith only [hE]

theorem omittedCorner_centered {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    |x-((r.lo+r.hi)/2:ℚ)| ≤ (r.radius:ℝ) := by
  unfold RatInterval.radius
  push_cast
  exact abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hx.2]⟩

theorem adaptiveCornerCheck_omitted {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {lo hi : ℚ} {q : ℝ} (data : Fin 4 → PackedPowerRow) (hlo : 1<lo)
    (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) (hm : ps.Forall RayProfile.OmittedCoherent)
    (H : OmittedCornerValid r main lo hi data ps) : AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let R := rayPoint main x y
  refine ⟨R 0+R 1-R 2,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  obtain ⟨valid,check⟩ := H
  rcases List.forall_iff_forall_mem.mp check p hp with h₀ | h₁
  · exact Or.inl h₀
  · right
    have HB := affinePowerSum_nonpos_of_certificate p.omittedWeights (omittedCornerCenter r main)
      (omittedCornerX main) (omittedCornerY main) (omittedCornerPowerRows r main data)
      hlo hl hh valid h₁ (omittedCorner_centered hx) (omittedCorner_centered hy)
    unfold affinePowerSum at HB
    simp_rw [← omittedCornerArgs_affine] at HB
    rw [Fin.sum_univ_four] at HB
    rw [Fin.sum_univ_three]
    simp only [RayProfile.omittedWeights,omittedCornerArgs,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,Rat.cast_neg,Rat.cast_one,one_mul] at HB
    linarith only [HB]


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

private theorem rpow_three_halves_le_of_cube_le_sq {z bound : ℝ}
    (hz : 0 ≤ z) (hbound : 0 ≤ bound) (h : z ^ 3 ≤ bound ^ 2) :
    z ^ (3 / 2 : ℝ) ≤ bound := by
  have hpow : (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) = z ^ (3 : ℕ) := by
    calc
      (z ^ (3 / 2 : ℝ)) ^ (2 : ℕ) =
          (z ^ (3 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = z ^ (3 : ℝ) := by rw [← Real.rpow_mul hz]; norm_num
      _ = z ^ (3 : ℕ) := Real.rpow_natCast z 3
  exact (sq_le_sq₀ (Real.rpow_nonneg hz _) hbound).mp (hpow.symm ▸ h)

theorem moment_omitted_residual_nonpos_of_power_bounds {q cap budget : ℝ}
    (x beta lower upper : Fin 3 → ℝ)
    (hq : 3 / 2 ≤ q) (hq' : q ≤ 2)
    (hunit : ∀ j, |x j| ≤ 1) (hnonneg : ∀ j, 0 ≤ lower j)
    (hlower : ∀ j, lower j ≤ |x j|) (hupper : ∀ j, |x j| ≤ upper j)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))
    (hbound : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw (by linarith only [hq])).trans
    rcases hcap with ⟨hunit', hcube⟩ | ⟨hone, hsquare⟩
    · exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hunit' (by norm_num) hq).trans
        (rpow_three_halves_le_of_cube_le_sq hcap₀ hbudget hcube)
    · exact (Real.rpow_le_rpow_of_exponent_le hone hq').trans
        (by simpa only [Real.rpow_two] using hsquare)
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j ^ 2 else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      unfold moment
      have hl := (sq_le_sq₀ (hnonneg j) (abs_nonneg _)).mpr (hlower j)
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by linarith only [hq]) hq'
      exact hl.trans (by simpa only [Real.rpow_two] using hr)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      unfold moment
      have hr := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j)) (hunit j)
        (by norm_num : (0 : ℝ) ≤ 1) (by linarith only [hq] : (1 : ℝ) ≤ q)
      exact (by simpa only [Real.rpow_one] using hr : |x j| ^ q ≤ |x j|).trans (hupper j)
  exact sub_nonpos.mpr (hmoment.trans (hbound.trans hsum))


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private def monotoneRayBounds (r : RayRectangle) (main : Fin 3) : Fin 3 → RatInterval :=
  let unit : RatInterval := ⟨1, 1⟩
  ![![unit, r.horizontal, r.vertical], ![r.horizontal, unit, r.vertical],
    ![r.horizontal, r.vertical, unit]] main

private def minimumMagnitude (r : RatInterval) : ℚ := max 0 (max r.lo (-r.hi))

private def maximumMagnitude (r : RatInterval) : ℚ := max (-r.lo) r.hi

private theorem magnitude_contains {r : RatInterval} {x : ℝ} (hx : r.Contains x) :
    0 ≤ (minimumMagnitude r : ℝ) ∧ (minimumMagnitude r : ℝ) ≤ |x| ∧
      |x| ≤ (maximumMagnitude r : ℝ) := by
  unfold minimumMagnitude maximumMagnitude
  push_cast
  refine ⟨le_max_left _ _, max_le (abs_nonneg _) (max_le (hx.1.trans (le_abs_self _))
    ((neg_le_neg hx.2).trans (neg_le_abs _))), abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hx.1, le_max_left (-(r.lo : ℝ)) (r.hi : ℝ)]
  · exact hx.2.trans (le_max_right _ _)

private def omittedRayBounds (r : Fin 3 → RatInterval) : RatInterval :=
  ⟨(r 2).lo - (r 0).hi - (r 1).hi, (r 2).hi - (r 0).lo - (r 1).lo⟩

private def monotoneBudget (p : RayProfile) (r : Fin 3 → RatInterval) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * minimumMagnitude (r j) ^ 2
    else p.omittedBeta j * maximumMagnitude (r j)

def OmittedMonotoneValid (r : RayRectangle) (main : Fin 3) (p : RayProfile) : Prop :=
  let ranges := monotoneRayBounds r main
  let cap := maximumMagnitude (omittedRayBounds ranges)
  let budget := monotoneBudget p ranges
  (∀ j, maximumMagnitude (ranges j) ≤ 1) ∧ 0 ≤ budget ∧
    ((cap ≤ 1 ∧ cap ^ 3 ≤ budget ^ 2) ∨ (1 ≤ cap ∧ cap ^ 2 ≤ budget))

instance (r : RayRectangle) (main : Fin 3) (p : RayProfile) :
    Decidable (OmittedMonotoneValid r main p) := by
  unfold OmittedMonotoneValid
  infer_instance

theorem omitted_residual_nonpos_of_monotone_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} (hq : 3 / 2 ≤ q) (hq' : q ≤ 2) (valid : OmittedMonotoneValid r main p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (monotoneBudget p ranges : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then
        (p.omittedBeta j : ℝ) * (minimumMagnitude (ranges j) : ℝ) ^ 2
      else (p.omittedBeta j : ℝ) * (maximumMagnitude (ranges j) : ℝ) := by
    unfold monotoneBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_power_bounds z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    hq hq'
    (fun j => (magnitude_contains (hcontains j)).2.2.trans (by exact_mod_cast valid.1 j))
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.2.1)
    (by exact_mod_cast valid.2.2) hbudget.le


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem rpow_ratio_pow {z : ℝ} {m n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n = z ^ m := by
  have hcast : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  calc
    (z ^ ((m : ℝ) / (n : ℝ))) ^ n =
        (z ^ ((m : ℝ) / (n : ℝ))) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
    _ = z ^ (m : ℝ) := by rw [← Real.rpow_mul hz, div_mul_cancel₀ _ hcast]
    _ = z ^ m := Real.rpow_natCast z m

theorem rpow_ratio_le_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    z ^ ((m : ℝ) / (n : ℝ)) ≤ bound ↔ z ^ m ≤ bound ^ n := by
  rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hz _) hb hn, rpow_ratio_pow hz hn]

theorem le_rpow_ratio_iff {z bound : ℝ} {m n : ℕ}
    (hz : 0 ≤ z) (hb : 0 ≤ bound) (hn : n ≠ 0) :
    bound ≤ z ^ ((m : ℝ) / (n : ℝ)) ↔ bound ^ n ≤ z ^ m := by
  rw [← pow_le_pow_iff_left₀ hb (Real.rpow_nonneg hz _) hn, rpow_ratio_pow hz hn]

theorem moment_omitted_residual_nonpos_of_rational_powers {q cap budget : ℝ}
    (x beta lo hi lower upper : Fin 3 → ℝ)
    (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hlo : ∀ j, 0 ≤ lo j) (hhi : ∀ j, hi j ≤ 1)
    (hLower : ∀ j, lo j ≤ |x j|) (hUpper : ∀ j, |x j| ≤ hi j)
    (hLowerPower : ∀ j, 0 ≤ lower j ∧ lower j ^ 5 ≤ lo j ^ 8)
    (hUpperPower : ∀ j, 0 ≤ upper j ∧ hi j ^ 19 ≤ upper j ^ 12)
    (hraw : |x 2 - x 0 - x 1| ≤ cap) (hbudget : 0 ≤ budget)
    (hcap : (cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))
    (hbudgetLower : budget ≤ ∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) :
    moment q (x 2 - x 0 - x 1) - (∑ j, beta j * moment q (x j)) ≤ 0 := by
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hcap₀ := (abs_nonneg _).trans hraw
  have hmoment : moment q (x 2 - x 0 - x 1) ≤ budget := by
    unfold moment
    apply (Real.rpow_le_rpow (abs_nonneg _) hraw hq₀).trans
    rcases hcap with ⟨hcap₁, hproof⟩ | ⟨hcap₁, hproof⟩
    · have hratio : cap ^ (19 / 12 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_ge' hcap₀ hcap₁ (by norm_num) hq).trans hratio
    · have hratio : cap ^ (8 / 5 : ℝ) ≤ budget := by
        exact (rpow_ratio_le_iff (m:=8) (n:=5) hcap₀ hbudget (by decide)).mpr hproof
      exact (Real.rpow_le_rpow_of_exponent_le hcap₁ hq').trans hratio
  have hsum : (∑ j, if 0 ≤ beta j then beta j * lower j else beta j * upper j) ≤
      ∑ j, beta j * moment q (x j) := by
    apply Finset.sum_le_sum
    intro j _
    by_cases hsign : 0 ≤ beta j
    · rw [if_pos hsign]
      apply mul_le_mul_of_nonneg_left _ hsign
      have hratio : lower j ≤ lo j ^ (8 / 5 : ℝ) := by
        exact (le_rpow_ratio_iff (m:=8) (n:=5) (hlo j) (hLowerPower j).1 (by decide)).mpr
          (hLowerPower j).2
      have hbase := Real.rpow_le_rpow (hlo j) (hLower j) (by norm_num : 0 ≤ (8 / 5 : ℝ))
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) hq₀ hq'
      exact hratio.trans (hbase.trans hexponent)
    · rw [if_neg hsign]
      apply mul_le_mul_of_nonpos_left _ (le_of_not_ge hsign)
      have hratio : hi j ^ (19 / 12 : ℝ) ≤ upper j := by
        exact (rpow_ratio_le_iff (m:=19) (n:=12) ((abs_nonneg _).trans (hUpper j))
          (hUpperPower j).1 (by decide)).mpr (hUpperPower j).2
      have hexponent := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (x j))
        ((hUpper j).trans (hhi j)) (by norm_num) hq
      have hbase := Real.rpow_le_rpow (abs_nonneg (x j)) (hUpper j)
        (by norm_num : 0 ≤ (19 / 12 : ℝ))
      exact hexponent.trans (hbase.trans hratio)
  exact sub_nonpos.mpr (hmoment.trans (hbudgetLower.trans hsum))


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

private def rationalRayPowerBounds (r : RayRectangle) (main : Fin 3)
    (lower upper : Fin 3 → ℚ) : Prop :=
  let ranges := monotoneRayBounds r main
  ∀ j, maximumMagnitude (ranges j) ≤ 1 ∧
    (0 ≤ lower j ∧ lower j ^ 5 ≤ minimumMagnitude (ranges j) ^ 8) ∧
    (0 ≤ upper j ∧ maximumMagnitude (ranges j) ^ 19 ≤ upper j ^ 12)

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) :
    Decidable (rationalRayPowerBounds r main lower upper) := by
  unfold rationalRayPowerBounds
  infer_instance

private def rationalRayBudget (p : RayProfile) (lower upper : Fin 3 → ℚ) : ℚ :=
  ∑ j, if 0 ≤ p.omittedBeta j then p.omittedBeta j * lower j else p.omittedBeta j * upper j

private def rationalOmittedValid (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ)
    (p : RayProfile) : Prop :=
  let cap := maximumMagnitude (omittedRayBounds (monotoneRayBounds r main))
  let budget := rationalRayBudget p lower upper
  0 ≤ budget ∧ ((cap ≤ 1 ∧ cap ^ 19 ≤ budget ^ 12) ∨ (1 ≤ cap ∧ cap ^ 8 ≤ budget ^ 5))

private instance (r : RayRectangle) (main : Fin 3) (lower upper : Fin 3 → ℚ) (p : RayProfile) :
    Decidable (rationalOmittedValid r main lower upper p) := by
  unfold rationalOmittedValid
  infer_instance

private theorem omitted_residual_nonpos_of_rational_box {q : ℝ} {r : RayRectangle} {main : Fin 3}
    {p : RayProfile} {lower upper : Fin 3 → ℚ} (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (powers : rationalRayPowerBounds r main lower upper)
    (valid : rationalOmittedValid r main lower upper p)
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    let z := rayPoint main x y
    moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0 := by
  let z := rayPoint main x y
  let ranges := monotoneRayBounds r main
  change moment q (z 2 - z 0 - z 1) - (∑ j, (p.omittedBeta j : ℝ) * moment q (z j)) ≤ 0
  have hcontains (j : Fin 3) : (ranges j).Contains (z j) := by
    fin_cases main <;> fin_cases j <;>
      first | exact hx | exact hy
            | norm_num [ranges, z, monotoneRayBounds, rayPoint, RatInterval.Contains]
  have hargs : ((omittedRayBounds ranges).Contains (z 2 - z 0 - z 1)) := by
    have h₀ := hcontains 0
    have h₁ := hcontains 1
    have h₂ := hcontains 2
    change ((ranges 2).lo - (ranges 0).hi - (ranges 1).hi : ℚ) ≤
      z 2 - z 0 - z 1 ∧ z 2 - z 0 - z 1 ≤
        ((ranges 2).hi - (ranges 0).lo - (ranges 1).lo : ℚ)
    push_cast
    exact ⟨by linarith only [h₂.1, h₀.2, h₁.2], by linarith only [h₂.2, h₀.1, h₁.1]⟩
  have hbudget : (rationalRayBudget p lower upper : ℝ) =
      ∑ j, if 0 ≤ (p.omittedBeta j : ℝ) then (p.omittedBeta j : ℝ) * (lower j : ℝ)
        else (p.omittedBeta j : ℝ) * (upper j : ℝ) := by
    unfold rationalRayBudget
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    by_cases s : 0 ≤ p.omittedBeta j
    · simp [s, show (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
    · simp [s, show ¬ (0 : ℝ) ≤ p.omittedBeta j by exact_mod_cast s]
  exact moment_omitted_residual_nonpos_of_rational_powers z (fun j => (p.omittedBeta j : ℝ))
    (fun j => minimumMagnitude (ranges j)) (fun j => maximumMagnitude (ranges j))
    (fun j => lower j) (fun j => upper j) hq hq'
    (fun j => (magnitude_contains (hcontains j)).1)
    (fun j => by exact_mod_cast (powers j).1)
    (fun j => (magnitude_contains (hcontains j)).2.1)
    (fun j => (magnitude_contains (hcontains j)).2.2)
    (fun j => by exact_mod_cast (powers j).2.1)
    (fun j => by exact_mod_cast (powers j).2.2)
    (magnitude_contains hargs).2.2 (by exact_mod_cast valid.1)
    (by exact_mod_cast valid.2) hbudget.le

theorem adaptiveCornerCheck_omitted_rational {r : RayRectangle} {main : Fin 3} {ps : List RayProfile}
    {q : ℝ} (lower upper : Fin 3 → ℚ) (hq : 19 / 12 ≤ q) (hq' : q ≤ 8 / 5)
    (hm : ps.Forall RayProfile.OmittedCoherent) (powers : rationalRayPowerBounds r main lower upper)
    (valid : ps.Forall (fun p => p.weights 3 = 0 ∨ rationalOmittedValid r main lower upper p)) :
    AdaptiveCornerCheck main ps q r := by
  intro x y hx hy
  let z := rayPoint main x y
  refine ⟨z 0 + z 1 - z 2, List.forall_iff_forall_mem.mpr ?_⟩
  intro p hp
  apply omittedCorner_budget (List.forall_iff_forall_mem.mp hm p hp)
  rcases List.forall_iff_forall_mem.mp valid p hp with zero | numeric
  · exact Or.inl zero
  · exact Or.inr (omitted_residual_nonpos_of_rational_box hq hq' powers numeric hx hy)

end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_10 : RayRectangle := ⟨⟨(0:ℚ),(1:ℚ)⟩,⟨(-1:ℚ),(0:ℚ)⟩⟩

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw0 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (15942287/33554432:ℚ) (3074264848745,3074264848773) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (17612145/33554432:ℚ) (3600056686441,3600056686469) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (49496719/33554432:ℚ) (18517557569295,18517557569374) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw2,pw3,pw4]⟩

private def pw5 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (23266905/33554432:ℚ) (5597229210436,5597229210461) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (6489689/33554432:ℚ) (739755216249,739755216265) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (10287527/33554432:ℚ) (1535389588956,1535389588978) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (40044121/33554432:ℚ) (13234498370442,13234498370470) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw5,![pw6,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (20042107/33554432:ℚ) (4418502102499,4418502102527) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (21900933/33554432:ℚ) (5085417547143,5085417547169) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (45207931/33554432:ℚ) (16039719081183,16039719081237) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw10,pw1,![pw11,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (13633669/16777216:ℚ) (7197531035185,7197531035204) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (5245061/16777216:ℚ) (1583589130690,1583589130712) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (7337851/16777216:ℚ) (2696243565620,2696243565647) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (17827973/16777216:ℚ) (11010691494125,11010691494135) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw10,pw5,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap0Cap : ℚ := 4*(pw18.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw18 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(146629/2097152:ℚ), (531995/4194304:ℚ), (-13814307/16777216:ℚ)]

private def mixed_10000 : ℚ := (99387/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 2 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw20,pw21,pw22,pw23] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw24 := cornerPower qLo qHi (24153925/33554432:ℚ) (5939191123245,5939191123269) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (26177723/33554432:ℚ) (6747027426190,6747027426211) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (40931141/33554432:ℚ) (13702144389948,13702144389980) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw5,pw1,![pw24,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (3968723/4194304:ℚ) (9161075251999,9161075252008) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1871571/4194304:ℚ) (2783198552248,2783198552275) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2322733/4194304:ℚ) (3919246243112,3919246243140) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw5,pw5,![pw27,pw28,pw29,pw27]⟩

private def pw30 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw30.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(-329385/2097152:ℚ), (1534005/8388608:ℚ), (-12862279/16777216:ℚ)]

private def mixed_10001 : ℚ := (-92657/524288:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 2 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw35 := cornerPower qLo qHi (27389031/33554432:ℚ) (7248510065847,7248510065866) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (2223207/33554432:ℚ) (135423417162,135423417169) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (6165401/33554432:ℚ) (682028807996,682028808011) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (35777639/33554432:ℚ) (11070312641081,11070312641092) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw10,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (3157239/4194304:ℚ) (6375158680926,6375158680948) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1060087/4194304:ℚ) (1130505661320,1130505661340) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1561353/4194304:ℚ) (2088331267968,2088331267993) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (4730103/4194304:ℚ) (12099070040424,12099070040442) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw18,pw5,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (29238935/33554432:ℚ) (8039660696426,8039660696441) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (4073111/33554432:ℚ) (353552460341,353552460352) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (8509801/33554432:ℚ) (1136661161488,1136661161508) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (33433239/33554432:ℚ) (9942814308384,9942814308388) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw18,pw10,![pw43,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap3Cap : ℚ := 4*(pw47.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw47 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw48 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_1001000 : Fin 3 → ℚ := ![(388351/2097152:ℚ), (36089/2097152:ℚ), (-14733941/16777216:ℚ)]

private def mixed_1001000 : ℚ := (141103/524288:ℚ)

private def form_1001000 : CornerBilinear := cornerBilinearOf 2 shift_1001000 mixed_1001000

private theorem check_1001000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001000) (cross:=mixed_1001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001000) (ps:=profiles) box_1001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw48,pw49,pw50,pw51] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw52 := cornerPower qLo qHi (31484259/33554432:ℚ) (9039941478049,9039941478058) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6318435/33554432:ℚ) (709054645282,709054645298) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (10458781/33554432:ℚ) (1576096850877,1576096850899) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw10,pw10,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw55.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_1001001 : Fin 3 → ℚ := ![(-192035/1048576:ℚ), (449179/4194304:ℚ), (-872595/1048576:ℚ)]

private def mixed_1001001 : ℚ := (-117949/262144:ℚ)

private def form_1001001 : CornerBilinear := cornerBilinearOf 2 shift_1001001 mixed_1001001

private theorem check_1001001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001001) (cross:=mixed_1001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001001) (ps:=profiles) box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw56,pw57,pw58] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw59 := cornerPower qLo qHi (29797557/33554432:ℚ) (8284469444449,8284469444463) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (437429/33554432:ℚ) (10294271151,10294271154) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (3756875/33554432:ℚ) (311044461088,311044461098) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (33991861/33554432:ℚ) (10207408468102,10207408468106) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (31646611/33554432:ℚ) (9113936554943,9113936554952) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (2286483/33554432:ℚ) (141583097994,141583098001) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (6102125/33554432:ℚ) (670967870746,670967870762) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw63,pw64,pw65,pw63]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(62237/524288:ℚ), (-155687/1048576:ℚ), (-15428867/16777216:ℚ)]

private def mixed_10010100 : ℚ := (425/131072:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 2 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw55,pw49,pw66] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw67 := cornerPower qLo qHi (31403183/33554432:ℚ) (9003072923798,9003072923807) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (54097/33554432:ℚ) (374861322,374861325) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2151249/33554432:ℚ) (128542248004,128542248011) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33500335/33554432:ℚ) (9974459029294,9974459029298) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (7639979/8388608:ℚ) (8622915131675,8622915131686) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (299947/8388608:ℚ) (50947317761,50947317766) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (1272917/8388608:ℚ) (503605370818,503605370831) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (8164267/8388608:ℚ) (9579452985215,9579452985221) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw47,pw18,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (31958171/33554432:ℚ) (9256558556584,9256558556591) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (500891/33554432:ℚ) (12759918858,12759918861) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3693413/33554432:ℚ) (302757937261,302757937271) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw75,pw76,pw77,pw75]⟩

private def pw78 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap7Cap : ℚ := 4*(pw78.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw78 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw79.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1001010100 : Fin 3 → ℚ := ![(700959/1048576:ℚ), (-278525/524288:ℚ), (-16231593/16777216:ℚ)]

private def mixed_1001010100 : ℚ := (207371/65536:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 2 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw79,pw80,pw81] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw82 := cornerPower qLo qHi (32094201/33554432:ℚ) (9319084657313,9319084657321) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (411655/33554432:ℚ) (9349610563,9349610566) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (1460231/33554432:ℚ) (69557769915,69557769920) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (33142777/33554432:ℚ) (9806251355389,9806251355393) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw78,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (31552357/33554432:ℚ) (9070951356441,9070951356450) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (95077/33554432:ℚ) (916287109,916287112) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (3050651/33554432:ℚ) (223608148861,223608148869) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (32600933/33554432:ℚ) (9553367567924,9553367567930) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw78,pw47,![pw86,pw87,pw88,pw89]⟩

private def pw90 := cornerPower qLo qHi (16219001/16777216:ℚ) (9477803828758,9477803828765) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (33927/16777216:ℚ) (536827241,536827244) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (1082503/16777216:ℚ) (129847543267,129847543273) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw78,pw78,![pw90,pw91,pw92,pw90]⟩

private def pw93 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap9Cap : ℚ := 4*(pw93.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw93 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw94.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw96 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_100101010100 : Fin 3 → ℚ := ![(-3535/131072:ℚ), (-83365/262144:ℚ), (-16008003/16777216:ℚ)]

private def mixed_100101010100 : ℚ := (-194627/16384:ℚ)

private def form_100101010100 : CornerBilinear := cornerBilinearOf 2 shift_100101010100 mixed_100101010100

private theorem check_100101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010100) (cross:=mixed_100101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010100) (ps:=profiles) box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt15 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw94,pw95,pw96] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def pw97 := cornerPower qLo qHi (8154437/8388608:ℚ) (9561178589334,9561178589340) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (234171/8388608:ℚ) (34412780790,34412780794) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw97,pw98,pw98,pw97]⟩

private def pw99 := cornerPower qLo qHi (32290239/33554432:ℚ) (9409466352119,9409466352126) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (215617/33554432:ℚ) (3354719215,3354719218) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (1788481/33554432:ℚ) (95922796735,95922796741) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (32814527/33554432:ℚ) (9652762714263,9652762714269) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw93,pw78,![pw99,pw100,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (16442551/16777216:ℚ) (9685687911448,9685687911453) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (334665/16777216:ℚ) (20201798537,20201798541) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (596809/16777216:ℚ) (50532681974,50532681979) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16180407/16777216:ℚ) (9442083130822,9442083130829) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw93,pw0,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap11Cap : ℚ := 4*(pw107.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw107 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := 4*(pw93.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw93 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101010 : Fin 3 → ℚ := ![(-2605/131072:ℚ), (741/524288:ℚ), (-3960133/4194304:ℚ)]

private def mixed_1001010101010 : ℚ := (-17829/2048:ℚ)

private def form_1001010101010 : CornerBilinear := cornerBilinearOf 2 shift_1001010101010 mixed_1001010101010

private theorem check_1001010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101010) (cross:=mixed_1001010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101010) (ps:=profiles) box_1001010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw79,pw96] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw108 := cornerPower qLo qHi (33120517/33554432:ℚ) (9795814421133,9795814421137) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (433915/33554432:ℚ) (10163507804,10163507808) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1482491/33554432:ℚ) (71245862447,71245862452) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (32071941/33554432:ℚ) (9308842233978,9308842233986) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw78,pw0,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw112.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101011 : Fin 3 → ℚ := ![(26729/262144:ℚ), (17077/524288:ℚ), (-15872471/16777216:ℚ)]

private def mixed_1001010101011 : ℚ := (-21913/2048:ℚ)

private def form_1001010101011 : CornerBilinear := cornerBilinearOf 2 shift_1001010101011 mixed_1001010101011

private theorem check_1001010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101011) (cross:=mixed_1001010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101011) (ps:=profiles) box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt17 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw95,pw96] (by decide +kernel) (gx:=gap13Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_100101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010101 :=
  adaptiveCornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw113 := cornerPower qLo qHi (8171419/8388608:ℚ) (9592756955139,9592756955144) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (44955/8388608:ℚ) (2515879281,2515879284) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (741477/8388608:ℚ) (213843397775,213843397784) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (7909275/8388608:ℚ) (9109595594914,9109595594923) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw47,pw78,![pw113,pw114,pw115,pw116]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw94.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010110 : Fin 3 → ℚ := ![(217377/262144:ℚ), (-519497/524288:ℚ), (-16456897/16777216:ℚ)]

private def mixed_100101010110 : ℚ := (39535/4096:ℚ)

private def form_100101010110 : CornerBilinear := cornerBilinearOf 2 shift_100101010110 mixed_100101010110

private theorem check_100101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010110) (cross:=mixed_100101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010110) (ps:=profiles) box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt14 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw55,pw96] (by decide +kernel) (gx:=gap14Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def box_1001010101110 : RayRectangle := box_100101010111.half true false

private def pw117 := cornerPower qLo qHi (16402387/16777216:ℚ) (9648215923792,9648215923798) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (112685/16777216:ℚ) (3598389974,3598389977) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (899117/16777216:ℚ) (96753194804,96753194810) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (16140243/16777216:ℚ) (9404962204867,9404962204874) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw78,pw93,![pw117,pw118,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (33077591/33554432:ℚ) (9775699507839,9775699507844) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (47447/33554432:ℚ) (304497798,304497801) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2573993/33554432:ℚ) (170820861115,170820861122) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (31504727/33554432:ℚ) (9049257899037,9049257899047) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw47,pw93,![pw121,pw122,pw123,pw124]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw112.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101110 : Fin 3 → ℚ := ![(28291/65536:ℚ), (-79485/262144:ℚ), (-8048185/8388608:ℚ)]

private def mixed_1001010101110 : ℚ := (-25143/8192:ℚ)

private def form_1001010101110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101110 mixed_1001010101110

private theorem check_1001010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101110) (cross:=mixed_1001010101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101110) (ps:=profiles) box_1001010101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw95,pw31] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001010101111 : RayRectangle := box_100101010111.half true true

private def box_10010101011110 : RayRectangle := box_1001010101111.half true false

private def pw125 := cornerPower qLo qHi (32968037/33554432:ℚ) (9724432248674,9724432248679) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (324251/33554432:ℚ) (6404848724,6404848727) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1634971/33554432:ℚ) (83204931080,83204931085) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (32181605/33554432:ℚ) (9359341772476,9359341772483) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw78,pw107,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (520289/524288:ℚ) (9879377173182,9879377173186) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (97/524288:ℚ) (12124248,12124251) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (36767/524288:ℚ) (148175430661,148175430668) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (491617/524288:ℚ) (9030490761806,9030490761815) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw47,pw107,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw134.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011110 : Fin 3 → ℚ := ![(136187/524288:ℚ), (25451/131072:ℚ), (-15965983/16777216:ℚ)]

private def mixed_10010101011110 : ℚ := (-28821/2048:ℚ)

private def form_10010101011110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011110 mixed_10010101011110

private theorem check_10010101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011110) (cross:=mixed_10010101011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011110) (ps:=profiles) box_10010101011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt25 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw95,pw31] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_10010101011111 : RayRectangle := box_1001010101111.half true true

private def box_100101010111110 : RayRectangle := box_10010101011111.half false false

private def pw135 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (4153577/4194304:ℚ) (9846536646995,9846536646999) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (7959/4194304:ℚ) (485340849,485340852) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (237335/4194304:ℚ) (105457934043,105457934050) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (3989737/4194304:ℚ) (9238076000182,9238076000190) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw135,pw107,![pw136,pw137,pw138,pw139]⟩

private def pw140 := cornerPower qLo qHi (16712327/16777216:ℚ) (9938768013338,9938768013341) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (64889/16777216:ℚ) (1500377688,1500377691) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (851321/16777216:ℚ) (88728975437,88728975443) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (15925895/16777216:ℚ) (9207768933089,9207768933097) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw135,pw0,![pw140,pw141,pw142,pw143]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw94.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := 4*(pw133.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_100101010111110 : Fin 3 → ℚ := ![(-41993/262144:ℚ), (16427/32768:ℚ), (-15735027/16777216:ℚ)]

private def mixed_100101010111110 : ℚ := (-21779/1024:ℚ)

private def form_100101010111110 : CornerBilinear := cornerBilinearOf 2 shift_100101010111110 mixed_100101010111110

private theorem check_100101010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101010111110) (cross:=mixed_100101010111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101010111110) (ps:=profiles) box_100101010111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt21 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw79,pw31] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_100101010111111 : RayRectangle := box_10010101011111.half false true

private def box_1001010101111110 : RayRectangle := box_100101010111111.half true false

private def pw144 := cornerPower qLo qHi (2083245/2097152:ℚ) (9895099246875,9895099246879) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (5715/2097152:ℚ) (861357614,861357617) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (112211/2097152:ℚ) (96509582987,96509582993) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (1993133/2097152:ℚ) (9225340959620,9225340959628) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw135,pw133,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (16711239/16777216:ℚ) (9937742514326,9937742514329) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (441/16777216:ℚ) (550079,550082) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1114553/16777216:ℚ) (135993381968,135993381975) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (15728199/16777216:ℚ) (9027265677381,9027265677391) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw47,pw133,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (1/16:ℚ) pw152.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-1/128:ℚ) (-1/256:ℚ) pw154.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw154 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001010101111110 : Fin 3 → ℚ := ![(37727/65536:ℚ), (12133/32768:ℚ), (-4081075/4194304:ℚ)]

private def mixed_1001010101111110 : ℚ := (-10339/512:ℚ)

private def form_1001010101111110 : CornerBilinear := cornerBilinearOf 2 shift_1001010101111110 mixed_1001010101111110

private theorem check_1001010101111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010101111110) (cross:=mixed_1001010101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010101111110) (ps:=profiles) box_1001010101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt29 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw95,pw31] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_1001010101111111 : RayRectangle := box_100101010111111.half true true

private def box_10010101011111110 : RayRectangle := box_1001010101111111.half false false

private def pw155 := cornerPower qLo qHi (7/128:ℚ) (99907920551,99907920557) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (33390181/33554432:ℚ) (9922526269420,9922526269424) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (33179/33554432:ℚ) (172729859,172729862) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (1999259/33554432:ℚ) (114448423211,114448423217) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (31686245/33554432:ℚ) (9132034310371,9132034310380) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw155,pw133,![pw156,pw157,pw158,pw159]⟩

private def pw160 := cornerPower qLo qHi (33492811/33554432:ℚ) (9970908611605,9970908611608) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (61621/33554432:ℚ) (460796397,460796400) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (1896629/33554432:ℚ) (105277435010,105277435016) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (31657803/33554432:ℚ) (9119045725528,9119045725537) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw155,pw0,![pw160,pw161,pw162,pw163]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/64:ℚ) (7/128:ℚ) pw152.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/64:ℚ):ℝ) ((7/128:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := 4*(pw153.cert.values.hi)

private theorem gap22 : MomentBlendGap criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_uniform pw153 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10010101011111110 : Fin 3 → ℚ := ![(62915/131072:ℚ), (16089/32768:ℚ), (-507453/524288:ℚ)]

private def mixed_10010101011111110 : ℚ := (-1237/64:ℚ)

private def form_10010101011111110 : CornerBilinear := cornerBilinearOf 2 shift_10010101011111110 mixed_10010101011111110

private theorem check_10010101011111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011111110) (cross:=mixed_10010101011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011111110) (ps:=profiles) box_10010101011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt28 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw79,pw31] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_10010101011111111 : RayRectangle := box_1001010101111111.half false true

private theorem check_10010101011111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111111 :=
  adaptiveCornerCheck_omitted (r:=box_10010101011111111) (main:=2) ![⟨(111452677240,111452677246),
    (1826887690105,1826887690165),
    (1975308641971,1975308642033)⟩,⟨(508052633,508052636),
    (390184423104,390184423130),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9117258399952,9117258399961),
    (9629511313651,9629511313660),
    (9699741024425,9699741024433)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010101111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111111 :=
  adaptiveCornerCheck_split box_1001010101111111 false check_10010101011111110 check_10010101011111111

private theorem check_100101010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111111 :=
  adaptiveCornerCheck_split box_100101010111111 true check_1001010101111110 check_1001010101111111

private theorem check_10010101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011111 :=
  adaptiveCornerCheck_split box_10010101011111 false check_100101010111110 check_100101010111111

private theorem check_1001010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101111 :=
  adaptiveCornerCheck_split box_1001010101111 true check_10010101011110 check_10010101011111

private theorem check_100101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010111 :=
  adaptiveCornerCheck_split box_100101010111 true check_1001010101110 check_1001010101111

private theorem check_10010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw164 := cornerPower qLo qHi (32783807/33554432:ℚ) (9638443910479,9638443910484) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1326527/33554432:ℚ) (59737087351,59737087356) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (4964929/33554432:ℚ) (483882273164,483882273177) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (30686655/33554432:ℚ) (8679664024925,8679664024936) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw18,pw47,![pw164,pw165,pw166,pw167]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw79.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw168 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_1001010110 : Fin 3 → ℚ := ![(483999/1048576:ℚ), (-305369/524288:ℚ), (-16014633/16777216:ℚ)]

private def mixed_1001010110 : ℚ := (261059/65536:ℚ)

private def form_1001010110 : CornerBilinear := cornerBilinearOf 2 shift_1001010110 mixed_1001010110

private theorem check_1001010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010110) (cross:=mixed_1001010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010110) (ps:=profiles) box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt11 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw95,pw168,pw96] (by decide +kernel) (gx:=gap23Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def box_10010101110 : RayRectangle := box_1001010111.half true false

private def box_100101011100 : RayRectangle := box_10010101110.half false false

private def pw169 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (32374745/33554432:ℚ) (9448526371316,9448526371322) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (917465/33554432:ℚ) (33300396565,33300396569) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (4325415/33554432:ℚ) (388887353457,388887353468) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (31326169/33554432:ℚ) (8968103052188,8968103052197) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw169,pw47,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (33011503/33554432:ℚ) (9744760837937,9744760837942) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (505647/33554432:ℚ) (12952479874,12952479878) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3688657/33554432:ℚ) (302140255362,302140255372) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (30914351/33554432:ℚ) (8781962294501,8781962294512) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw169,pw78,![pw174,pw175,pw176,pw177]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (3/32:ℚ) pw79.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011100 : Fin 3 → ℚ := ![(36151/65536:ℚ), (-384711/524288:ℚ), (-16165805/16777216:ℚ)]

private def mixed_100101011100 : ℚ := (90747/16384:ℚ)

private def form_100101011100 : CornerBilinear := cornerBilinearOf 2 shift_100101011100 mixed_100101011100

private theorem check_100101011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011100) (cross:=mixed_100101011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011100) (ps:=profiles) box_100101011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt22 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw80,pw31] (by decide +kernel) (gx:=gap24Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_100101011101 : RayRectangle := box_10010101110.half false true

private def pw178 := cornerPower qLo qHi (33388023/33554432:ℚ) (9921509866963,9921509866967) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (882167/33554432:ℚ) (31292748401,31292748405) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4360713/33554432:ℚ) (393929312502,393929312513) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (30242295/33554432:ℚ) (8481301182190,8481301182202) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw18,pw78,![pw178,pw179,pw180,pw181]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/32:ℚ) (1/8:ℚ) pw95.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw182 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_100101011101 : Fin 3 → ℚ := ![(90155/262144:ℚ), (-13131/32768:ℚ), (-15839111/16777216:ℚ)]

private def mixed_100101011101 : ℚ := (16271/8192:ℚ)

private def form_100101011101 : CornerBilinear := cornerBilinearOf 2 shift_100101011101 mixed_100101011101

private theorem check_100101011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011101) (cross:=mixed_100101011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011101) (ps:=profiles) box_100101011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt33 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw79,pw80,pw182] (by decide +kernel) (gx:=gap25Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_10010101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101110 :=
  adaptiveCornerCheck_split box_10010101110 false check_100101011100 check_100101011101

private def box_10010101111 : RayRectangle := box_1001010111.half true true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def box_1001010111100 : RayRectangle := box_100101011110.half false false

private def pw183 := cornerPower qLo qHi (33351081/33554432:ℚ) (9904116411402,9904116411406) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (320937/33554432:ℚ) (6301406697,6301406700) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3349079/33554432:ℚ) (259257123650,259257123660) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (30729641/33554432:ℚ) (8698942703088,8698942703099) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw169,pw93,![pw183,pw184,pw185,pw186]⟩

private def shift_1001010111100 : Fin 3 → ℚ := ![(303135/524288:ℚ), (-234445/262144:ℚ), (-126953/131072:ℚ)]

private def mixed_1001010111100 : ℚ := (52337/8192:ℚ)

private def form_1001010111100 : CornerBilinear := cornerBilinearOf 2 shift_1001010111100 mixed_1001010111100

private theorem check_1001010111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010111100) (cross:=mixed_1001010111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010111100) (ps:=profiles) box_1001010111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw55,pw31] (by decide +kernel) (gx:=gap24Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1001010111101 : RayRectangle := box_100101011110.half false true

private theorem check_1001010111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001010111101) (main:=2) ![(11877/524288:ℚ), (1351/1048576:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1085/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011110 :=
  adaptiveCornerCheck_split box_100101011110 false check_1001010111100 check_1001010111101

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def box_1001010111110 : RayRectangle := box_100101011111.half false false

private def box_10010101111100 : RayRectangle := box_1001010111110.half true false

private def box_100101011111000 : RayRectangle := box_10010101111100.half false false

private def pw187 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (33199207/33554432:ℚ) (9832727779971,9832727779975) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (169063/33554432:ℚ) (2281547785,2281547788) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (2976665/33554432:ℚ) (215073974095,215073974104) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (31102055/33554432:ℚ) (8866625337753,8866625337764) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw187,pw93,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (33390951/33554432:ℚ) (9922888943176,9922888943180) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (98663/33554432:ℚ) (971663628,971663631) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2784921/33554432:ℚ) (193533152516,193533152524) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (31031655/33554432:ℚ) (8834836604707,8834836604717) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw187,pw107,![pw192,pw193,pw194,pw195]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (5/64:ℚ) pw79.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101011111000 : Fin 3 → ℚ := ![(99425/131072:ℚ), (-206477/131072:ℚ), (-16489009/16777216:ℚ)]

private def mixed_100101011111000 : ℚ := (29161/2048:ℚ)

private def form_100101011111000 : CornerBilinear := cornerBilinearOf 2 shift_100101011111000 mixed_100101011111000

private theorem check_100101011111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011111000) (cross:=mixed_100101011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011111000) (ps:=profiles) box_100101011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw94,pw95,pw31] (by decide +kernel) (gx:=gap26Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_100101011111001 : RayRectangle := box_10010101111100.half false true

private theorem check_100101011111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_100101011111001) (main:=2) ![(1109/65536:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(24711/1048576:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_10010101111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111100 :=
  adaptiveCornerCheck_split box_10010101111100 false check_100101011111000 check_100101011111001

private def box_10010101111101 : RayRectangle := box_1001010111110.half true true

private theorem check_10010101111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111101 :=
  adaptiveCornerCheck_omitted (r:=box_10010101111101) (main:=2) ![⟨(175838397709,175838397717),
    (1975308641971,1975308642033),
    (2504042796019,2504042796085)⟩,⟨(1524157901,1524157904),
    (585276634656,585276634690),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8849465476287,8849465476298),
    (9440428223900,9440428223913),
    (9676371313717,9676371313726)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001010111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111110 :=
  adaptiveCornerCheck_split box_1001010111110 true check_10010101111100 check_10010101111101

private def box_1001010111111 : RayRectangle := box_100101011111.half false true

private theorem check_1001010111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001010111111) (main:=2) ![(11877/524288:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100101011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011111 :=
  adaptiveCornerCheck_split box_100101011111 false check_1001010111110 check_1001010111111

private theorem check_10010101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101111 :=
  adaptiveCornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010111 :=
  adaptiveCornerCheck_split box_1001010111 true check_10010101110 check_10010101111

private theorem check_100101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def box_100101100 : RayRectangle := box_10010110.half false false

private def pw196 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (30390351/33554432:ℚ) (8547205480539,8547205480551) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (5224527/33554432:ℚ) (524591404210,524591404223) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (9455537/33554432:ℚ) (1343289664565,1343289664587) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (32487503/33554432:ℚ) (9500737856766,9500737856772) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw196,pw10,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (32563263/33554432:ℚ) (9535877389164,9535877389170) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (3203135/33554432:ℚ) (241580256277,241580256286) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (7282625/33554432:ℚ) (888050571695,888050571713) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (30466111/33554432:ℚ) (8581001365023,8581001365035) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw196,pw18,![pw201,pw202,pw203,pw204]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw55.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_100101100 : Fin 3 → ℚ := ![(11459/32768:ℚ), (-195013/524288:ℚ), (-15913295/16777216:ℚ)]

private def mixed_100101100 : ℚ := (58691/32768:ℚ)

private def form_100101100 : CornerBilinear := cornerBilinearOf 2 shift_100101100 mixed_100101100

private theorem check_100101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101100) (cross:=mixed_100101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101100) (ps:=profiles) box_100101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt11 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw80,pw205,pw96] (by decide +kernel) (gx:=gap27Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_100101101 : RayRectangle := box_10010110.half false true

private def box_1001011010 : RayRectangle := box_100101101.half true false

private def pw206 := cornerPower qLo qHi (984953/1048576:ℚ) (9055527128188,9055527128197) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (132985/1048576:ℚ) (378974491614,378974491626) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (260231/1048576:ℚ) (1098287136574,1098287136594) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw196,pw196,![pw206,pw207,pw208,pw206]⟩

private def pw209 := cornerPower qLo qHi (32480981/33554432:ℚ) (9497715015886,9497715015892) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (5218005/33554432:ℚ) (523553839114,523553839127) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (9462059/33554432:ℚ) (1344758492280,1344758492301) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (30383829/33554432:ℚ) (8544298373967,8544298373979) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw10,pw196,![pw209,pw210,pw211,pw212]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw168.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap29Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw168.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw213 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1001011010 : Fin 3 → ℚ := ![(60045/131072:ℚ), (-236919/524288:ℚ), (-16421067/16777216:ℚ)]

private def mixed_1001011010 : ℚ := (131423/65536:ℚ)

private def form_1001011010 : CornerBilinear := cornerBilinearOf 2 shift_1001011010 mixed_1001011010

private theorem check_1001011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011010) (cross:=mixed_1001011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011010) (ps:=profiles) box_1001011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt9 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw213,pw205,pw31] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001011011 : RayRectangle := box_100101101.half true true

private def box_10010110110 : RayRectangle := box_1001011011.half false false

private def pw214 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (15999085/16777216:ℚ) (9274927944603,9274927944611) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (2367597/16777216:ℚ) (448878379316,448878379329) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (4448147/16777216:ℚ) (1219563751800,1219563751820) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (15474797/16777216:ℚ) (8797835624965,8797835624976) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw214,pw196,![pw215,pw216,pw217,pw218]⟩

private def pw219 := cornerPower qLo qHi (16515467/16777216:ℚ) (9753853578190,9753853578194) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1835403/16777216:ℚ) (299826026567,299826026577) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (3931765/16777216:ℚ) (1002914395080,1002914395099) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (14942603/16777216:ℚ) (8323126014934,8323126014947) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw214,pw18,![pw219,pw220,pw221,pw222]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (7/32:ℚ) pw168.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((7/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap31Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw55.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110110 : Fin 3 → ℚ := ![(80623/524288:ℚ), (-68209/1048576:ℚ), (-15213591/16777216:ℚ)]

private def mixed_10010110110 : ℚ := (12003/32768:ℚ)

private def form_10010110110 : CornerBilinear := cornerBilinearOf 2 shift_10010110110 mixed_10010110110

private theorem check_10010110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110110) (cross:=mixed_10010110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110110) (ps:=profiles) box_10010110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw80,pw49,pw31] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_10010110111 : RayRectangle := box_1001011011.half false true

private def pw223 := cornerPower qLo qHi (261745/262144:ℚ) (9975886594785,9975886594788) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (32369/262144:ℚ) (363247974574,363247974585) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (65935/262144:ℚ) (1121852030547,1121852030567) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (228977/262144:ℚ) (8070241414756,8070241414770) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw10,pw18,![pw223,pw224,pw225,pw226]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (7/32:ℚ) (1/4:ℚ) pw213.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((7/32:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw213 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010110111 : Fin 3 → ℚ := ![(9079/65536:ℚ), (-56883/1048576:ℚ), (-7578827/8388608:ℚ)]

private def mixed_10010110111 : ℚ := (10385/32768:ℚ)

private def form_10010110111 : CornerBilinear := cornerBilinearOf 2 shift_10010110111 mixed_10010110111

private theorem check_10010110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010110111) (cross:=mixed_10010110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010110111) (ps:=profiles) box_10010110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw80,pw205,pw182] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1001011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011011 :=
  adaptiveCornerCheck_split box_1001011011 false check_10010110110 check_10010110111

private theorem check_100101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101101 :=
  adaptiveCornerCheck_split box_100101101 true check_1001011010 check_1001011011

private theorem check_10010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010110 :=
  adaptiveCornerCheck_split box_10010110 false check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half true true

private def box_100101110 : RayRectangle := box_10010111.half true false

private def box_1001011100 : RayRectangle := box_100101110.half false false

private def box_10010111000 : RayRectangle := box_1001011100.half true false

private def pw227 := cornerPower qLo qHi (16102799/16777216:ℚ) (9370403828001,9370403828008) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (898447/16777216:ℚ) (96638946904,96638946910) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (2771569/16777216:ℚ) (576193713836,576193713850) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (15578511/16777216:ℚ) (8891474667262,8891474667272) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw18,pw169,![pw227,pw228,pw229,pw230]⟩

private def pw231 := cornerPower qLo qHi (8275199/8388608:ℚ) (9786571362246,9786571362250) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (673023/8388608:ℚ) (183408726665,183408726673) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (1686273/8388608:ℚ) (786426855922,786426855939) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7488767/8388608:ℚ) (8353985378405,8353985378419) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw196,pw169,![pw231,pw232,pw233,pw234]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw95.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw95 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10010111000 : Fin 3 → ℚ := ![(54435/262144:ℚ), (-77607/524288:ℚ), (-15443671/16777216:ℚ)]

private def mixed_10010111000 : ℚ := (10727/16384:ℚ)

private def form_10010111000 : CornerBilinear := cornerBilinearOf 2 shift_10010111000 mixed_10010111000

private theorem check_10010111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010111000) (cross:=mixed_10010111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010111000) (ps:=profiles) box_10010111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt47 pt41 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw55,pw213,pw31] (by decide +kernel) (gx:=gap27Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_10010111001 : RayRectangle := box_1001011100.half true true

private def box_100101110010 : RayRectangle := box_10010111001.half false false

private def pw235 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (32648473/33554432:ℚ) (9575457266032,9575457266038) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (2239769/33554432:ℚ) (137025887167,137025887174) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (6148839/33554432:ℚ) (679127247152,679127247168) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (30551321/33554432:ℚ) (8619071594376,8619071594387) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw235,pw169,![pw236,pw237,pw238,pw239]⟩

private def pw240 := cornerPower qLo qHi (8302737/8388608:ℚ) (9838239857314,9838239857318) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (438417/8388608:ℚ) (92980329623,92980329629) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (1396591/8388608:ℚ) (583331527625,583331527639) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7516305/8388608:ℚ) (8402727158450,8402727158462) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw235,pw47,![pw240,pw241,pw242,pw243]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (5/32:ℚ) pw55.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap35Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw79.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100101110010 : Fin 3 → ℚ := ![(128615/524288:ℚ), (-116857/524288:ℚ), (-15580317/16777216:ℚ)]

private def mixed_100101110010 : ℚ := (7867/8192:ℚ)

private def form_100101110010 : CornerBilinear := cornerBilinearOf 2 shift_100101110010 mixed_100101110010

private theorem check_100101110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101110010) (cross:=mixed_100101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101110010) (ps:=profiles) box_100101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt33 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw95,pw168,pw182] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_100101110011 : RayRectangle := box_10010111001.half false true

private theorem check_100101110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110011 :=
  adaptiveCornerCheck_omitted (r:=box_100101110011) (main:=2) ![⟨(613537095697,613537095711),
    (3376097236044,3376097236114),
    (3756064194031,3756064194101)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111001 :=
  adaptiveCornerCheck_split box_10010111001 false check_100101110010 check_100101110011

private theorem check_1001011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011100 :=
  adaptiveCornerCheck_split box_1001011100 true check_10010111000 check_10010111001

private def box_1001011101 : RayRectangle := box_100101110.half false true

private theorem check_1001011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011101 :=
  adaptiveCornerCheck_omitted (r:=box_1001011101) (main:=2) ![⟨(899171284973,899171284991),
    (3756064194031,3756064194101),
    (4444444444440,4444444444509)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101110 :=
  adaptiveCornerCheck_split box_100101110 false check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half true true

private theorem check_100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101111 :=
  adaptiveCornerCheck_omitted (r:=box_100101111) (main:=2) ![⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010111 :=
  adaptiveCornerCheck_split box_10010111 true check_100101110 check_100101111

private theorem check_1001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def box_1001100 : RayRectangle := box_100110.half false false

private def box_10011000 : RayRectangle := box_1001100.half true false

private def pw244 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (7295503/8388608:ℚ) (8014867329126,8014867329141) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (2052623/8388608:ℚ) (1073951087331,1073951087350) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (3190257/8388608:ℚ) (2160383939534,2160383939560) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (8344079/8388608:ℚ) (9915996624005,9915996624009) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw10,pw244,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (14749617/16777216:ℚ) (8153396087888,8153396087902) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (6361009/16777216:ℚ) (2149925868741,2149925868766) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (8319055/16777216:ℚ) (3289634683771,3289634683799) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (16846769/16777216:ℚ) (10065787129814,10065787129818) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw244,pw5,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (15781069/16777216:ℚ) (9075408561903,9075408561912) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (5295309/16777216:ℚ) (1607701690844,1607701690866) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (7287603/16777216:ℚ) (2667038614808,2667038614834) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw244,pw244,![pw253,pw254,pw255,pw253]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw30.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap37Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw50.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw256 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_10011000 : Fin 3 → ℚ := ![(-45479/131072:ℚ), (239469/1048576:ℚ), (-6249593/8388608:ℚ)]

private def mixed_10011000 : ℚ := (-74115/131072:ℚ)

private def form_10011000 : CornerBilinear := cornerBilinearOf 2 shift_10011000 mixed_10011000

private theorem check_10011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011000) (cross:=mixed_10011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011000) (ps:=profiles) box_10011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw256,pw19,pw66] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_10011001 : RayRectangle := box_1001100.half true true

private def box_100110010 : RayRectangle := box_10011001.half false false

private def pw257 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (30554745/33554432:ℚ) (8620602672946,8620602672958) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (9583225/33554432:ℚ) (1372153983843,1372153983864) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (13485447/33554432:ℚ) (2357967644078,2357967644104) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (32651897/33554432:ℚ) (9577048971533,9577048971539) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw257,pw244,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (32470573/33554432:ℚ) (9492891812612,9492891812618) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7304749/33554432:ℚ) (892330317194,892330317211) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (11569619/33554432:ℚ) (1849543153080,1849543153104) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (30373421/33554432:ℚ) (8539659883571,8539659883583) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw257,pw10,![pw262,pw263,pw264,pw265]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) pw30.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110010 : Fin 3 → ℚ := ![(208775/262144:ℚ), (-1750771/2097152:ℚ), (-18457633/16777216:ℚ)]

private def mixed_100110010 : ℚ := (386419/131072:ℚ)

private def form_100110010 : CornerBilinear := cornerBilinearOf 2 shift_100110010 mixed_100110010

private theorem check_100110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110010) (cross:=mixed_100110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110010) (ps:=profiles) box_100110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt9 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw205,pw256,pw96] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_100110011 : RayRectangle := box_10011001.half false true

private def box_1001100110 : RayRectangle := box_100110011.half true false

private def pw266 := cornerPower qLo qHi (15752435/16777216:ℚ) (9049323000816,9049323000825) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4218099/16777216:ℚ) (1121118522397,1121118522416) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (6267661/16777216:ℚ) (2100135013570,2100135013595) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw257,pw257,![pw266,pw267,pw268,pw266]⟩

private def pw269 := cornerPower qLo qHi (32505513/33554432:ℚ) (9509087042324,9509087042330) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (9436841/33554432:ℚ) (1339082399564,1339082399586) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (13631831/33554432:ℚ) (2398664390106,2398664390132) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (30408361/33554432:ℚ) (8555235126500,8555235126512) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw244,pw257,![pw269,pw270,pw271,pw272]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) pw205.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap41Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw205.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100110 : Fin 3 → ℚ := ![(81683/1048576:ℚ), (64701/1048576:ℚ), (-7321907/8388608:ℚ)]

private def mixed_1001100110 : ℚ := (3375/32768:ℚ)

private def form_1001100110 : CornerBilinear := cornerBilinearOf 2 shift_1001100110 mixed_1001100110

private theorem check_1001100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100110) (cross:=mixed_1001100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100110) (ps:=profiles) box_1001100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw56,pw57,pw96] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1001100111 : RayRectangle := box_100110011.half true true

private def pw273 := cornerPower qLo qHi (33462799/33554432:ℚ) (9956751220970,9956751220973) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (8296975/33554432:ℚ) (1091935614605,1091935614624) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12674545/33554432:ℚ) (2137224262355,2137224262380) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (29268495/33554432:ℚ) (8052546988558,8052546988573) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw244,pw10,![pw273,pw274,pw275,pw276]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (-5/16:ℚ) (-1/4:ℚ) pw30.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((-5/16:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1001100111 : Fin 3 → ℚ := ![(45009/524288:ℚ), (10197/262144:ℚ), (-14763379/16777216:ℚ)]

private def mixed_1001100111 : ℚ := (8417/65536:ℚ)

private def form_1001100111 : CornerBilinear := cornerBilinearOf 2 shift_1001100111 mixed_1001100111

private theorem check_1001100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001100111) (cross:=mixed_1001100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001100111) (ps:=profiles) box_1001100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw49,pw57,pw31] (by decide +kernel) (gx:=gap40Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_100110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110011 :=
  adaptiveCornerCheck_split box_100110011 true check_1001100110 check_1001100111

private theorem check_10011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011001 :=
  adaptiveCornerCheck_split box_10011001 false check_100110010 check_100110011

private theorem check_1001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001100 :=
  adaptiveCornerCheck_split box_1001100 true check_10011000 check_10011001

private def box_1001101 : RayRectangle := box_100110.half false true

private def box_10011010 : RayRectangle := box_1001101.half true false

private def box_100110100 : RayRectangle := box_10011010.half false false

private def pw277 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (30730015/33554432:ℚ) (8699110506630,8699110506641) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (13952799/33554432:ℚ) (2488793896373,2488793896399) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (17504481/33554432:ℚ) (3565238292344,3565238292371) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (32827167/33554432:ℚ) (9658656583153,9658656583158) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw277,pw5,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (32572097/33554432:ℚ) (9539977953073,9539977953079) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (11600577/33554432:ℚ) (1857393284518,1857393284542) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (15662399/33554432:ℚ) (2989160325039,2989160325066) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (30474945/33554432:ℚ) (8584945340139,8584945340151) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw277,pw244,![pw282,pw283,pw284,pw285]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw50.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw286 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_100110100 : Fin 3 → ℚ := ![(701083/1048576:ℚ), (-322671/524288:ℚ), (-4722169/4194304:ℚ)]

private def mixed_100110100 : ℚ := (110411/65536:ℚ)

private def form_100110100 : CornerBilinear := cornerBilinearOf 2 shift_100110100 mixed_100110100

private theorem check_100110100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110100) (cross:=mixed_100110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110100) (ps:=profiles) box_100110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw57,pw286,pw81] (by decide +kernel) (gx:=gap43Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel) hx hy)

private def box_100110101 : RayRectangle := box_10011010.half false true

private def box_1001101010 : RayRectangle := box_100110101.half true false

private def pw287 := cornerPower qLo qHi (494467/524288:ℚ) (9113606540324,9113606540333) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (199555/524288:ℚ) (2163199902667,2163199902692) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (259197/524288:ℚ) (3274135558923,3274135558950) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw287,pw288,pw289,pw287]⟩

private def pw290 := cornerPower qLo qHi (32662197/33554432:ℚ) (9581837692944,9581837692949) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (13787829/33554432:ℚ) (2442316195697,2442316195723) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (17669451/33554432:ℚ) (3618640254230,3618640254257) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (30565045/33554432:ℚ) (8625209034223,8625209034235) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw5,pw277,![pw290,pw291,pw292,pw293]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw57.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw57.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw294 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw295 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_1001101010 : Fin 3 → ℚ := ![(56487/1048576:ℚ), (108483/1048576:ℚ), (-1791895/2097152:ℚ)]

private def mixed_1001101010 : ℚ := (865/16384:ℚ)

private def form_1001101010 : CornerBilinear := cornerBilinearOf 2 shift_1001101010 mixed_1001101010

private theorem check_1001101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101010) (cross:=mixed_1001101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101010) (ps:=profiles) box_1001101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt5 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw294,pw295,pw96] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_1001101011 : RayRectangle := box_100110101.half true true

private def box_10011010110 : RayRectangle := box_1001101011.half false false

private def pw296 := cornerPower qLo qHi (15/32:ℚ) (3009222285514,3009222285541) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (8038465/8388608:ℚ) (9346555858180,9346555858188) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (3319873/8388608:ℚ) (2301145790553,2301145790578) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (4282303/8388608:ℚ) (3444856427932,3444856427959) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (7776321/8388608:ℚ) (8868084385473,8868084385483) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw296,pw277,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (33077905/33554432:ℚ) (9775846591292,9775846591296) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (12106385/33554432:ℚ) (1987380281089,1987380281114) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (16205167/33554432:ℚ) (3154998012947,3154998012974) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (29932177/33554432:ℚ) (8343869349337,8343869349350) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw296,pw244,![pw301,pw302,pw303,pw304]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (15/32:ℚ) pw57.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((15/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap47Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-3/8:ℚ) pw50.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10011010110 : Fin 3 → ℚ := ![(3933/65536:ℚ), (92071/1048576:ℚ), (-14452599/16777216:ℚ)]

private def mixed_10011010110 : ℚ := (541/8192:ℚ)

private def form_10011010110 : CornerBilinear := cornerBilinearOf 2 shift_10011010110 mixed_10011010110

private theorem check_10011010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011010110) (cross:=mixed_10011010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011010110) (ps:=profiles) box_10011010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw256,pw286,pw31] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private def box_10011010111 : RayRectangle := box_1001101011.half false true

private def box_100110101110 : RayRectangle := box_10011010111.half true false

private def pw305 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (16307293/16777216:ℚ) (9559709575113,9559709575119) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (6345821/16777216:ℚ) (2141795437903,2141795437928) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (8334243/16777216:ℚ) (3299158807754,3299158807781) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (15258717/16777216:ℚ) (8603924069554,8603924069566) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw296,pw305,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (1035061/1048576:ℚ) (9796487118670,9796487118674) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (412469/1048576:ℚ) (2279079972747,2279079972773) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (537803/1048576:ℚ) (3470546086052,3470546086079) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (936757/1048576:ℚ) (8363338695195,8363338695208) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw5,pw305,![pw310,pw311,pw312,pw313]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (15/32:ℚ) (1/2:ℚ) pw294.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((15/32:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw294 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap49Cap : ℚ := cornerBlendUpper qHi (-7/16:ℚ) (-13/32:ℚ) pw256.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((-7/16:ℚ):ℝ) ((-13/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw256 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_100110101110 : Fin 3 → ℚ := ![(29545/524288:ℚ), (48997/524288:ℚ), (-14405663/16777216:ℚ)]

private def mixed_100110101110 : ℚ := (971/16384:ℚ)

private def form_100110101110 : CornerBilinear := cornerBilinearOf 2 shift_100110101110 mixed_100110101110

private theorem check_100110101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110101110) (cross:=mixed_100110101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110101110) (ps:=profiles) box_100110101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw57,pw286,pw182] (by decide +kernel) (gx:=gap48Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private def box_100110101111 : RayRectangle := box_10011010111.half true true

private theorem check_100110101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101111 :=
  adaptiveCornerCheck_omitted (r:=box_100110101111) (main:=2) ![⟨(3169748692871,3169748692899),
    (6419674209098,6419674209153),
    (6666666666663,6666666666715)⟩,⟨(2254005459782,2254005459808),
    (5904169184603,5904169184663),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010111 :=
  adaptiveCornerCheck_split box_10011010111 true check_100110101110 check_100110101111

private theorem check_1001101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101011 :=
  adaptiveCornerCheck_split box_1001101011 false check_10011010110 check_10011010111

private theorem check_100110101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110101 :=
  adaptiveCornerCheck_split box_100110101 true check_1001101010 check_1001101011

private theorem check_10011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011010 :=
  adaptiveCornerCheck_split box_10011010 false check_100110100 check_100110101

private def box_10011011 : RayRectangle := box_1001101.half true true

private def box_100110110 : RayRectangle := box_10011011.half false false

private def box_1001101100 : RayRectangle := box_100110110.half true false

private def pw314 := cornerPower qLo qHi (4188705/4194304:ℚ) (9978850508683,9978850508686) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (1305121/4194304:ℚ) (1571844379043,1571844379065) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (1840607/4194304:ℚ) (2710570825310,2710570825337) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (3664417/4194304:ℚ) (8072982298066,8072982298081) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw277,pw257,![pw314,pw315,pw316,pw317]⟩

private def shift_1001101100 : Fin 3 → ℚ := ![(73609/1048576:ℚ), (70209/1048576:ℚ), (-7297685/8388608:ℚ)]

private def mixed_1001101100 : ℚ := (729/8192:ℚ)

private def form_1001101100 : CornerBilinear := cornerBilinearOf 2 shift_1001101100 mixed_1001101100

private theorem check_1001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001101100) (cross:=mixed_1001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001101100) (ps:=profiles) box_1001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt57 pt60 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw50,pw294,pw31] (by decide +kernel) (gx:=gap43Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel) hx hy)

private def box_1001101101 : RayRectangle := box_100110110.half true true

private theorem check_1001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101101 :=
  adaptiveCornerCheck_omitted (r:=box_1001101101) (main:=2) ![⟨(2398568731244,2398568731270),
    (5634096291049,5634096291111),
    (6165745954114,6165745954171)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110110 :=
  adaptiveCornerCheck_split box_100110110 true check_1001101100 check_1001101101

private def box_100110111 : RayRectangle := box_10011011.half false true

private def box_1001101110 : RayRectangle := box_100110111.half true false

private theorem check_1001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101110 :=
  adaptiveCornerCheck_omitted (r:=box_1001101110) (main:=2) ![⟨(3009222285514,3009222285541),
    (6165745954114,6165745954171),
    (6666666666663,6666666666715)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1001101111 : RayRectangle := box_100110111.half true true

private theorem check_1001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101111 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1001101111) (main:=2) ![(4365/16384:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (166257/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

private theorem check_100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110111 :=
  adaptiveCornerCheck_split box_100110111 true check_1001101110 check_1001101111

private theorem check_10011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011011 :=
  adaptiveCornerCheck_split box_10011011 false check_100110110 check_100110111

private theorem check_1001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001101 :=
  adaptiveCornerCheck_split box_1001101 true check_10011010 check_10011011

private theorem check_100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_split box_100110 false check_1001100 check_1001101

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def box_10011100 : RayRectangle := box_1001110.half false false

private def box_100111000 : RayRectangle := box_10011100.half true false

private def box_1001110000 : RayRectangle := box_100111000.half false false

private def pw318 := cornerPower qLo qHi (33454337/33554432:ℚ) (9952760831552,9952760831555) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (6191361/33554432:ℚ) (686586020419,686586020435) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (10585855/33554432:ℚ) (1606555843918,1606555843941) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (29260033/33554432:ℚ) (8048857313152,8048857313167) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw257,pw196,![pw318,pw319,pw320,pw321]⟩

private def shift_1001110000 : Fin 3 → ℚ := ![(57047/524288:ℚ), (11/524288:ℚ), (-14956003/16777216:ℚ)]

private def mixed_1001110000 : ℚ := (6479/32768:ℚ)

private def form_1001110000 : CornerBilinear := cornerBilinearOf 2 shift_1001110000 mixed_1001110000

private theorem check_1001110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110000) (cross:=mixed_1001110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110000) (ps:=profiles) box_1001110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt43 pt55 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw213,pw50,pw31] (by decide +kernel) (gx:=gap38Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1001110001 : RayRectangle := box_100111000.half false true

private theorem check_1001110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110001 :=
  adaptiveCornerCheck_omitted (r:=box_1001110001) (main:=2) ![⟨(1840611287094,1840611287117),
    (5064145854069,5064145854135),
    (5634096291049,5634096291111)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111000 :=
  adaptiveCornerCheck_split box_100111000 false check_1001110000 check_1001110001

private def box_100111001 : RayRectangle := box_10011100.half true true

private theorem check_100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111001 :=
  adaptiveCornerCheck_omitted (r:=box_100111001) (main:=2) ![⟨(1582545579396,1582545579418),
    (4444444444440,4444444444509),
    (5634096291049,5634096291111)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011100 :=
  adaptiveCornerCheck_split box_10011100 true check_100111000 check_100111001

private def box_10011101 : RayRectangle := box_1001110.half false true

private theorem check_10011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011101 :=
  adaptiveCornerCheck_omitted (r:=box_10011101) (main:=2) ![⟨(2697513854924,2697513854951),
    (5634096291049,5634096291111),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_split box_1001110 false check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half true true

private theorem check_1001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_omitted (r:=box_1001111) (main:=2) ![⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def box_10100 : RayRectangle := box_1010.half false false

private def box_101000 : RayRectangle := box_10100.half true false

private def pw322 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (6919971/8388608:ℚ) (7370889786532,7370889786550) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (4822819/8388608:ℚ) (4159034750931,4159034750958) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (5662941/8388608:ℚ) (5364503534041,5364503534066) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (9017123/8388608:ℚ) (11213291226307,11213291226318) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw5,pw322,![pw323,pw324,pw325,pw326]⟩

private def pw327 := cornerPower qLo qHi (28841823/33554432:ℚ) (7867284898538,7867284898553) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (29878433/33554432:ℚ) (8320136494723,8320136494736) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (37230431/33554432:ℚ) (11791204186393,11791204186409) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw322,pw1,![pw327,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (32297997/33554432:ℚ) (9413049733371,9413049733377) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (23909389/33554432:ℚ) (5844171856907,5844171856931) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (26422259/33554432:ℚ) (6847194694604,6847194694625) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw322,pw322,![pw330,pw331,pw332,pw330]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw19.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap51Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw333 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw334 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private def shift_101000 : Fin 3 → ℚ := ![(-107227/2097152:ℚ), (528775/4194304:ℚ), (-12663029/16777216:ℚ)]

private def mixed_101000 : ℚ := (69785/1048576:ℚ)

private def form_101000 : CornerBilinear := cornerBilinearOf 2 shift_101000 mixed_101000

private theorem check_101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101000) (cross:=mixed_101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101000) (ps:=profiles) box_101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw48,pw333,pw334] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_101001 : RayRectangle := box_10100.half true true

private def box_1010010 : RayRectangle := box_101001.half false false

private def box_10100100 : RayRectangle := box_1010010.half true false

private def pw335 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1871941/2097152:ℚ) (8352212061707,8352212061720) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1085509/2097152:ℚ) (3521326566557,3521326566584) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (1273787/2097152:ℚ) (4537359200391,4537359200418) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (2134085/2097152:ℚ) (10280562448793,10280562448798) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw5,pw335,![pw336,pw337,pw338,pw339]⟩

private def pw340 := cornerPower qLo qHi (1890033/2097152:ℚ) (8480515773215,8480515773228) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1365745/2097152:ℚ) (5067391112982,5067391113008) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1517839/2097152:ℚ) (5990521151106,5990521151130) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (2152177/2097152:ℚ) (10419041793211,10419041793216) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw335,pw322,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower qLo qHi (16001129/16777216:ℚ) (9276806099942,9276806099950) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (9709673/16777216:ℚ) (4202881730395,4202881730423) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (11261847/16777216:ℚ) (5316510900773,5316510900799) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw335,pw335,![pw344,pw345,pw346,pw344]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw19.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap53Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw21.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100100 : Fin 3 → ℚ := ![(324145/262144:ℚ), (-552947/524288:ℚ), (-6628433/4194304:ℚ)]

private def mixed_10100100 : ℚ := (254721/131072:ℚ)

private def form_10100100 : CornerBilinear := cornerBilinearOf 2 shift_10100100 mixed_10100100

private theorem check_10100100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100100) (cross:=mixed_10100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100100) (ps:=profiles) box_10100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw22,pw32,pw66] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_10100101 : RayRectangle := box_1010010.half true true

private def box_101001010 : RayRectangle := box_10100101.half false false

private def pw347 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (7744111/8388608:ℚ) (8809935874850,8809935874861) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (4598383/8388608:ℚ) (3856474347541,3856474347569) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (5363089/8388608:ℚ) (4921319655160,4921319655186) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (8268399/8388608:ℚ) (9773828246678,9773828246682) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw347,pw335,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (16385271/16777216:ℚ) (9632263427939,9632263427944) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (7996663/16777216:ℚ) (3089878989738,3089878989765) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (9829129/16777216:ℚ) (4285130009016,4285130009043) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (15336695/16777216:ℚ) (8673718027805,8673718027816) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw347,pw5,![pw352,pw353,pw354,pw355]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw19.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw19.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001010 : Fin 3 → ℚ := ![(23169/524288:ℚ), (32673/262144:ℚ), (-1768697/2097152:ℚ)]

private def mixed_101001010 : ℚ := (2315/65536:ℚ)

private def form_101001010 : CornerBilinear := cornerBilinearOf 2 shift_101001010 mixed_101001010

private theorem check_101001010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001010) (cross:=mixed_101001010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001010) (ps:=profiles) box_101001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt5 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw295,pw22,pw81] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private def box_101001011 : RayRectangle := box_10100101.half false true

private def box_1010010110 : RayRectangle := box_101001011.half true false

private def pw356 := cornerPower qLo qHi (31869575/33554432:ℚ) (9215919059479,9215919059487) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (17189511/33554432:ℚ) (3464096626414,3464096626442) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (20559225/33554432:ℚ) (4600553458785,4600553458812) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw347,pw347,![pw356,pw357,pw358,pw356]⟩

private def pw359 := cornerPower qLo qHi (8223375/8388608:ℚ) (9689608565977,9689608565982) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (4553359/8388608:ℚ) (3796798145257,3796798145285) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (5408113/8388608:ℚ) (4986963419483,4986963419509) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (7699087/8388608:ℚ) (8728891194622,8728891194633) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw335,pw347,![pw359,pw360,pw361,pw362]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw295.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap57Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-9/16:ℚ) pw295.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-9/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw363 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw364 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_1010010110 : Fin 3 → ℚ := ![(10413/262144:ℚ), (34611/262144:ℚ), (-7034111/8388608:ℚ)]

private def mixed_1010010110 : ℚ := (1889/65536:ℚ)

private def form_1010010110 : CornerBilinear := cornerBilinearOf 2 shift_1010010110 mixed_1010010110

private theorem check_1010010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010010110) (cross:=mixed_1010010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010010110) (ps:=profiles) box_1010010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw363,pw364,pw96] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_1010010111 : RayRectangle := box_101001011.half true true

private def box_10100101110 : RayRectangle := box_1010010111.half false false

private def pw365 := cornerPower qLo qHi (19/32:ℚ) (4376936354876,4376936354903) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (32381465/33554432:ℚ) (9451635025068,9451635025075) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (17701401/33554432:ℚ) (3629016536408,3629016536436) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (21095911/33554432:ℚ) (4792347048320,4792347048347) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (31332889/33554432:ℚ) (8971152413002,8971152413011) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw365,pw347,![pw366,pw367,pw368,pw369]⟩

private def pw370 := cornerPower qLo qHi (33281249/33554432:ℚ) (9871268091005,9871268091009) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (16504033/33554432:ℚ) (3247717606299,3247717606327) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (20196127/33554432:ℚ) (4472440969660,4472440969688) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (30135521/33554432:ℚ) (8433889722803,8433889722816) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw365,pw5,![pw370,pw371,pw372,pw373]⟩

private def gap58Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (19/32:ℚ) pw295.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((19/32:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw295 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap59Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw19.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100101110 : Fin 3 → ℚ := ![(23045/524288:ℚ), (126315/1048576:ℚ), (-110771/131072:ℚ)]

private def mixed_10100101110 : ℚ := (1183/32768:ℚ)

private def form_10100101110 : CornerBilinear := cornerBilinearOf 2 shift_10100101110 mixed_10100101110

private theorem check_10100101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100101110) (cross:=mixed_10100101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100101110) (ps:=profiles) box_10100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw286,pw22,pw31] (by decide +kernel) (gx:=gap58Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel) hx hy)

private def box_10100101111 : RayRectangle := box_1010010111.half false true

private def box_101001011110 : RayRectangle := box_10100101111.half true false

private def pw374 := cornerPower qLo qHi (17/32:ℚ) (3669518874201,3669518874229) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (32830377/33554432:ℚ) (9660153576136,9660153576142) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (17101737/33554432:ℚ) (3436102829925,3436102829952) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (20646999/33554432:ℚ) (4631722961146,4631722961173) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (30733225/33554432:ℚ) (8700550794714,8700550794725) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw365,pw374,![pw375,pw376,pw377,pw378]⟩

private def pw379 := cornerPower qLo qHi (16670937/16777216:ℚ) (9899783219860,9899783219864) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (8806617/16777216:ℚ) (3600409505317,3600409505345) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (10592039/16777216:ℚ) (4824130808379,4824130808405) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (15098073/16777216:ℚ) (8460797346708,8460797346721) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw335,pw374,![pw379,pw380,pw381,pw382]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (19/32:ℚ) (5/8:ℚ) pw363.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((19/32:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw363 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-17/32:ℚ) pw286.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-17/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001011110 : Fin 3 → ℚ := ![(21937/524288:ℚ), (32577/262144:ℚ), (-3534999/4194304:ℚ)]

private def mixed_101001011110 : ℚ := (269/8192:ℚ)

private def form_101001011110 : CornerBilinear := cornerBilinearOf 2 shift_101001011110 mixed_101001011110

private theorem check_101001011110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001011110) (cross:=mixed_101001011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001011110) (ps:=profiles) box_101001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw295,pw22,pw182] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_101001011111 : RayRectangle := box_10100101111.half true true

private theorem check_101001011111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011111 :=
  adaptiveCornerCheck_omitted (r:=box_101001011111) (main:=2) ![⟨(4560896427484,4560896427511),
    (7371682281898,7371682281942),
    (7596218781107,7596218781148)⟩,⟨(3499936163738,3499936163766),
    (6907329645557,6907329645606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101111 :=
  adaptiveCornerCheck_split box_10100101111 true check_101001011110 check_101001011111

private theorem check_1010010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010111 :=
  adaptiveCornerCheck_split box_1010010111 false check_10100101110 check_10100101111

private theorem check_101001011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001011 :=
  adaptiveCornerCheck_split box_101001011 true check_1010010110 check_1010010111

private theorem check_10100101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100101 :=
  adaptiveCornerCheck_split box_10100101 false check_101001010 check_101001011

private theorem check_1010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010010 :=
  adaptiveCornerCheck_split box_1010010 true check_10100100 check_10100101

private def box_1010011 : RayRectangle := box_101001.half false true

private def box_10100110 : RayRectangle := box_1010011.half true false

private def box_101001100 : RayRectangle := box_10100110.half false false

private def pw383 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (31269195/33554432:ℚ) (8942265113374,8942265113383) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (22880587/33554432:ℚ) (5450647657888,5450647657913) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (25353909/33554432:ℚ) (6413604795607,6413604795629) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (33366347/33554432:ℚ) (9911302758774,9911302758778) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw383,pw322,![pw384,pw385,pw386,pw387]⟩

private def pw388 := cornerPower qLo qHi (33028447/33554432:ℚ) (9752689611397,9752689611402) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (20445535/33554432:ℚ) (4560296490029,4560296490056) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (23594657/33554432:ℚ) (5722711088523,5722711088547) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (30931295/33554432:ℚ) (8789592495502,8789592495513) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw383,pw335,![pw388,pw389,pw390,pw391]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw21.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001100 : Fin 3 → ℚ := ![(34777/1048576:ℚ), (155321/1048576:ℚ), (-6947851/8388608:ℚ)]

private def mixed_101001100 : ℚ := (1239/65536:ℚ)

private def form_101001100 : CornerBilinear := cornerBilinearOf 2 shift_101001100 mixed_101001100

private theorem check_101001100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001100) (cross:=mixed_101001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001100) (ps:=profiles) box_101001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt74 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw364,pw33,pw81] (by decide +kernel) (gx:=gap62Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private def box_101001101 : RayRectangle := box_10100110.half false true

private def box_1010011010 : RayRectangle := box_101001101.half true false

private def pw392 := cornerPower qLo qHi (4018203/4194304:ℚ) (9342761648914,9342761648922) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (2707483/4194304:ℚ) (4996983034852,4996983034878) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (3059685/4194304:ℚ) (6065781818804,6065781818827) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw383,pw383,![pw392,pw393,pw394,pw392]⟩

private def pw395 := cornerPower qLo qHi (33173423/33554432:ℚ) (9820626901034,9820626901038) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (22687663/33554432:ℚ) (5377984781112,5377984781138) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (25546833/33554432:ℚ) (6491127154555,6491127154577) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (31076271/33554432:ℚ) (8854977824104,8854977824114) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw322,pw383,![pw395,pw396,pw397,pw398]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw364.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw364 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw364.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw364 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw399 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw400 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def shift_1010011010 : Fin 3 → ℚ := ![(15905/524288:ℚ), (80557/524288:ℚ), (-13824701/16777216:ℚ)]

private def mixed_1010011010 : ℚ := (1003/65536:ℚ)

private def form_1010011010 : CornerBilinear := cornerBilinearOf 2 shift_1010011010 mixed_1010011010

private theorem check_1010011010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011010) (cross:=mixed_1010011010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011010) (ps:=profiles) box_1010011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt85 pt71 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw399,pw400,pw96] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private def box_1010011011 : RayRectangle := box_101001101.half true true

private def box_10100110110 : RayRectangle := box_1010011011.half false false

private def box_101001101100 : RayRectangle := box_10100110110.half true false

private def pw401 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (32586219/33554432:ℚ) (9546534450812,9546534450818) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (21051883/33554432:ℚ) (4776504221822,4776504221849) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (24036885/33554432:ℚ) (5893642365117,5893642365141) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (31537643/33554432:ℚ) (9064247703364,9064247703373) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw383,pw401,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (16329749/16777216:ℚ) (9580582776542,9580582776548) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (11086869/16777216:ℚ) (5186183073267,5186183073293) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (12506091/16777216:ℚ) (6277134887654,6277134887676) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (15805461/16777216:ℚ) (9097651513477,9097651513486) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw406,pw383,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (33099785/33554432:ℚ) (9786097602238,9786097602243) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (21565449/33554432:ℚ) (4962503788910,4962503788936) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (24571895/33554432:ℚ) (6102907077465,6102907077488) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (31002633/33554432:ℚ) (8821744149869,8821744149880) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw406,pw401,![pw411,pw412,pw413,pw414]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw364.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw364 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw22.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101100 : Fin 3 → ℚ := ![(8595/262144:ℚ), (76917/524288:ℚ), (-6952671/8388608:ℚ)]

private def mixed_101001101100 : ℚ := (77/4096:ℚ)

private def form_101001101100 : CornerBilinear := cornerBilinearOf 2 shift_101001101100 mixed_101001101100

private theorem check_101001101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101100) (cross:=mixed_101001101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101100) (ps:=profiles) box_101001101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw364,pw32,pw31] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_101001101101 : RayRectangle := box_10100110110.half true true

private def pw415 := cornerPower qLo qHi (8385417/8388608:ℚ) (9993971523516,9993971523519) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (5239689/8388608:ℚ) (4743057681336,4743057681363) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (6032503/8388608:ℚ) (5929874321554,5929874321578) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (7598985/8388608:ℚ) (8549697003473,8549697003485) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw406,pw335,![pw415,pw416,pw417,pw418]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw21.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001101101 : Fin 3 → ℚ := ![(17967/524288:ℚ), (37235/262144:ℚ), (-13956729/16777216:ℚ)]

private def mixed_101001101101 : ℚ := (345/16384:ℚ)

private def form_101001101101 : CornerBilinear := cornerBilinearOf 2 shift_101001101101 mixed_101001101101

private theorem check_101001101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001101101) (cross:=mixed_101001101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001101101) (ps:=profiles) box_101001101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt84 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw22,pw32,pw31] (by decide +kernel) (gx:=gap65Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private theorem check_10100110110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110110 :=
  adaptiveCornerCheck_split box_10100110110 true check_101001101100 check_101001101101

private def box_10100110111 : RayRectangle := box_1010011011.half false true

private def box_101001101110 : RayRectangle := box_10100110111.half true false

private def box_1010011011100 : RayRectangle := box_101001101110.half false false

private def pw419 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (16458227/16777216:ℚ) (9700327760147,9700327760152) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (11215347/16777216:ℚ) (5281760170398,5281760170424) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (12639757/16777216:ℚ) (6383802688074,6383802688096) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (15671795/16777216:ℚ) (8976009037519,8976009037528) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw419,pw383,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (2084787/2097152:ℚ) (9906710448677,9906710448680) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (1363891/2097152:ℚ) (5056492505111,5056492505137) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (1552461/2097152:ℚ) (6208537374143,6208537374166) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1920947/2097152:ℚ) (8701415458523,8701415458534) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw419,pw401,![pw424,pw425,pw426,pw427]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (47/64:ℚ) pw399.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((47/64:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010011011100 : Fin 3 → ℚ := ![(4233/131072:ℚ), (77147/524288:ℚ), (-868713/1048576:ℚ)]

private def mixed_1010011011100 : ℚ := (149/8192:ℚ)

private def form_1010011011100 : CornerBilinear := cornerBilinearOf 2 shift_1010011011100 mixed_1010011011100

private theorem check_1010011011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010011011100) (cross:=mixed_1010011011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010011011100) (ps:=profiles) box_1010011011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw364,pw33,pw31] (by decide +kernel) (gx:=gap68Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private def box_1010011011101 : RayRectangle := box_101001101110.half false true

private theorem check_1010011011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011011101) (main:=2) ![⟨(6234031151745,6234031151768),
    (8347703019937,8347703019968),
    (8451144436577,8451144436606)⟩,⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001101110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101110 :=
  adaptiveCornerCheck_split box_101001101110 false check_1010011011100 check_1010011011101

private def box_101001101111 : RayRectangle := box_10100110111.half true true

private theorem check_101001101111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101111 :=
  adaptiveCornerCheck_omitted (r:=box_101001101111) (main:=2) ![⟨(6130344405266,6130344405289),
    (8243344026051,8243344026083),
    (8451144436577,8451144436606)⟩,⟨(4937128221282,4937128221309),
    (7816141442623,7816141442661),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100110111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110111 :=
  adaptiveCornerCheck_split box_10100110111 true check_101001101110 check_101001101111

private theorem check_1010011011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011011 :=
  adaptiveCornerCheck_split box_1010011011 false check_10100110110 check_10100110111

private theorem check_101001101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001101 :=
  adaptiveCornerCheck_split box_101001101 true check_1010011010 check_1010011011

private theorem check_10100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100110 :=
  adaptiveCornerCheck_split box_10100110 false check_101001100 check_101001101

private def box_10100111 : RayRectangle := box_1010011.half true true

private def box_101001110 : RayRectangle := box_10100111.half false false

private def box_1010011100 : RayRectangle := box_101001110.half true false

private def box_10100111000 : RayRectangle := box_1010011100.half false false

private def pw428 := cornerPower qLo qHi (32515309/33554432:ℚ) (9513629468138,9513629468144) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (19932397/33554432:ℚ) (4380228398854,4380228398881) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (23059219/33554432:ℚ) (5518247968224,5518247968249) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (31466733/33554432:ℚ) (9031966982467,9031966982476) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw401,pw335,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (8351417/8388608:ℚ) (9929821662248,9929821662251) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (4681401/8388608:ℚ) (3967406670878,3967406670906) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (5542215/8388608:ℚ) (5184374892799,5184374892825) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (7564985/8388608:ℚ) (8489145632105,8489145632117) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw401,pw347,![pw432,pw433,pw434,pw435]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (21/32:ℚ) pw21.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((21/32:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw21 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10100111000 : Fin 3 → ℚ := ![(20067/524288:ℚ), (69837/524288:ℚ), (-7026521/8388608:ℚ)]

private def mixed_10100111000 : ℚ := (883/32768:ℚ)

private def form_10100111000 : CornerBilinear := cornerBilinearOf 2 shift_10100111000 mixed_10100111000

private theorem check_10100111000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100111000) (cross:=mixed_10100111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100111000) (ps:=profiles) box_10100111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt78 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw21,pw364,pw31] (by decide +kernel) (gx:=gap69Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel) hx hy)

private def box_10100111001 : RayRectangle := box_1010011100.half false true

private def box_101001110010 : RayRectangle := box_10100111001.half true false

private def pw436 := cornerPower qLo qHi (16479805/16777216:ℚ) (9720492843232,9720492843237) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (9664061/16777216:ℚ) (4171632223282,4171632223309) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (11307459/16777216:ℚ) (5350679648417,5350679648442) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (15431229/16777216:ℚ) (8758609122330,8758609122341) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw401,pw365,![pw436,pw437,pw438,pw439]⟩

private def pw440 := cornerPower qLo qHi (8368087/8388608:ℚ) (9961254911295,9961254911298) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (4960215/8388608:ℚ) (4348388711568,4348388711595) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (5787689/8388608:ℚ) (5553007662860,5553007662885) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (7581655/8388608:ℚ) (8518813766198,8518813766210) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw383,pw365,![pw440,pw441,pw442,pw443]⟩

private def gap70Cap : ℚ := cornerBlendUpper qHi (21/32:ℚ) (11/16:ℚ) pw22.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((21/32:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-19/32:ℚ) pw363.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-19/32:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw363 (B:=(19/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101001110010 : Fin 3 → ℚ := ![(9575/262144:ℚ), (71587/524288:ℚ), (-14016215/16777216:ℚ)]

private def mixed_101001110010 : ℚ := (25/1024:ℚ)

private def form_101001110010 : CornerBilinear := cornerBilinearOf 2 shift_101001110010 mixed_101001110010

private theorem check_101001110010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101001110010) (cross:=mixed_101001110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101001110010) (ps:=profiles) box_101001110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt95 pt84 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw21,pw399,pw31] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private def box_101001110011 : RayRectangle := box_10100111001.half true true

private theorem check_101001110011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110011 :=
  adaptiveCornerCheck_omitted (r:=box_101001110011) (main:=2) ![⟨(5324253436601,5324253436627),
    (7816141442623,7816141442661),
    (8031758343689,8031758343724)⟩,⟨(4195786660534,4195786660562),
    (7371682281898,7371682281942),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111001 :=
  adaptiveCornerCheck_split box_10100111001 true check_101001110010 check_101001110011

private theorem check_1010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011100 :=
  adaptiveCornerCheck_split box_1010011100 false check_10100111000 check_10100111001

private def box_1010011101 : RayRectangle := box_101001110.half true true

private theorem check_1010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011101 :=
  adaptiveCornerCheck_omitted (r:=box_1010011101) (main:=2) ![⟨(5129342821721,5129342821747),
    (7596218781107,7596218781148),
    (8031758343689,8031758343724)⟩,⟨(3669518874201,3669518874229),
    (7142184228789,7142184228836),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001110 :=
  adaptiveCornerCheck_split box_101001110 true check_1010011100 check_1010011101

private def box_101001111 : RayRectangle := box_10100111.half false true

private theorem check_101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001111 :=
  adaptiveCornerCheck_omitted (r:=box_101001111) (main:=2) ![⟨(5924903518724,5924903518747),
    (8031758343689,8031758343724),
    (8451144436577,8451144436606)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100111 :=
  adaptiveCornerCheck_split box_10100111 false check_101001110 check_101001111

private theorem check_1010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010011 :=
  adaptiveCornerCheck_split box_1010011 true check_10100110 check_10100111

private theorem check_101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101001 :=
  adaptiveCornerCheck_split box_101001 false check_1010010 check_1010011

private theorem check_10100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_split box_10100 true check_101000 check_101001

private def box_10101 : RayRectangle := box_1010.half false true

private def box_101010 : RayRectangle := box_10101.half true false

private def box_1010100 : RayRectangle := box_101010.half false false

private def box_10101000 : RayRectangle := box_1010100.half true false

private def pw444 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (3820573/4194304:ℚ) (8625002846601,8625002846612) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3296285/4194304:ℚ) (6825857387008,6825857387028) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (3519459/4194304:ℚ) (7572708258484,7572708258501) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (4344861/4194304:ℚ) (10574875376410,10574875376417) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw322,pw444,![pw445,pw446,pw447,pw448]⟩

private def pw449 := cornerPower qLo qHi (15457059/16777216:ℚ) (8781857387279,8781857387289) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (16000221/16777216:ℚ) (9275971755294,9275971755302) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (17554211/16777216:ℚ) (10743916161165,10743916161173) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw444,pw1,![pw449,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (4078101/4194304:ℚ) (9564458852156,9564458852162) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (3553813/4194304:ℚ) (7690200199781,7690200199797) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (3786219/4194304:ℚ) (8502405253786,8502405253799) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw444,pw444,![pw452,pw453,pw454,pw452]⟩

private def gap72Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw32.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap73Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw48.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw455 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_10101000 : Fin 3 → ℚ := ![(121425/2097152:ℚ), (301965/2097152:ℚ), (-13992333/16777216:ℚ)]

private def mixed_10101000 : ℚ := (12071/262144:ℚ)

private def form_10101000 : CornerBilinear := cornerBilinearOf 2 shift_10101000 mixed_10101000

private theorem check_10101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101000) (cross:=mixed_10101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101000) (ps:=profiles) box_10101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw182,pw31,pw455] (by decide +kernel) (gx:=gap72Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel) hx hy)

private def box_10101001 : RayRectangle := box_1010100.half true true

private def box_101010010 : RayRectangle := box_10101001.half false false

private def pw456 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (31594683/33554432:ℚ) (9090245147914,9090245147922) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (27400379/33554432:ℚ) (7253270680404,7253270680422) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (29222725/33554432:ℚ) (8032597394929,8032597394944) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (33691835/33554432:ℚ) (10064980770988,10064980770991) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw456,pw444,![pw457,pw458,pw459,pw460]⟩

private def pw461 := cornerPower qLo qHi (33326919/33554432:ℚ) (9892746275679,9892746275682) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (24938311/33554432:ℚ) (6247776825526,6247776825548) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (27490489/33554432:ℚ) (7291113774596,7291113774614) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (31229767/33554432:ℚ) (8924400469775,8924400469785) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw456,pw322,![pw461,pw462,pw463,pw464]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw32.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw32.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw465 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_101010010 : Fin 3 → ℚ := ![(6679/262144:ℚ), (349615/2097152:ℚ), (-13658939/16777216:ℚ)]

private def mixed_101010010 : ℚ := (1177/131072:ℚ)

private def form_101010010 : CornerBilinear := cornerBilinearOf 2 shift_101010010 mixed_101010010

private theorem check_101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010010) (cross:=mixed_101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010010) (ps:=profiles) box_101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt71 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw20,pw48,pw465] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel) hx hy)

private def box_101010011 : RayRectangle := box_10101001.half false true

private def box_1010100110 : RayRectangle := box_101010011.half true false

private def pw466 := cornerPower qLo qHi (32458071/33554432:ℚ) (9487099417846,9487099417852) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (26166615/33554432:ℚ) (6742490292628,6742490292649) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (28359337/33554432:ℚ) (7659711946198,7659711946214) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw456,pw456,![pw466,pw467,pw468,pw466]⟩

private def pw469 := cornerPower qLo qHi (8371937/8388608:ℚ) (9968519750753,9968519750756) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (6799073/8388608:ℚ) (7167830230276,7167830230295) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (7356703/8388608:ℚ) (8121692731566,8121692731581) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (7847649/8388608:ℚ) (8997354090956,8997354090966) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw444,pw456,![pw469,pw470,pw471,pw472]⟩

private def gap76Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw400.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw400 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap77Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw400.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw400 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010100110 : Fin 3 → ℚ := ![(24723/1048576:ℚ), (44841/262144:ℚ), (-6797405/8388608:ℚ)]

private def mixed_1010100110 : ℚ := (7/1024:ℚ)

private def form_1010100110 : CornerBilinear := cornerBilinearOf 2 shift_1010100110 mixed_1010100110

private theorem check_1010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010100110) (cross:=mixed_1010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010100110) (ps:=profiles) box_1010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt102 pt99 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw48,pw333,pw81] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel) hx hy)

private def box_1010100111 : RayRectangle := box_101010011.half true true

private def box_10101001110 : RayRectangle := box_1010100111.half false false

private def box_101010011100 : RayRectangle := box_10101001110.half true false

private def pw473 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (32891801/33554432:ℚ) (9688815330817,9688815330823) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (25551769/33554432:ℚ) (6493115087501,6493115087523) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (27925607/33554432:ℚ) (7474868690838,7474868690856) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (31843225/33554432:ℚ) (9203844899031,9203844899040) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw456,pw473,![pw474,pw475,pw476,pw477]⟩

private def pw478 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (16486451/16777216:ℚ) (9726706779074,9726706779079) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (13340723/16777216:ℚ) (6953956889882,6953956889902) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (14446541/16777216:ℚ) (7889457514154,7889457514170) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (15962163/16777216:ℚ) (9241025869847,9241025869855) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw478,pw456,![pw479,pw480,pw481,pw482]⟩

private def pw483 := cornerPower qLo qHi (33406481/33554432:ℚ) (9930204693241,9930204693244) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (26066449/33554432:ℚ) (6701627755097,6701627755118) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (28459503/33554432:ℚ) (7702636311823,7702636311840) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (31309329/33554432:ℚ) (8960463180088,8960463180098) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw478,pw473,![pw483,pw484,pw485,pw486]⟩

private def gap78Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw400.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw400 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap79Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw33.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw33 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010011100 : Fin 3 → ℚ := ![(13383/524288:ℚ), (10829/65536:ℚ), (-13674305/16777216:ℚ)]

private def mixed_101010011100 : ℚ := (151/16384:ℚ)

private def form_101010011100 : CornerBilinear := cornerBilinearOf 2 shift_101010011100 mixed_101010011100

private theorem check_101010011100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010011100) (cross:=mixed_101010011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010011100) (ps:=profiles) box_101010011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw400,pw48,pw31] (by decide +kernel) (gx:=gap78Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel) hx hy)

private def box_101010011101 : RayRectangle := box_10101001110.half true true

private theorem check_101010011101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011101 :=
  adaptiveCornerCheck_omitted (r:=box_101010011101) (main:=2) ![⟨(7416262031325,7416262031343),
    (8856253776909,8856253776931),
    (9053944576526,9053944576545)⟩,⟨(6548922897766,6548922897788),
    (8655380965571,8655380965596),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001110 :=
  adaptiveCornerCheck_split box_10101001110 true check_101010011100 check_101010011101

private def box_10101001111 : RayRectangle := box_1010100111.half false true

private theorem check_10101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001111 :=
  adaptiveCornerCheck_omitted (r:=box_10101001111) (main:=2) ![⟨(7864698390614,7864698390629),
    (9053944576526,9053944576545),
    (9248618931175,9248618931191)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100111 :=
  adaptiveCornerCheck_split box_1010100111 false check_10101001110 check_10101001111

private theorem check_101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010011 :=
  adaptiveCornerCheck_split box_101010011 true check_1010100110 check_1010100111

private theorem check_10101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101001 :=
  adaptiveCornerCheck_split box_10101001 false check_101010010 check_101010011

private theorem check_1010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010100 :=
  adaptiveCornerCheck_split box_1010100 true check_10101000 check_10101001

private def box_1010101 : RayRectangle := box_101010.half false true

private def box_10101010 : RayRectangle := box_1010101.half true false

private def box_101010100 : RayRectangle := box_10101010.half false false

private def box_1010101000 : RayRectangle := box_101010100.half true false

private def pw487 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (496359/524288:ℚ) (9168938823497,9168938823506) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (463591/524288:ℚ) (8228253311060,8228253311073) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (486681/524288:ℚ) (8887206137260,8887206137270) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (529127/524288:ℚ) (10146681049059,10146681049063) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw444,pw487,![pw488,pw489,pw490,pw491]⟩

private def pw492 := cornerPower qLo qHi (7986147/8388608:ℚ) (9250323673207,9250323673215) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (8266781/8388608:ℚ) (9770797037354,9770797037358) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (8510435/8388608:ℚ) (10231158467054,10231158467058) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw487,pw1,![pw492,pw492,pw493,pw494]⟩

private def pw495 := cornerPower qLo qHi (32797367/33554432:ℚ) (9644763352796,9644763352801) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (30700215/33554432:ℚ) (8685743809170,8685743809181) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (32214345/33554432:ℚ) (9374437862006,9374437862013) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw487,pw487,![pw495,pw496,pw497,pw495]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw48.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-15/16:ℚ) pw182.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101000 : Fin 3 → ℚ := ![(9685/524288:ℚ), (48653/262144:ℚ), (-6686873/8388608:ℚ)]

private def mixed_1010101000 : ℚ := (79/65536:ℚ)

private def form_1010101000 : CornerBilinear := cornerBilinearOf 2 shift_1010101000 mixed_1010101000

private theorem check_1010101000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101000) (cross:=mixed_1010101000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101000) (ps:=profiles) box_1010101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw31,pw96,pw465] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_1010101001 : RayRectangle := box_101010100.half true true

private def box_10101010010 : RayRectangle := box_1010101001.half false false

private def pw498 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (32282171/33554432:ℚ) (9405740317591,9405740317598) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (30185019/33554432:ℚ) (8455856401427,8455856401440) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (31680965/33554432:ℚ) (9129622581373,9129622581381) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (33330747/33554432:ℚ) (9894547331672,9894547331676) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw498,pw487,![pw499,pw500,pw501,pw502]⟩

private def pw503 := cornerPower qLo qHi (16569939/16777216:ℚ) (9804891883530,9804891883534) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (14472787/16777216:ℚ) (7912187336184,7912187336199) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (15411629/16777216:ℚ) (8740983344363,8740983344374) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (16045651/16777216:ℚ) (9317750514191,9317750514199) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw498,pw444,![pw503,pw504,pw505,pw506]⟩

private def gap82Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw48.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap83Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw48.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010010 : Fin 3 → ℚ := ![(1371/65536:ℚ), (46811/262144:ℚ), (-1685535/2097152:ℚ)]

private def mixed_10101010010 : ℚ := (125/32768:ℚ)

private def form_10101010010 : CornerBilinear := cornerBilinearOf 2 shift_10101010010 mixed_10101010010

private theorem check_10101010010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010010) (cross:=mixed_10101010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010010) (ps:=profiles) box_10101010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt99 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw333,pw31,pw81] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel) hx hy)

private def box_10101010011 : RayRectangle := box_1010101001.half false true

private def box_101010100110 : RayRectangle := box_10101010011.half true false

private def pw507 := cornerPower qLo qHi (16355203/16777216:ℚ) (9604262976147,9604262976153) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (14782339/16777216:ℚ) (8182083954425,8182083954439) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (15626365/16777216:ℚ) (8934803295026,8934803295036) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw498,pw498,![pw507,pw508,pw509,pw507]⟩

private def pw510 := cornerPower qLo qHi (2076597/2097152:ℚ) (9845097625477,9845097625481) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (1879989/2097152:ℚ) (8409197219577,8409197219590) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1986635/2097152:ℚ) (9177716469320,9177716469328) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (2011061/2097152:ℚ) (9357208111043,9357208111050) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw487,pw498,![pw510,pw511,pw512,pw513]⟩

private def gap84Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw333.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap85Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-29/32:ℚ) pw333.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010100110 : Fin 3 → ℚ := ![(331/16384:ℚ), (94603/524288:ℚ), (-13454821/16777216:ℚ)]

private def mixed_101010100110 : ℚ := (25/8192:ℚ)

private def form_101010100110 : CornerBilinear := cornerBilinearOf 2 shift_101010100110 mixed_101010100110

private theorem check_101010100110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010100110) (cross:=mixed_101010100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010100110) (ps:=profiles) box_101010100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt112 pt109 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw182,pw31,pw96] (by decide +kernel) (gx:=gap84Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_101010100111 : RayRectangle := box_10101010011.half true true

private def box_1010101001110 : RayRectangle := box_101010100111.half false false

private def pw514 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (16483989/16777216:ℚ) (9724404665646,9724404665651) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (14911125/16777216:ℚ) (8295353283913,8295353283926) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (15759723/16777216:ℚ) (9055959736317,9055959736326) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (16221845/16777216:ℚ) (9480438063486,9480438063492) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw514,pw498,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (4174677/4194304:ℚ) (9925934182684,9925934182687) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (3650389/4194304:ℚ) (8024054343118,8024054343133) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (3886251/4194304:ℚ) (8861182592995,8861182593006) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (3978069/4194304:ℚ) (9195292049426,9195292049434) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw514,pw444,![pw519,pw520,pw521,pw522]⟩

private def gap86Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw333.cert.values.hi

private theorem gap86 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentBlendGap_rational_separated pw333 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap87Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw48.cert.values.hi

private theorem gap87 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101001110 : Fin 3 → ℚ := ![(2779/131072:ℚ), (23211/131072:ℚ), (-6752945/8388608:ℚ)]

private def mixed_1010101001110 : ℚ := (17/4096:ℚ)

private def form_1010101001110 : CornerBilinear := cornerBilinearOf 2 shift_1010101001110 mixed_1010101001110

private theorem check_1010101001110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101001110) (cross:=mixed_1010101001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101001110) (ps:=profiles) box_1010101001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt111 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw333,pw31,pw96] (by decide +kernel) (gx:=gap86Cap) (gy:=gap87Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap87) hp (by decide +kernel) hx hy)

private def box_1010101001111 : RayRectangle := box_101010100111.half false true

private theorem check_1010101001111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001111 :=
  adaptiveCornerCheck_omitted (r:=box_1010101001111) (main:=2) ![⟨(8908720203670,8908720203680),
    (9535302314482,9535302314493),
    (9629511313651,9629511313660)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010100111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100111 :=
  adaptiveCornerCheck_split box_101010100111 false check_1010101001110 check_1010101001111

private theorem check_10101010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010011 :=
  adaptiveCornerCheck_split box_10101010011 true check_101010100110 check_101010100111

private theorem check_1010101001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101001 :=
  adaptiveCornerCheck_split box_1010101001 false check_10101010010 check_10101010011

private theorem check_101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010100 :=
  adaptiveCornerCheck_split box_101010100 true check_1010101000 check_1010101001

private def box_101010101 : RayRectangle := box_10101010.half false true

private def box_1010101010 : RayRectangle := box_101010101.half true false

private def box_10101010100 : RayRectangle := box_1010101010.half false false

private def pw523 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (2028739/2097152:ℚ) (9487911534681,9487911534688) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (2100029/2097152:ℚ) (10021752197324,10021752197327) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (2094275/2097152:ℚ) (9978265251529,9978265251533) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw523,pw1,![pw524,pw524,pw525,pw526]⟩

private def pw527 := cornerPower qLo qHi (8328141/8388608:ℚ) (9885993393485,9885993393489) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (7803853/8388608:ℚ) (8917899560578,8917899560588) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (8186931/8388608:ℚ) (9621635396481,9621635396487) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (8065997/8388608:ℚ) (9397344882208,9397344882215) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw523,pw487,![pw527,pw528,pw529,pw530]⟩

private def gap88Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw182.cert.values.hi

private theorem gap88 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010100 : Fin 3 → ℚ := ![(2419/131072:ℚ), (194627/1048576:ℚ), (-3343369/4194304:ℚ)]

private def mixed_10101010100 : ℚ := (39/32768:ℚ)

private def form_10101010100 : CornerBilinear := cornerBilinearOf 2 shift_10101010100 mixed_10101010100

private theorem check_10101010100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010100) (cross:=mixed_10101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010100) (ps:=profiles) box_10101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt109 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw31,pw81,pw81] (by decide +kernel) (gx:=gap88Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel) hx hy)

private def box_10101010101 : RayRectangle := box_1010101010.half false true

private def box_101010101010 : RayRectangle := box_10101010101.half true false

private def pw531 := cornerPower qLo qHi (16442805/16777216:ℚ) (9685925057525,9685925057530) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (15918517/16777216:ℚ) (9201008891733,9201008891742) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (16587339/16777216:ℚ) (9821215766992,9821215766996) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw523,pw523,![pw531,pw532,pw533,pw531]⟩

private def pw534 := cornerPower qLo qHi (32975059/33554432:ℚ) (9727715302750,9727715302755) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (34133805/33554432:ℚ) (10275048901153,10275048901158) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw1,pw1,![pw534,pw534,pw535,pw534]⟩

private def pw536 := cornerPower qLo qHi (8350209/8388608:ℚ) (9927545260915,9927545260919) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (8088065/8388608:ℚ) (9438127615773,9438127615780) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (8427007/8388608:ℚ) (10072649009865,10072649009868) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw1,pw523,![pw536,pw537,pw538,pw537]⟩

private def gap89Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap89 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap90Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw31.cert.values.hi

private theorem gap90 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101010101010 : Fin 3 → ℚ := ![(9341/524288:ℚ), (98223/524288:ℚ), (-13344403/16777216:ℚ)]

private def mixed_101010101010 : ℚ := (9/16384:ℚ)

private def form_101010101010 : CornerBilinear := cornerBilinearOf 2 shift_101010101010 mixed_101010101010

private theorem check_101010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101010101010) (cross:=mixed_101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101010101010) (ps:=profiles) box_101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt118 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw96,pw81,pw96] (by decide +kernel) (gx:=gap89Cap) (gy:=gap90Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel) hx hy)

private def box_101010101011 : RayRectangle := box_10101010101.half true true

private def box_1010101010110 : RayRectangle := box_101010101011.half false false

private def box_10101010101100 : RayRectangle := box_1010101010110.half true false

private def pw539 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (8274735/8388608:ℚ) (9785701637213,9785701637217) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (7881519/8388608:ℚ) (9058979098036,9058979098045) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (8240337/8388608:ℚ) (9721305265245,9721305265250) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (8143663/8388608:ℚ) (9541164053634,9541164053640) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw523,pw539,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (33143223/33554432:ℚ) (9806460511080,9806460511084) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (32094647/33554432:ℚ) (9319289916359,9319289916366) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (33441353/33554432:ℚ) (9946639169728,9946639169731) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (32618935/33554432:ℚ) (9561730071903,9561730071909) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw544,pw523,![pw545,pw546,pw547,pw548]⟩

private def pw549 := cornerPower qLo qHi (33356547/33554432:ℚ) (9906689266083,9906689266087) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (31783683/33554432:ℚ) (9176582942838,9176582942846) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (33228029/33554432:ℚ) (9846260953768,9846260953772) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (32307971/33554432:ℚ) (9417657413705,9417657413712) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw544,pw539,![pw549,pw550,pw551,pw552]⟩

private def gap91Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw31.cert.values.hi

private theorem gap91 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw553 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap92Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-61/64:ℚ) pw553.cert.values.hi

private theorem gap92 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-61/64:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentBlendGap_rational_separated pw553 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101010101100 : Fin 3 → ℚ := ![(4903/262144:ℚ), (24221/131072:ℚ), (-1673239/2097152:ℚ)]

private def mixed_10101010101100 : ℚ := (3/2048:ℚ)

private def form_10101010101100 : CornerBilinear := cornerBilinearOf 2 shift_10101010101100 mixed_10101010101100

private theorem check_10101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101010101100) (cross:=mixed_10101010101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101010101100) (ps:=profiles) box_10101010101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw31,pw96,pw96] (by decide +kernel) (gx:=gap91Cap) (gy:=gap92Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap92) hp (by decide +kernel) hx hy)

private def box_10101010101101 : RayRectangle := box_1010101010110.half true true

private theorem check_10101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101010101101) (main:=2) ![⟨(9631079216065,9631079216070),
    (9815995952123,9815995952130),
    (9908301040253,9908301040258)⟩,⟨(9147194757498,9147194757506),
    (9723070854223,9723070854231),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9509246078619,9509246078626),
    (9723070854223,9723070854231),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010110 :=
  adaptiveCornerCheck_split box_1010101010110 true check_10101010101100 check_10101010101101

private def box_1010101010111 : RayRectangle := box_101010101011.half false true

private theorem check_1010101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010101010111) (main:=2) ![⟨(9876458053070,9876458053074),
    (9908301040253,9908301040258),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101011 :=
  adaptiveCornerCheck_split box_101010101011 false check_1010101010110 check_1010101010111

private theorem check_10101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010101 :=
  adaptiveCornerCheck_split box_10101010101 true check_101010101010 check_101010101011

private theorem check_1010101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101010 :=
  adaptiveCornerCheck_split box_1010101010 false check_10101010100 check_10101010101

private def box_1010101011 : RayRectangle := box_101010101.half true true

private def box_10101010110 : RayRectangle := box_1010101011.half false false

private def box_101010101100 : RayRectangle := box_10101010110.half true false

private def box_1010101011000 : RayRectangle := box_101010101100.half false false

private def pw554 := cornerPower qLo qHi (33054965/33554432:ℚ) (9765103217715,9765103217720) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (30957813/33554432:ℚ) (8801538956464,8801538956474) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (32481035/33554432:ℚ) (9497740042550,9497740042556) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (32530677/33554432:ℚ) (9520757255225,9520757255231) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw539,pw487,![pw554,pw555,pw556,pw557]⟩

private def pw558 := cornerPower qLo qHi (16741563/16777216:ℚ) (9966339150134,9966339150137) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (15168699/16777216:ℚ) (8523612839952,8523612839964) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (16026437/16777216:ℚ) (9300072301395,9300072301402) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (15955131/16777216:ℚ) (9234574226780,9234574226788) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw539,pw498,![pw558,pw559,pw560,pw561]⟩

private def gap93Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw182.cert.values.hi

private theorem gap93 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentBlendGap_rational_separated pw182 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101011000 : Fin 3 → ℚ := ![(2633/131072:ℚ), (94663/524288:ℚ), (-13453021/16777216:ℚ)]

private def mixed_1010101011000 : ℚ := (3/1024:ℚ)

private def form_1010101011000 : CornerBilinear := cornerBilinearOf 2 shift_1010101011000 mixed_1010101011000

private theorem check_1010101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101011000) (cross:=mixed_1010101011000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101011000) (ps:=profiles) box_1010101011000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt113 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw182,pw31,pw96] (by decide +kernel) (gx:=gap93Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel) hx hy)

private def box_1010101011001 : RayRectangle := box_101010101100.half false true

private theorem check_1010101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011001 :=
  adaptiveCornerCheck_omitted (r:=box_1010101011001) (main:=2) ![⟨(9387986332496,9387986332503),
    (9723070854223,9723070854231),
    (9815995952123,9815995952130)⟩,⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9387986332496,9387986332503),
    (9629511313651,9629511313660),
    (9908301040253,9908301040258)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101100 :=
  adaptiveCornerCheck_split box_101010101100 false check_1010101011000 check_1010101011001

private def box_101010101101 : RayRectangle := box_10101010110.half true true

private theorem check_101010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101101 :=
  adaptiveCornerCheck_omitted (r:=box_101010101101) (main:=2) ![⟨(9267301907931,9267301907939),
    (9629511313651,9629511313660),
    (9815995952123,9815995952130)⟩,⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010110 :=
  adaptiveCornerCheck_split box_10101010110 true check_101010101100 check_101010101101

private def box_10101010111 : RayRectangle := box_1010101011.half false true

private theorem check_10101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010111 :=
  adaptiveCornerCheck_omitted (r:=box_10101010111) (main:=2) ![⟨(9753483836499,9753483836504),
    (9815995952123,9815995952130),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101011 :=
  adaptiveCornerCheck_split box_1010101011 false check_10101010110 check_10101010111

private theorem check_101010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010101 :=
  adaptiveCornerCheck_split box_101010101 true check_1010101010 check_1010101011

private theorem check_10101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101010 :=
  adaptiveCornerCheck_split box_10101010 false check_101010100 check_101010101

private def box_10101011 : RayRectangle := box_1010101.half true true

private def box_101010110 : RayRectangle := box_10101011.half false false

private def box_1010101100 : RayRectangle := box_101010110.half true false

private def box_10101011000 : RayRectangle := box_1010101100.half false false

private def box_101010110000 : RayRectangle := box_10101011000.half true false

private def box_1010101100000 : RayRectangle := box_101010110000.half false false

private def pw562 := cornerPower qLo qHi (16527815/16777216:ℚ) (9765414592420,9765414592425) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (13906375/16777216:ℚ) (7427045945476,7427045945494) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (14929465/16777216:ℚ) (8311530320820,8311530320833) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (16003527/16777216:ℚ) (9279009711586,9279009711594) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw444,pw478,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (16441171/16777216:ℚ) (9684399517458,9684399517463) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (14344019/16777216:ℚ) (7800901906920,7800901906936) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (15278253/16777216:ℚ) (8621390162195,8621390162207) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (16179027/16777216:ℚ) (9440806793049,9440806793056) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw566,pw444,![pw567,pw568,pw569,pw570]⟩

private def pw571 := cornerPower qLo qHi (33313117/33554432:ℚ) (9886253504346,9886253504350) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (28070237/33554432:ℚ) (7536320577831,7536320577849) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (30125731/33554432:ℚ) (8429547524753,8429547524766) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (31740253/33554432:ℚ) (9156716872910,9156716872919) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw566,pw478,![pw571,pw572,pw573,pw574]⟩

private def gap94Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw48.cert.values.hi

private theorem gap94 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap94Cap:ℝ) :=
  momentBlendGap_rational_separated pw48 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap95Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-27/32:ℚ) pw20.cert.values.hi

private theorem gap95 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap95Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010101100000 : Fin 3 → ℚ := ![(2963/131072:ℚ), (45417/262144:ℚ), (-423825/524288:ℚ)]

private def mixed_1010101100000 : ℚ := (47/8192:ℚ)

private def form_1010101100000 : CornerBilinear := cornerBilinearOf 2 shift_1010101100000 mixed_1010101100000

private theorem check_1010101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010101100000) (cross:=mixed_1010101100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010101100000) (ps:=profiles) box_1010101100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt126 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw48,pw182,pw96] (by decide +kernel) (gx:=gap94Cap) (gy:=gap95Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap94) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap95) hp (by decide +kernel) hx hy)

private def box_1010101100001 : RayRectangle := box_101010110000.half false true

private def box_10101011000010 : RayRectangle := box_1010101100001.half true false

private def pw575 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (16548785/16777216:ℚ) (9785059670979,9785059670983) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (14189489/16777216:ℚ) (7668121770201,7668121770217) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (15170639/16777216:ℚ) (8525340715059,8525340715071) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (16024497/16777216:ℚ) (9298288055570,9298288055578) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw566,pw575,![pw576,pw577,pw578,pw579]⟩

private def pw580 := cornerPower qLo qHi (8338771/8388608:ℚ) (9906000605540,9906000605544) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (7159123/8388608:ℚ) (7778697990619,7778697990635) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (7652013/8388608:ℚ) (8644452415647,8644452415658) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (7945555/8388608:ℚ) (9175913468022,9175913468030) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw498,pw575,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap96Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw584.cert.values.hi

private theorem gap96 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap96Cap:ℝ) :=
  momentBlendGap_rational_separated pw584 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw585 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap97Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-55/64:ℚ) pw585.cert.values.hi

private theorem gap97 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-55/64:ℚ):ℝ) (gap97Cap:ℝ) :=
  momentBlendGap_rational_separated pw585 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10101011000010 : Fin 3 → ℚ := ![(365/16384:ℚ), (22831/131072:ℚ), (-6774283/8388608:ℚ)]

private def mixed_10101011000010 : ℚ := (11/2048:ℚ)

private def form_10101011000010 : CornerBilinear := cornerBilinearOf 2 shift_10101011000010 mixed_10101011000010

private theorem check_10101011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101011000010) (cross:=mixed_10101011000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101011000010) (ps:=profiles) box_10101011000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt127 pt129 pt111 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw48,pw182,pw31] (by decide +kernel) (gx:=gap96Cap) (gy:=gap97Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap96) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap97) hp (by decide +kernel) hx hy)

private def box_10101011000011 : RayRectangle := box_1010101100001.half true true

private theorem check_10101011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000011 :=
  adaptiveCornerCheck_omitted (r:=box_10101011000011) (main:=2) ![⟨(8438786884725,8438786884738),
    (9344872755736,9344872755750),
    (9440428223900,9440428223913)⟩,⟨(7751679607929,7751679607945),
    (9151649036351,9151649036368),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9267301907931,9267301907939),
    (9629511313651,9629511313660),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100001 :=
  adaptiveCornerCheck_split box_1010101100001 true check_10101011000010 check_10101011000011

private theorem check_101010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110000 :=
  adaptiveCornerCheck_split box_101010110000 false check_1010101100000 check_1010101100001

private def box_101010110001 : RayRectangle := box_10101011000.half true true

private theorem check_101010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110001 :=
  adaptiveCornerCheck_omitted (r:=box_101010110001) (main:=2) ![⟨(8322777298077,8322777298090),
    (9248618931175,9248618931191),
    (9440428223900,9440428223913)⟩,⟨(7416262031325,7416262031343),
    (9053944576526,9053944576545),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9027666856548,9027666856557),
    (9440428223900,9440428223913),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011000 :=
  adaptiveCornerCheck_split box_10101011000 true check_101010110000 check_101010110001

private def box_10101011001 : RayRectangle := box_1010101100.half false true

private theorem check_10101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011001 :=
  adaptiveCornerCheck_omitted (r:=box_10101011001) (main:=2) ![⟨(8790356821163,8790356821174),
    (9440428223900,9440428223913),
    (9629511313651,9629511313660)⟩,⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8790356821163,8790356821174),
    (9248618931175,9248618931191),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101100 :=
  adaptiveCornerCheck_split box_1010101100 false check_10101011000 check_10101011001

private def box_1010101101 : RayRectangle := box_101010110.half true true

private theorem check_1010101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101101 :=
  adaptiveCornerCheck_omitted (r:=box_1010101101) (main:=2) ![⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩,⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010110 :=
  adaptiveCornerCheck_split box_101010110 true check_1010101100 check_1010101101

private def box_101010111 : RayRectangle := box_10101011.half false true

private theorem check_101010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010111 :=
  adaptiveCornerCheck_omitted (r:=box_101010111) (main:=2) ![⟨(9509246078619,9509246078626),
    (9629511313651,9629511313660),
    (10000000000000,10000000000000)⟩,⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101011 :=
  adaptiveCornerCheck_split box_10101011 false check_101010110 check_101010111

private theorem check_1010101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010101 :=
  adaptiveCornerCheck_split box_1010101 true check_10101010 check_10101011

private theorem check_101010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101010 :=
  adaptiveCornerCheck_split box_101010 false check_1010100 check_1010101

private def box_101011 : RayRectangle := box_10101.half true true

private def box_1010110 : RayRectangle := box_101011.half false false

private def box_10101100 : RayRectangle := box_1010110.half true false

private def box_101011000 : RayRectangle := box_10101100.half false false

private def box_1010110000 : RayRectangle := box_101011000.half true false

private def box_10101100000 : RayRectangle := box_1010110000.half false false

private def box_101011000000 : RayRectangle := box_10101100000.half true false

private def pw586 := cornerPower qLo qHi (32734961/33554432:ℚ) (9615692611407,9615692611413) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (23297777/33554432:ℚ) (5609004909839,5609004909864) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (25985295/33554432:ℚ) (6668588402143,6668588402164) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (31686385/33554432:ℚ) (9132098260931,9132098260939) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw322,pw406,![pw586,pw587,pw588,pw589]⟩

private def pw590 := cornerPower qLo qHi (8203111/8388608:ℚ) (9651791565682,9651791565688) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (6105959/8388608:ℚ) (6044725537546,6044725537569) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (6739097/8388608:ℚ) (7067873698924,7067873698943) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (7940967/8388608:ℚ) (9167517048823,9167517048832) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw473,pw322,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower qLo qHi (33249187/33554432:ℚ) (9856199920400,9856199920404) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (23812003/33554432:ℚ) (5806488286983,5806488287007) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (26519645/33554432:ℚ) (6887237632780,6887237632800) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (31152035/33554432:ℚ) (8889219099483,8889219099493) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw473,pw406,![pw594,pw595,pw596,pw597]⟩

private def gap98Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw32.cert.values.hi

private theorem gap98 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap98Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap99Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw399.cert.values.hi

private theorem gap99 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap99Cap:ℝ) :=
  momentBlendGap_rational_separated pw399 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101011000000 : Fin 3 → ℚ := ![(15145/524288:ℚ), (20505/131072:ℚ), (-13788485/16777216:ℚ)]

private def mixed_101011000000 : ℚ := (221/16384:ℚ)

private def form_101011000000 : CornerBilinear := cornerBilinearOf 2 shift_101011000000 mixed_101011000000

private theorem check_101011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101011000000) (cross:=mixed_101011000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101011000000) (ps:=profiles) box_101011000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt131 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw32,pw400,pw31] (by decide +kernel) (gx:=gap98Cap) (gy:=gap99Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap98) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap99) hp (by decide +kernel) hx hy)

private def box_101011000001 : RayRectangle := box_10101100000.half true true

private def box_1010110000010 : RayRectangle := box_101011000001.half false false

private def pw598 := cornerPower qLo qHi (49/64:ℚ) (6548922897766,6548922897788) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (32992069/33554432:ℚ) (9735669824802,9735669824806) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (23554885/33554432:ℚ) (5707429434686,5707429434710) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (26252475/33554432:ℚ) (6777589642345,6777589642366) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (31419205/33554432:ℚ) (9010354369493,9010354369502) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw598,pw406,![pw599,pw600,pw601,pw602]⟩

private def pw603 := cornerPower qLo qHi (8357601/8388608:ℚ) (9941478044720,9941478044724) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (5736161/8388608:ℚ) (5474853593147,5474853593172) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (6453535/8388608:ℚ) (6599105712712,6599105712733) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (7702241/8388608:ℚ) (8734559491174,8734559491185) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw598,pw383,![pw603,pw604,pw605,pw606]⟩

private def gap100Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (49/64:ℚ) pw32.cert.values.hi

private theorem gap100 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((49/64:ℚ):ℝ) (gap100Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap101Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw364.cert.values.hi

private theorem gap101 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap101Cap:ℝ) :=
  momentBlendGap_rational_separated pw364 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1010110000010 : Fin 3 → ℚ := ![(7957/262144:ℚ), (39865/262144:ℚ), (-13841395/16777216:ℚ)]

private def mixed_1010110000010 : ℚ := (127/8192:ℚ)

private def form_1010110000010 : CornerBilinear := cornerBilinearOf 2 shift_1010110000010 mixed_1010110000010

private theorem check_1010110000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1010110000010) (cross:=mixed_1010110000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1010110000010) (ps:=profiles) box_1010110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt131 pt86 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw399,pw400,pw31] (by decide +kernel) (gx:=gap100Cap) (gy:=gap101Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap100) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap101) hp (by decide +kernel) hx hy)

private def box_1010110000011 : RayRectangle := box_101011000001.half false true

private theorem check_1010110000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000011 :=
  adaptiveCornerCheck_omitted (r:=box_1010110000011) (main:=2) ![⟨(6655154858678,6655154858699),
    (8553695213410,8553695213437),
    (8655380965571,8655380965596)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000001 :=
  adaptiveCornerCheck_split box_101011000001 false check_1010110000010 check_1010110000011

private theorem check_10101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100000 :=
  adaptiveCornerCheck_split box_10101100000 true check_101011000000 check_101011000001

private def box_10101100001 : RayRectangle := box_1010110000.half false true

private def box_101011000010 : RayRectangle := box_10101100001.half true false

private def box_1010110000100 : RayRectangle := box_101011000010.half false false

private theorem check_1010110000100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000100 :=
  adaptiveCornerCheck_omitted (r:=box_1010110000100) (main:=2) ![⟨(6869504839134,6869504839154),
    (8655380965571,8655380965596),
    (8756226075852,8756226075877)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(9147194757498,9147194757506),
    (9535302314482,9535302314493),
    (9815995952123,9815995952130)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_1010110000101 : RayRectangle := box_101011000010.half false true

private theorem check_1010110000101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000101 :=
  adaptiveCornerCheck_omitted (r:=box_1010110000101) (main:=2) ![⟨(7086352276654,7086352276674),
    (8756226075852,8756226075877),
    (8856253776909,8856253776931)⟩,⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8908720203670,8908720203680),
    (9440428223900,9440428223913),
    (9723070854223,9723070854231)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000010 :=
  adaptiveCornerCheck_split box_101011000010 false check_1010110000100 check_1010110000101

private def box_101011000011 : RayRectangle := box_10101100001.half true true

private theorem check_101011000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000011 :=
  adaptiveCornerCheck_omitted (r:=box_101011000011) (main:=2) ![⟨(6977617654195,6977617654214),
    (8655380965571,8655380965596),
    (8856253776909,8856253776931)⟩,⟨(5722058739749,5722058739773),
    (8243344026051,8243344026083),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100001 :=
  adaptiveCornerCheck_split box_10101100001 true check_101011000010 check_101011000011

private theorem check_1010110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110000 :=
  adaptiveCornerCheck_split box_1010110000 false check_10101100000 check_10101100001

private def box_1010110001 : RayRectangle := box_101011000.half true true

private theorem check_1010110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110001 :=
  adaptiveCornerCheck_omitted (r:=box_1010110001) (main:=2) ![⟨(6762016379352,6762016379372),
    (8451144436577,8451144436606),
    (8856253776909,8856253776931)⟩,⟨(5129342821721,5129342821747),
    (8031758343689,8031758343724),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011000 :=
  adaptiveCornerCheck_split box_101011000 true check_1010110000 check_1010110001

private def box_101011001 : RayRectangle := box_10101100.half false true

private theorem check_101011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011001 :=
  adaptiveCornerCheck_omitted (r:=box_101011001) (main:=2) ![⟨(7639265736443,7639265736460),
    (8856253776909,8856253776931),
    (9248618931175,9248618931191)⟩,⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101100 :=
  adaptiveCornerCheck_split box_10101100 false check_101011000 check_101011001

private def box_10101101 : RayRectangle := box_1010110.half true true

private theorem check_10101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101101 :=
  adaptiveCornerCheck_omitted (r:=box_10101101) (main:=2) ![⟨(7195706193738,7195706193757),
    (8451144436577,8451144436606),
    (9248618931175,9248618931191)⟩,⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1010110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010110 :=
  adaptiveCornerCheck_split box_1010110 true check_10101100 check_10101101

private def box_1010111 : RayRectangle := box_101011.half false true

private theorem check_1010111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010111 :=
  adaptiveCornerCheck_omitted (r:=box_1010111) (main:=2) ![⟨(9027666856548,9027666856557),
    (9248618931175,9248618931191),
    (10000000000000,10000000000000)⟩,⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101011 :=
  adaptiveCornerCheck_split box_101011 false check_1010110 check_1010111

private theorem check_10101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_split box_10101 true check_101010 check_101011

private theorem check_1010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 false check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def box_101100 : RayRectangle := box_10110.half false false

private def box_1011000 : RayRectangle := box_101100.half true false

private def box_10110000 : RayRectangle := box_1011000.half false false

private def box_101100000 : RayRectangle := box_10110000.half false false

private def box_1011000000 : RayRectangle := box_101100000.half true false

private def box_10110000000 : RayRectangle := box_1011000000.half false false

private def pw607 := cornerPower qLo qHi (2016253/2097152:ℚ) (9395526074361,9395526074368) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (967677/2097152:ℚ) (2935025670331,2935025670359) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (1195011/2097152:ℚ) (4100720978555,4100720978583) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (1950717/2097152:ℚ) (8916115569470,8916115569480) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw374,pw5,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower qLo qHi (33170871/33554432:ℚ) (9819429502244,9819429502248) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (14296503/33554432:ℚ) (2586661388400,2586661388426) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (18209353/33554432:ℚ) (3795449196293,3795449196321) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (30025143/33554432:ℚ) (8384981149926,8384981149939) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw374,pw277,![pw611,pw612,pw613,pw614]⟩

private def gap102Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (17/32:ℚ) pw19.cert.values.hi

private theorem gap102 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((17/32:ℚ):ℝ) (gap102Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10110000000 : Fin 3 → ℚ := ![(3343/65536:ℚ), (110723/1048576:ℚ), (-55903/65536:ℚ)]

private def mixed_10110000000 : ℚ := (795/16384:ℚ)

private def form_10110000000 : CornerBilinear := cornerBilinearOf 2 shift_10110000000 mixed_10110000000

private theorem check_10110000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10110000000) (cross:=mixed_10110000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10110000000) (ps:=profiles) box_10110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt62 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw294,pw363,pw31] (by decide +kernel) (gx:=gap102Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap102) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel) hx hy)

private def box_10110000001 : RayRectangle := box_1011000000.half false true

private def box_101100000010 : RayRectangle := box_10110000001.half true false

private def pw615 := cornerPower qLo qHi (32714345/33554432:ℚ) (9606096127723,9606096127728) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (14888553/33554432:ℚ) (2758486442799,2758486442825) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (18665879/33554432:ℚ) (3947369309616,3947369309643) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (30617193/33554432:ℚ) (8648544573987,8648544573998) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw374,pw296,![pw615,pw616,pw617,pw618]⟩

private def pw619 := cornerPower qLo qHi (4153015/4194304:ℚ) (9844425106789,9844425106793) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (1924791/4194304:ℚ) (2909676520360,2909676520387) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (2400585/4194304:ℚ) (4129483389158,4129483389185) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (3759799/4194304:ℚ) (8408562714342,8408562714355) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw347,pw296,![pw619,pw620,pw621,pw622]⟩

private def gap103Cap : ℚ := cornerBlendUpper qHi (17/32:ℚ) (9/16:ℚ) pw286.cert.values.hi

private theorem gap103 : MomentBlendGap criticalQ ((17/32:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap103Cap:ℝ) :=
  momentBlendGap_rational_separated pw286 (B:=(17/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap104Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-15/32:ℚ) pw294.cert.values.hi

private theorem gap104 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-15/32:ℚ):ℝ) (gap104Cap:ℝ) :=
  momentBlendGap_rational_separated pw294 (B:=(15/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101100000010 : Fin 3 → ℚ := ![(12649/262144:ℚ), (7221/65536:ℚ), (-7134377/8388608:ℚ)]

private def mixed_101100000010 : ℚ := (719/16384:ℚ)

private def form_101100000010 : CornerBilinear := cornerBilinearOf 2 shift_101100000010 mixed_101100000010

private theorem check_101100000010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100000010) (cross:=mixed_101100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100000010) (ps:=profiles) box_101100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt138 pt76 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw96,pw19,pw363,pw182] (by decide +kernel) (gx:=gap103Cap) (gy:=gap104Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap103) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap104) hp (by decide +kernel) hx hy)

private def box_101100000011 : RayRectangle := box_10110000001.half true true

private theorem check_101100000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000011 :=
  adaptiveCornerCheck_omitted (r:=box_101100000011) (main:=2) ![⟨(3842044763828,3842044763856),
    (6907329645557,6907329645606),
    (7142184228789,7142184228836)⟩,⟨(2851796025968,2851796025995),
    (6419674209098,6419674209153),
    (6165745954114,6165745954171)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8555388077909,8555388077921),
    (9248618931175,9248618931191),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000001 :=
  adaptiveCornerCheck_split box_10110000001 true check_101100000010 check_101100000011

private theorem check_1011000000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000000 :=
  adaptiveCornerCheck_split box_1011000000 false check_10110000000 check_10110000001

private def box_1011000001 : RayRectangle := box_101100000.half true true

private theorem check_1011000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000001 :=
  adaptiveCornerCheck_omitted (r:=box_1011000001) (main:=2) ![⟨(3669518874201,3669518874229),
    (6666666666663,6666666666715),
    (7142184228789,7142184228836)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8092541564778,8092541564792),
    (8856253776909,8856253776931),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100000 :=
  adaptiveCornerCheck_split box_101100000 true check_1011000000 check_1011000001

private def box_101100001 : RayRectangle := box_10110000.half false true

private theorem check_101100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100001 :=
  adaptiveCornerCheck_omitted (r:=box_101100001) (main:=2) ![⟨(4376936354876,4376936354903),
    (7142184228789,7142184228836),
    (7596218781107,7596218781148)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(7639265736443,7639265736460),
    (8451144436577,8451144436606),
    (9629511313651,9629511313660)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110000 :=
  adaptiveCornerCheck_split box_10110000 false check_101100000 check_101100001

private def box_10110001 : RayRectangle := box_1011000.half false true

private theorem check_10110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110001 :=
  adaptiveCornerCheck_omitted (r:=box_10110001) (main:=2) ![⟨(5521833861285,5521833861310),
    (7596218781107,7596218781148),
    (8451144436577,8451144436606)⟩,⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (7596218781107,7596218781148),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011000 :=
  adaptiveCornerCheck_split box_1011000 false check_10110000 check_10110001

private def box_1011001 : RayRectangle := box_101100.half true true

private theorem check_1011001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011001 :=
  adaptiveCornerCheck_omitted (r:=box_1011001) (main:=2) ![⟨(4747636738191,4747636738218),
    (6666666666663,6666666666715),
    (8451144436577,8451144436606)⟩,⟨(1582545579396,1582545579418),
    (5634096291049,5634096291111),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(5521833861285,5521833861310),
    (6666666666663,6666666666715),
    (9248618931175,9248618931191)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_101100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_split box_101100 true check_1011000 check_1011001

private def box_101101 : RayRectangle := box_10110.half false true

private theorem check_101101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_omitted (r:=box_101101) (main:=2) ![⟨(8092541564778,8092541564792),
    (8451144436577,8451144436606),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(3333333333331,3333333333358),
    (4444444444440,4444444444509),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_10110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 false check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half true true

private theorem check_10111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_omitted (r:=box_10111) (main:=2) ![⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (0,0),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_1011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_10.horizontal.Contains x := hx
  have hY : box_10.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_10 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_111 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(0:ℚ),(1:ℚ)⟩⟩

private def pw0 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (38779373/33554432:ℚ) (12578136571973,12578136571995) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (5224941/33554432:ℚ) (524657291795,524657291808) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (11552275/33554432:ℚ) (1845150537817,1845150537841) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (22002157/33554432:ℚ) (5122721323991,5122721324017) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw1,![pw2,pw3,pw4,pw5]⟩

private def pw6 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (26283757/16777216:ℚ) (20371183064033,20371183064133) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (7270675/16777216:ℚ) (2657226243155,2657226243181) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1117933/16777216:ℚ) (136647622761,136647622768) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw6,![pw7,pw8,pw9,pw9]⟩

private def pw10 := cornerPower qLo qHi (46306079/33554432:ℚ) (16661627443698,16661627443759) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12751647/33554432:ℚ) (2157867305833,2157867305858) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (20802785/33554432:ℚ) (4687235286520,4687235286547) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw6,pw1,![pw10,pw11,pw12,pw11]⟩

private def pw13 := cornerPower qLo qHi (65165707/33554432:ℚ) (28634915342626,28634915342832) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1943157/33554432:ℚ) (109400126810,109400126816) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw6,pw6,![pw13,pw14,pw14,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap1Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def shift_111 : Fin 3 → ℚ := ![(430951/4194304:ℚ), (4030281/8388608:ℚ), (-14475451/16777216:ℚ)]

private def mixed_111 : ℚ := (-5071487/8388608:ℚ)

private def form_111 : CornerBilinear := cornerBilinearOf 2 shift_111 mixed_111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111) (cross:=mixed_111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111) (ps:=profiles) box_111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_111.horizontal.Contains x := hx
  have hY : box_111.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_111 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_110000000010011 : RayRectangle := ⟨⟨(3/64:ℚ),(1/16:ℚ)⟩,⟨(1/128:ℚ),(1/64:ℚ)⟩⟩

private theorem check_110000000010011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000010011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000010011) (main:=2) ![(1959/262144:ℚ), (445/1048576:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (1449/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((3/64:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000000010011.horizontal.Contains x := hx
  have hY : box_110000000010011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000000010011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P3

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_110000000011 : RayRectangle := ⟨⟨(1/32:ℚ),(1/16:ℚ)⟩,⟨(1/32:ℚ),(1/16:ℚ)⟩⟩

private theorem check_110000000011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000000011) (main:=2) ![(1/256:ℚ), (1/256:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (3251/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((1/32:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000000011.horizontal.Contains x := hx
  have hY : box_110000000011.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000000011 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P3
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P4

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_1100000001 : RayRectangle := ⟨⟨(0:ℚ),(1/16:ℚ)⟩,⟨(1/16:ℚ),(1/8:ℚ)⟩⟩

private theorem check_1100000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100000001) (main:=2) ![(0:ℚ), (97/8192:ℚ), (1:ℚ)] ![(3251/262144:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) (hy : ((1/16:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1100000001.horizontal.Contains x := hx
  have hY : box_1100000001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1100000001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P4
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P5

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_110000001 : RayRectangle := ⟨⟨(1/16:ℚ),(1/8:ℚ)⟩,⟨(0:ℚ),(1/8:ℚ)⟩⟩

private theorem check_110000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110000001) (main:=2) ![(97/8192:ℚ), (0:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (4871/131072:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110000001.horizontal.Contains x := hx
  have hY : box_110000001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110000001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P5
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P6

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_11000001 : RayRectangle := ⟨⟨(0:ℚ),(1/8:ℚ)⟩,⟨(1/8:ℚ),(1/4:ℚ)⟩⟩

private theorem check_11000001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11000001) (main:=2) ![(0:ℚ), (4705/131072:ℚ), (1:ℚ)] ![(4871/131072:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) (hy : ((1/8:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11000001.horizontal.Contains x := hx
  have hY : box_11000001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11000001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P6
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P7

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_1100001 : RayRectangle := ⟨⟨(1/8:ℚ),(1/4:ℚ)⟩,⟨(0:ℚ),(1/4:ℚ)⟩⟩

private theorem check_1100001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1100001) (main:=2) ![(4705/131072:ℚ), (0:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (29193/262144:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/8:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1100001.horizontal.Contains x := hx
  have hY : box_1100001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1100001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P7
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P8

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_110001 : RayRectangle := ⟨⟨(0:ℚ),(1/4:ℚ)⟩,⟨(1/4:ℚ),(1/2:ℚ)⟩⟩

private theorem check_110001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_110001) (main:=2) ![(0:ℚ), (14263/131072:ℚ), (1:ℚ)] ![(29193/262144:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) (hy : ((1/4:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_110001.horizontal.Contains x := hx
  have hY : box_110001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_110001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P8
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P9

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_11001 : RayRectangle := ⟨⟨(1/4:ℚ),(1/2:ℚ)⟩,⟨(0:ℚ),(1/2:ℚ)⟩⟩

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_omitted_rational (r:=box_11001) (main:=2) ![(14263/131072:ℚ), (0:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (349921/1048576:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/4:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) (hy : ((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_11001.horizontal.Contains x := hx
  have hY : box_11001.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_11001 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P9
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHighG1RationalPack480Bin0P10

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)],![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)],![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)],![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)],![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private theorem qloStrict : 1 < qLo := by norm_num [qLo]

private theorem hOmitted : rayProfiles.Forall RayProfile.OmittedCoherent := by decide +kernel

private def box_1101 : RayRectangle := ⟨⟨(0:ℚ),(1/2:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_omitted_rational (r:=box_1101) (main:=2) ![(0:ℚ), (345901/1048576:ℚ), (1:ℚ)] ![(349921/1048576:ℚ), (1:ℚ), (1:ℚ)] (le_trans (show (19 / 12 : ℝ) ≤ (qLo : ℝ) by norm_num [qLo]) qBounds.1) (qBounds.2.trans (by norm_num [qHi])) hOmitted (by decide +kernel) (by decide +kernel)

def weights : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]

theorem verified (x y : ℝ) (hx : ((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) (hy : ((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_1101.horizontal.Contains x := hx
  have hY : box_1101.vertical.Contains y := hy
  obtain ⟨h,H⟩ := check_1101 x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaHighG1RationalPack480Bin0P10
end

open HlawkaSchatten.Threshold

private theorem HlawkaHighG1RationalPack480Bin0Verified (x y : ℝ) (hr : ((((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((3/64:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/32:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/16:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((1/8:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ))) ∨
      ((((1/8:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) ∧ (((1/4:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((1/4:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) :
    ∃ h, ∀ j : Fin 6, RayBudget criticalQ (fun i => (HlawkaHighG1RationalPack480Bin0P0.weights j i:ℝ))
      (fun k => (HlawkaHighG1RationalPack480Bin0P0.coeffs j k:ℝ)) (rayPoint 2 x y) h := by
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact HlawkaHighG1RationalPack480Bin0P0.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P1.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P2.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P3.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P4.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P5.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P6.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P7.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P8.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P9.verified x y hr.1 hr.2
  · exact HlawkaHighG1RationalPack480Bin0P10.verified x y hr.1 hr.2

theorem solution :
    ∀ x y : ℝ,
      (((((0:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((-1:ℚ):ℝ)≤y ∧ y≤((0:ℚ):ℝ))) ∨
      ((((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ))) ∨
      ((((3/64:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/128:ℚ):ℝ)≤y ∧ y≤((1/64:ℚ):ℝ))) ∨
      ((((1/32:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/32:ℚ):ℝ)≤y ∧ y≤((1/16:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/16:ℚ):ℝ)) ∧ (((1/16:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((1/16:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/8:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/8:ℚ):ℝ)) ∧ (((1/8:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ))) ∨
      ((((1/8:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/4:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/4:ℚ):ℝ)) ∧ (((1/4:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((1/4:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((0:ℚ):ℝ)≤y ∧ y≤((1/2:ℚ):ℝ))) ∨
      ((((0:ℚ):ℝ)≤x ∧ x≤((1/2:ℚ):ℝ)) ∧ (((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)))) →
      let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(1799/15840:ℚ), (1063/2640:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (3189/8000:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (437/1056:ℚ), (7663/15840:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1311/3200:ℚ), (7663/16000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (1063/2640:ℚ), (49/99:ℚ), (0:ℚ)], ![(811/8000:ℚ), (3189/8000:ℚ), (49/100:ℚ), (1/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(7663/15840:ℚ), (1063/2640:ℚ), (1799/15840:ℚ)], ![(3975432039/8388608000:ℚ), (106009687/262144000:ℚ), (1020865977/8388608000:ℚ)], ![(7663/15840:ℚ), (437/1056:ℚ), (811/7920:ℚ)], ![(3974543759/8388608000:ℚ), (348585287/838860800:ℚ), (928211371/8388608000:ℚ)], ![(49/99:ℚ), (1063/2640:ℚ), (811/7920:ℚ)], ![(406717747/838860800:ℚ), (3393192299/8388608000:ℚ), (928238231/8388608000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hr
  obtain ⟨h,H⟩ := HlawkaHighG1RationalPack480Bin0Verified x y hr
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj

#print axioms solution
