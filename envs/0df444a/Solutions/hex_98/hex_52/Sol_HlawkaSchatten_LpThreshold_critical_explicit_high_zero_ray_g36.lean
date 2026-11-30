-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_explicit_high_zero_ray_g36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:37:01.544988+00:00
-- url     : https://prove2.me/submissions/19df8447-5b6a-4a6d-b3a9-b3ea6f5745d6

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaExplicitHighZeroBox10001Ray1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)]⟩,
  ⟨![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)],![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)]⟩,
  ⟨![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)],![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)]⟩,
  ⟨![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)]⟩,
  ⟨![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)]⟩,
  ⟨![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)],![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)]⟩,
  ⟨![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)],![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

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

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half false false

private def box_0000000 : RayRectangle := box_000000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (15208583/16777216:ℚ) (8559161793448,8559161793460) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (18345849/16777216:ℚ) (11521922387709,11521922387723) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (23166169/33554432:ℚ) (5558868421233,5558868421257) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (31554777/33554432:ℚ) (9072054076134,9072054076143) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (35554087/33554432:ℚ) (10960879048292,10960879048302) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (28516093/33554432:ℚ) (7726926070571,7726926070588) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (34398467/33554432:ℚ) (10401607746241,10401607746247) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (32710397/33554432:ℚ) (9604258787830,9604258787835) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (10634529/16777216:ℚ) (4854838996977,4854838997004) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (14828833/16777216:ℚ) (8222909860978,8222909860992) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (16628447/16777216:ℚ) (9859821201728,9859821201732) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (12731681/16777216:ℚ) (6457543942031,6457543942053) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000000 : Fin 3 → ℚ := ![(211927/2097152:ℚ), (1554297/8388608:ℚ), (-3024997/4194304:ℚ)]

private def mixed_0000000 : ℚ := (1981/262144:ℚ)

private def form_0000000 : CornerBilinear := cornerBilinearOf 1 shift_0000000 mixed_0000000

private theorem check_0000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000000) (cross:=mixed_0000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000000) (ps:=profiles) box_0000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_0000001 : RayRectangle := box_000000.half true true

private def pw23 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (16050291/33554432:ℚ) (3107340497731,3107340497759) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (32827507/33554432:ℚ) (9658815139103,9658815139108) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (34281357/33554432:ℚ) (10345536335179,10345536335185) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw24,pw25,pw26,pw24]⟩

private def pw27 := cornerPower qLo qHi (14170465/33554432:ℚ) (2550611194883,2550611194910) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (30947681/33554432:ℚ) (8796973744580,8796973744590) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (31966879/33554432:ℚ) (9260556527746,9260556527754) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (18364769/33554432:ℚ) (3846920467895,3846920467923) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw23,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_0000001 : Fin 3 → ℚ := ![(31487/262144:ℚ), (3833703/16777216:ℚ), (-1391647/2097152:ℚ)]

private def mixed_0000001 : ℚ := (17285/524288:ℚ)

private def form_0000001 : CornerBilinear := cornerBilinearOf 1 shift_0000001 mixed_0000001

private theorem check_0000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000001) (cross:=mixed_0000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000001) (ps:=profiles) box_0000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw22,pw33,pw34] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000000 :=
  adaptiveCornerCheck_split box_000000 true check_0000000 check_0000001

private def box_000001 : RayRectangle := box_00000.half false true

private def pw35 := cornerPower qLo qHi (6653755/8388608:ℚ) (6926537154193,6926537154214) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (8026309/8388608:ℚ) (9324163697956,9324163697964) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (8750907/8388608:ℚ) (10693132121910,10693132121918) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw35,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (384215/1048576:ℚ) (2036647080282,2036647080307) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (908503/1048576:ℚ) (7967072373933,7967072373948) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (926505/1048576:ℚ) (8218732859360,8218732859374) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (646359/1048576:ℚ) (4644703447451,4644703447478) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw23,![pw38,pw39,pw40,pw41]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw31.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_000001 : Fin 3 → ℚ := ![(247055/2097152:ℚ), (1825687/8388608:ℚ), (-1444651/2097152:ℚ)]

private def mixed_000001 : ℚ := (1593/65536:ℚ)

private def form_000001 : CornerBilinear := cornerBilinearOf 1 shift_000001 mixed_000001

private theorem check_000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000001) (cross:=mixed_000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000001) (ps:=profiles) box_000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw19,pw43,pw33] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_00000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00000 :=
  adaptiveCornerCheck_split box_00000 false check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def pw44 := cornerPower qLo qHi (5563569/8388608:ℚ) (5216070577608,5216070577634) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (7019343/8388608:ℚ) (7539356974725,7539356974742) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (9757873/8388608:ℚ) (12707993280267,12707993280290) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw23,pw0,![pw44,pw44,pw45,pw46]⟩

private def pw47 := cornerPower qLo qHi (8159995/33554432:ℚ) (1063501063317,1063501063337) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (24937211/33554432:ℚ) (6247340043714,6247340043737) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (25394437/33554432:ℚ) (6429861570230,6429861570252) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw23,pw23,![pw47,pw48,pw49,pw48]⟩

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_00001 : Fin 3 → ℚ := ![(142639/2097152:ℚ), (1512439/8388608:ℚ), (-5253955/8388608:ℚ)]

private def mixed_00001 : ℚ := (225859/2097152:ℚ)

private def form_00001 : CornerBilinear := cornerBilinearOf 1 shift_00001 mixed_00001

private theorem check_00001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00001) (cross:=mixed_00001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00001) (ps:=profiles) box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw16,pw20,pw51] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half false false

private def box_000100 : RayRectangle := box_00010.half true false

private def box_0001000 : RayRectangle := box_000100.half false false

private def box_00010000 : RayRectangle := box_0001000.half true false

private def box_000100000 : RayRectangle := box_00010000.half false false

private def box_0001000000 : RayRectangle := box_000100000.half false false

private def box_00010000000 : RayRectangle := box_0001000000.half true false

private def pw52 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (7150075/16777216:ℚ) (2587707304664,2587707304690) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (16587259/16777216:ℚ) (9821140691722,9821140691727) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (16967173/16777216:ℚ) (10180047866754,10180047866758) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw52,![pw53,pw54,pw55,pw53]⟩

private def pw56 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (7789999/16777216:ℚ) (2964273292261,2964273292288) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (16178607/16777216:ℚ) (9440418355063,9440418355069) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (16851537/16777216:ℚ) (10070302800956,10070302800959) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (8314287/16777216:ℚ) (3286646852279,3286646852306) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw56,pw23,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (3457935/8388608:ℚ) (2454655835769,2454655835795) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (8176527/8388608:ℚ) (9602262898665,9602262898671) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8338545/8388608:ℚ) (9905575085233,9905575085237) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (3720079/8388608:ℚ) (2756067998249,2756067998275) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw56,pw52,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-31/32:ℚ) pw20.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-31/32:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw20 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw66 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-7/16:ℚ) pw67.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-7/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010000000 : Fin 3 → ℚ := ![(69059/524288:ℚ), (4259051/16777216:ℚ), (-641309/1048576:ℚ)]

private def mixed_00010000000 : ℚ := (1883/32768:ℚ)

private def form_00010000000 : CornerBilinear := cornerBilinearOf 1 shift_00010000000 mixed_00010000000

private theorem check_00010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010000000) (cross:=mixed_00010000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010000000) (ps:=profiles) box_00010000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw22,pw43,pw31] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_00010000001 : RayRectangle := box_0001000000.half true true

private theorem check_00010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000001 :=
  adaptiveCornerCheck_omitted (r:=box_00010000001) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2398568731244,2398568731270),
    (6165745954114,6165745954171),
    (5634096291049,5634096291111)⟩,⟨(2546421912146,2546421912172),
    (6419674209098,6419674209153),
    (5634096291049,5634096291111)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000000 :=
  adaptiveCornerCheck_split box_0001000000 true check_00010000000 check_00010000001

private def box_0001000001 : RayRectangle := box_000100000.half false true

private def pw68 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (12098893/33554432:ℚ) (1985431313424,1985431313448) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (33070413/33554432:ℚ) (9772337421595,9772337421600) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (32989875/33554432:ℚ) (9734643692279,9734643692284) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (13147469/33554432:ℚ) (2264991085118,2264991085144) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw56,pw68,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (15109919/33554432:ℚ) (2823773776523,2823773776550) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31887135/33554432:ℚ) (9223968688415,9223968688423) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (33124577/33554432:ℚ) (9797717707062,9797717707066) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (17207071/33554432:ℚ) (3469707102318,3469707102346) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw73,pw23,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (11633379/33554432:ℚ) (1865724387052,1865724387076) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (32604899/33554432:ℚ) (9555209669660,9555209669666) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (32406813/33554432:ℚ) (9463364337385,9463364337392) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (13730531/33554432:ℚ) (2426249152497,2426249152523) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw73,pw68,![pw78,pw79,pw80,pw81]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (-31/32:ℚ) (-15/16:ℚ) pw19.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-31/32:ℚ):ℝ) ((-15/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw82 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-3/8:ℚ) pw82.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-3/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw82 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_0001000001 : Fin 3 → ℚ := ![(72469/524288:ℚ), (4426405/16777216:ℚ), (-621219/1048576:ℚ)]

private def mixed_0001000001 : ℚ := (4565/65536:ℚ)

private def form_0001000001 : CornerBilinear := cornerBilinearOf 1 shift_0001000001 mixed_0001000001

private theorem check_0001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001000001) (cross:=mixed_0001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001000001) (ps:=profiles) box_0001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw22,pw43,pw84] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_000100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100000 :=
  adaptiveCornerCheck_split box_000100000 false check_0001000000 check_0001000001

private def box_000100001 : RayRectangle := box_00010000.half false true

private def pw85 := cornerPower qLo qHi (10703861/33554432:ℚ) (1635033516064,1635033516087) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (31675381/33554432:ℚ) (9127072251055,9127072251063) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (31239179/33554432:ℚ) (8928663805125,8928663805135) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (14898165/33554432:ℚ) (2761309587293,2761309587320) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw68,![pw85,pw86,pw87,pw88]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (-15/16:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-15/16:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw89 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_000100001 : Fin 3 → ℚ := ![(74433/524288:ℚ), (4485325/16777216:ℚ), (-307587/524288:ℚ)]

private def mixed_000100001 : ℚ := (621/8192:ℚ)

private def form_000100001 : CornerBilinear := cornerBilinearOf 1 shift_000100001 mixed_000100001

private theorem check_000100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100001) (cross:=mixed_000100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100001) (ps:=profiles) box_000100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt5 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw22,pw22,pw89] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private theorem check_00010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010000 :=
  adaptiveCornerCheck_split box_00010000 false check_000100000 check_000100001

private def box_00010001 : RayRectangle := box_0001000.half true true

private def box_000100010 : RayRectangle := box_00010001.half false false

private def box_0001000100 : RayRectangle := box_000100010.half true false

private def box_00010001000 : RayRectangle := box_0001000100.half false false

private theorem check_00010001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001000 :=
  adaptiveCornerCheck_omitted (r:=box_00010001000) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩,⟨(1974967839573,1974967839597),
    (5904169184603,5904169184663),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001001 : RayRectangle := box_0001000100.half false true

private def pw90 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (10384137/33554432:ℚ) (1558305565670,1558305565692) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (33452809/33554432:ℚ) (9952040342004,9952040342008) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (32607479/33554432:ℚ) (9556408081554,9556408081560) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (11432713/33554432:ℚ) (1814974798734,1814974798758) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw56,pw90,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (9922017/33554432:ℚ) (1449830433898,1449830433919) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (32990689/33554432:ℚ) (9735024394947,9735024394952) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (32021023/33554432:ℚ) (9285429129738,9285429129746) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (12019169/33554432:ℚ) (1964735679741,1964735679766) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw73,pw90,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-5/16:ℚ) pw99.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-5/16:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010001001 : Fin 3 → ℚ := ![(39569/262144:ℚ), (4787923/16777216:ℚ), (-280483/524288:ℚ)]

private def mixed_00010001001 : ℚ := (1697/16384:ℚ)

private def form_00010001001 : CornerBilinear := cornerBilinearOf 1 shift_00010001001 mixed_00010001001

private theorem check_00010001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010001001) (cross:=mixed_00010001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010001001) (ps:=profiles) box_00010001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt17 pt15 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw22,pw22,pw67] (by decide +kernel) (gx:=gap7Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_0001000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000100 :=
  adaptiveCornerCheck_split box_0001000100 false check_00010001000 check_00010001001

private def box_0001000101 : RayRectangle := box_000100010.half true true

private def box_00010001010 : RayRectangle := box_0001000101.half false false

private theorem check_00010001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001010 :=
  adaptiveCornerCheck_omitted (r:=box_00010001010) (main:=1) ![⟨(9753483836499,9753483836504),
    (10000000000000,10000000000000),
    (9815995952123,9815995952130)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩,⟨(1458978784957,1458978784979),
    (5354505562457,5354505562521),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010001011 : RayRectangle := box_0001000101.half false true

private def box_000100010110 : RayRectangle := box_00010001011.half true false

private theorem check_000100010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010110 :=
  adaptiveCornerCheck_omitted (r:=box_000100010110) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1458978784957,1458978784979),
    (5064145854069,5064145854135),
    (4761456152524,4761456152591)⟩,⟨(1840611287094,1840611287117),
    (5634096291049,5634096291111),
    (5064145854069,5064145854135)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_000100010111 : RayRectangle := box_00010001011.half true true

private theorem check_000100010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010111 :=
  adaptiveCornerCheck_omitted (r:=box_000100010111) (main:=1) ![⟨(9267301907931,9267301907939),
    (9815995952123,9815995952130),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩,⟨(1582545579396,1582545579418),
    (5354505562457,5354505562521),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001011 :=
  adaptiveCornerCheck_split box_00010001011 true check_000100010110 check_000100010111

private theorem check_0001000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000101 :=
  adaptiveCornerCheck_split box_0001000101 false check_00010001010 check_00010001011

private theorem check_000100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100010 :=
  adaptiveCornerCheck_split box_000100010 true check_0001000100 check_0001000101

private def box_000100011 : RayRectangle := box_00010001.half false true

private def pw100 := cornerPower qLo qHi (4116749/16777216:ℚ) (1078724522899,1078724522918) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (16699661/16777216:ℚ) (9926832040695,9926832040698) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (15806195/16777216:ℚ) (9098321156086,9098321156095) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (5165325/16777216:ℚ) (1545602919300,1545602919322) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw73,pw42,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (7321613/33554432:ℚ) (895597647140,895597647157) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (32487437/33554432:ℚ) (9500707265062,9500707265068) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (30427123/33554432:ℚ) (8563603006051,8563603006063) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (11515917/33554432:ℚ) (1835954873069,1835954873093) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap11Cap : ℚ := cornerBlendUpper qHi (-3/8:ℚ) (-1/4:ℚ) pw108.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-3/8:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000100011 : Fin 3 → ℚ := ![(171957/1048576:ℚ), (5061667/16777216:ℚ), (-519117/1048576:ℚ)]

private def mixed_000100011 : ℚ := (17633/131072:ℚ)

private def form_000100011 : CornerBilinear := cornerBilinearOf 1 shift_000100011 mixed_000100011

private theorem check_000100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000100011) (cross:=mixed_000100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000100011) (ps:=profiles) box_000100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw22,pw20,pw83] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_00010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010001 :=
  adaptiveCornerCheck_split box_00010001 false check_000100010 check_000100011

private theorem check_0001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001000 :=
  adaptiveCornerCheck_split box_0001000 true check_00010000 check_00010001

private def box_0001001 : RayRectangle := box_000100.half false true

private def pw109 := cornerPower qLo qHi (1378655/8388608:ℚ) (571502379095,571502379109) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (7670111/8388608:ℚ) (8676879775275,8676879775286) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (7009953/8388608:ℚ) (7523377870169,7523377870187) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (3475807/8388608:ℚ) (2474794073951,2474794073977) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw108.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_0001001 : Fin 3 → ℚ := ![(358751/2097152:ℚ), (2540585/8388608:ℚ), (-543601/1048576:ℚ)]

private def mixed_0001001 : ℚ := (4287/32768:ℚ)

private def form_0001001 : CornerBilinear := cornerBilinearOf 1 shift_0001001 mixed_0001001

private theorem check_0001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001001) (cross:=mixed_0001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001001) (ps:=profiles) box_0001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt20 pt7 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw20,pw20,pw113] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private theorem check_000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000100 :=
  adaptiveCornerCheck_split box_000100 false check_0001000 check_0001001

private def box_000101 : RayRectangle := box_00010.half true true

private def box_0001010 : RayRectangle := box_000101.half true false

private def box_00010100 : RayRectangle := box_0001010.half false false

private def box_000101000 : RayRectangle := box_00010100.half false false

private def box_0001010000 : RayRectangle := box_000101000.half true false

private theorem check_0001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩,⟨(1111111111109,1111111111128),
    (5064145854069,5064145854135),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010001 : RayRectangle := box_000101000.half true true

private theorem check_0001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010001 :=
  adaptiveCornerCheck_omitted (r:=box_0001010001) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101000 :=
  adaptiveCornerCheck_split box_000101000 true check_0001010000 check_0001010001

private def box_000101001 : RayRectangle := box_00010100.half false true

private def box_0001010010 : RayRectangle := box_000101001.half true false

private def box_00010100100 : RayRectangle := box_0001010010.half false false

private def box_000101001000 : RayRectangle := box_00010100100.half true false

private def box_0001010010000 : RayRectangle := box_000101001000.half false false

private theorem check_0001010010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010000 :=
  adaptiveCornerCheck_omitted (r:=box_0001010010000) (main:=1) ![⟨(8908720203670,8908720203680),
    (9629511313651,9629511313660),
    (9535302314482,9535302314493)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩,⟨(1520298809160,1520298809182),
    (5210760961746,5210760961811),
    (4761456152524,4761456152591)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010010001 : RayRectangle := box_000101001000.half false true

private def pw114 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (8005097/33554432:ℚ) (1031681920172,1031681920191) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (33170921/33554432:ℚ) (9819452961734,9819452961738) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (31316503/33554432:ℚ) (8963717544384,8963717544393) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (10626537/33554432:ℚ) (1616352521051,1616352521074) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw114,pw42,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (7/32:ℚ) (899171284973,899171284991) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (7172583/33554432:ℚ) (866876734606,866876734623) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (33386983/33554432:ℚ) (9921020048176,9921020048179) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31100441/33554432:ℚ) (8865896073036,8865896073046) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (9794023/33554432:ℚ) (1420299226478,1420299226499) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw114,pw119,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (7776973/33554432:ℚ) (985473654931,985473654949) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (32942797/33554432:ℚ) (9712634959109,9712634959114) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (31020339/33554432:ℚ) (8829730858905,8829730858916) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (10922701/33554432:ℚ) (1688331881832,1688331881855) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw124,pw42,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (3473019/16777216:ℚ) (823882849352,823882849368) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16580219/16777216:ℚ) (9814534897522,9814534897527) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (15401349/16777216:ℚ) (8731744043510,8731744043521) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (5045883/16777216:ℚ) (1489340349720,1489340349742) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw124,pw119,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (-59/64:ℚ) (-29/32:ℚ) pw134.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((-59/64:ℚ):ℝ) ((-29/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw134 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw135 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-7/32:ℚ) pw135.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-7/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(7/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_0001010010001 : Fin 3 → ℚ := ![(11663/65536:ℚ), (5408173/16777216:ℚ), (-215065/524288:ℚ)]

private def mixed_0001010010001 : ℚ := (1579/8192:ℚ)

private def form_0001010010001 : CornerBilinear := cornerBilinearOf 1 shift_0001010010001 mixed_0001010010001

private theorem check_0001010010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010010001) (cross:=mixed_0001010010001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010010001) (ps:=profiles) box_0001010010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw22,pw19,pw136] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_000101001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001000 :=
  adaptiveCornerCheck_split box_000101001000 false check_0001010010000 check_0001010010001

private def box_000101001001 : RayRectangle := box_00010100100.half true true

private theorem check_000101001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001001 :=
  adaptiveCornerCheck_omitted (r:=box_000101001001) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(799522910413,799522910430),
    (4110497302741,4110497302810),
    (3756064194031,3756064194101)⟩,⟨(1339159542896,1339159542917),
    (5064145854069,5064145854135),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100100 :=
  adaptiveCornerCheck_split box_00010100100 true check_000101001000 check_000101001001

private def box_00010100101 : RayRectangle := box_0001010010.half false true

private def pw137 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (6123699/33554432:ℚ) (674731604795,674731604810) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (33386675/33554432:ℚ) (9920874988171,9920874988174) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (30576461/33554432:ℚ) (8630315553540,8630315553552) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (9269427/33554432:ℚ) (1301625957697,1301625957718) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw124,pw137,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (2837875/16777216:ℚ) (598194236896,598194236910) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (16469363/16777216:ℚ) (9710732650416,9710732650421) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (14987917/16777216:ℚ) (8363166236655,8363166236668) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (4935027/16777216:ℚ) (1437814314857,1437814314878) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw7,pw137,![pw142,pw143,pw144,pw145]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (-29/32:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-29/32:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-3/16:ℚ) pw146.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw146 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010100101 : Fin 3 → ℚ := ![(24643/131072:ℚ), (5595329/16777216:ℚ), (-389779/1048576:ℚ)]

private def mixed_00010100101 : ℚ := (7411/32768:ℚ)

private def form_00010100101 : CornerBilinear := cornerBilinearOf 1 shift_00010100101 mixed_00010100101

private theorem check_00010100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010100101) (cross:=mixed_00010100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010100101) (ps:=profiles) box_00010100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt20 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw22,pw19,pw136] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_0001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010010 :=
  adaptiveCornerCheck_split box_0001010010 false check_00010100100 check_00010100101

private def box_0001010011 : RayRectangle := box_000101001.half true true

private def box_00010100110 : RayRectangle := box_0001010011.half false false

private theorem check_00010100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100110 :=
  adaptiveCornerCheck_omitted (r:=box_00010100110) (main:=1) ![⟨(8790356821163,8790356821174),
    (9629511313651,9629511313660),
    (9440428223900,9440428223913)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(527515193131,527515193144),
    (3756064194031,3756064194101),
    (2962962962958,2962962963027)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010100111 : RayRectangle := box_0001010011.half false true

private def box_000101001110 : RayRectangle := box_00010100111.half true false

private def box_0001010011100 : RayRectangle := box_000101001110.half false false

private theorem check_0001010011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011100 :=
  adaptiveCornerCheck_omitted (r:=box_0001010011100) (main:=1) ![⟨(8438786884725,8438786884738),
    (9440428223900,9440428223913),
    (9344872755736,9344872755750)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(613537095697,613537095711),
    (3756064194031,3756064194101),
    (3376097236044,3376097236114)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001010011101 : RayRectangle := box_000101001110.half false true

private def pw147 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (2949743/16777216:ℚ) (635997192437,635997192452) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (16581231/16777216:ℚ) (9815484379483,9815484379487) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (15138193/16777216:ℚ) (8496459451369,8496459451381) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (4784751/16777216:ℚ) (1369040997237,1369040997258) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw147,pw137,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5089477/33554432:ℚ) (503261941808,503261941821) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (33401029/33554432:ℚ) (9927636181365,9927636181368) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (30037819/33554432:ℚ) (8390592557942,8390592557955) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (8759493/33554432:ℚ) (1189973969445,1189973969465) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw147,pw152,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower qLo qHi (4868265/33554432:ℚ) (469035791266,469035791278) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (33179817/33554432:ℚ) (9823627203442,9823627203446) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (29734743/33554432:ℚ) (8256806936322,8256806936336) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (9062569/33554432:ℚ) (1255888524400,1255888524421) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw152,![pw157,pw158,pw159,pw160]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (-57/64:ℚ) (-7/8:ℚ) pw16.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((-57/64:ℚ):ℝ) ((-7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw161 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap18Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-5/32:ℚ) pw161.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-5/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw161 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010011101 : Fin 3 → ℚ := ![(3347/16384:ℚ), (740863/2097152:ℚ), (-141853/524288:ℚ)]

private def mixed_0001010011101 : ℚ := (631/2048:ℚ)

private def form_0001010011101 : CornerBilinear := cornerBilinearOf 1 shift_0001010011101 mixed_0001010011101

private theorem check_0001010011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010011101) (cross:=mixed_0001010011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010011101) (ps:=profiles) box_0001010011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw22,pw134,pw99] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_000101001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001110 :=
  adaptiveCornerCheck_split box_000101001110 false check_0001010011100 check_0001010011101

private def box_000101001111 : RayRectangle := box_00010100111.half true true

private theorem check_000101001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001111 :=
  adaptiveCornerCheck_omitted (r:=box_000101001111) (main:=1) ![⟨(8322777298077,8322777298090),
    (9440428223900,9440428223913),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(446386514298,446386514310),
    (3376097236044,3376097236114),
    (2962962962958,2962962963027)⟩,⟨(1111111111109,1111111111128),
    (4761456152524,4761456152591),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100111 :=
  adaptiveCornerCheck_split box_00010100111 true check_000101001110 check_000101001111

private theorem check_0001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010011 :=
  adaptiveCornerCheck_split box_0001010011 false check_00010100110 check_00010100111

private theorem check_000101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101001 :=
  adaptiveCornerCheck_split box_000101001 true check_0001010010 check_0001010011

private theorem check_00010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010100 :=
  adaptiveCornerCheck_split box_00010100 false check_000101000 check_000101001

private def box_00010101 : RayRectangle := box_0001010.half false true

private def box_000101010 : RayRectangle := box_00010101.half false false

private def box_0001010100 : RayRectangle := box_000101010.half true false

private def pw162 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (6414905/33554432:ℚ) (726289692217,726289692232) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (31580729/33554432:ℚ) (9083882715297,9083882715306) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (29236679/33554432:ℚ) (8038677535847,8038677535862) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (12706361/33554432:ℚ) (2145733701107,2145733701132) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw162,pw42,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (598275/4194304:ℚ) (456566058379,456566058391) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (4006147/4194304:ℚ) (9298371746751,9298371746759) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3596029/4194304:ℚ) (7835492629371,7835492629387) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (1384707/4194304:ℚ) (1726451377156,1726451377179) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw162,pw137,![pw167,pw168,pw169,pw170]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((-7/8:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_0001010100 : Fin 3 → ℚ := ![(52625/262144:ℚ), (5782313/16777216:ℚ), (-357075/1048576:ℚ)]

private def mixed_0001010100 : ℚ := (8579/32768:ℚ)

private def form_0001010100 : CornerBilinear := cornerBilinearOf 1 shift_0001010100 mixed_0001010100

private theorem check_0001010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010100) (cross:=mixed_0001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010100) (ps:=profiles) box_0001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt27 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw22,pw19,pw171] (by decide +kernel) (gx:=gap19Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_0001010101 : RayRectangle := box_000101010.half true true

private def pw172 := cornerPower qLo qHi (1018413/8388608:ℚ) (353626892522,353626892533) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (8358445/8388608:ℚ) (9943069313673,9943069313677) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (7370195/8388608:ℚ) (8145313362331,8145313362345) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2066989/8388608:ℚ) (1085888698087,1085888698106) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (1605305/16777216:ℚ) (242474410875,242474410884) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (16285369/16777216:ℚ) (9539347090446,9539347090452) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (14123335/16777216:ℚ) (7611536374935,7611536374952) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (4751033/16777216:ℚ) (1353781473400,1353781473422) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw162,pw17,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap20Cap : ℚ := cornerBlendUpper qHi (-3/16:ℚ) (-1/8:ℚ) pw180.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001010101 : Fin 3 → ℚ := ![(119275/524288:ℚ), (1576577/4194304:ℚ), (-91205/524288:ℚ)]

private def mixed_0001010101 : ℚ := (6627/16384:ℚ)

private def form_0001010101 : CornerBilinear := cornerBilinearOf 1 shift_0001010101 mixed_0001010101

private theorem check_0001010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001010101) (cross:=mixed_0001010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001010101) (ps:=profiles) box_0001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw22,pw134,pw136] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_000101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101010 :=
  adaptiveCornerCheck_split box_000101010 true check_0001010100 check_0001010101

private def box_000101011 : RayRectangle := box_00010101.half false true

private def pw181 := cornerPower qLo qHi (1183361/16777216:ℚ) (149538491003,149538491010) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (15863425/16777216:ℚ) (9150589183192,9150589183200) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (13496703/16777216:ℚ) (7083263513626,7083263513645) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (5377665/16777216:ℚ) (1647511972596,1647511972619) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw181,pw182,pw183,pw184]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw180.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101011 : Fin 3 → ℚ := ![(261085/1048576:ℚ), (1636537/4194304:ℚ), (-186991/1048576:ℚ)]

private def mixed_000101011 : ℚ := (56397/131072:ℚ)

private def form_000101011 : CornerBilinear := cornerBilinearOf 1 shift_000101011 mixed_000101011

private theorem check_000101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101011) (cross:=mixed_000101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101011) (ps:=profiles) box_000101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt34 pt21 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw22,pw16,pw67] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_00010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010101 :=
  adaptiveCornerCheck_split box_00010101 false check_000101010 check_000101011

private theorem check_0001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001010 :=
  adaptiveCornerCheck_split box_0001010 false check_00010100 check_00010101

private def box_0001011 : RayRectangle := box_000101.half true true

private def box_00010110 : RayRectangle := box_0001011.half false false

private def box_000101100 : RayRectangle := box_00010110.half true false

private def box_0001011000 : RayRectangle := box_000101100.half false false

private theorem check_0001011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011001 : RayRectangle := box_000101100.half false true

private theorem check_0001011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011001 :=
  adaptiveCornerCheck_omitted (r:=box_0001011001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (2962962962958,2962962963027),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101100 :=
  adaptiveCornerCheck_split box_000101100 false check_0001011000 check_0001011001

private def box_000101101 : RayRectangle := box_00010110.half true true

private def box_0001011010 : RayRectangle := box_000101101.half false false

private theorem check_0001011010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011010 :=
  adaptiveCornerCheck_omitted (r:=box_0001011010) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011011 : RayRectangle := box_000101101.half false true

private theorem check_0001011011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011011 :=
  adaptiveCornerCheck_omitted (r:=box_0001011011) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (1975308641971,1975308642033),
    (0,0)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_000101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101101 :=
  adaptiveCornerCheck_split box_000101101 false check_0001011010 check_0001011011

private theorem check_00010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010110 :=
  adaptiveCornerCheck_split box_00010110 true check_000101100 check_000101101

private def box_00010111 : RayRectangle := box_0001011.half false true

private def box_000101110 : RayRectangle := box_00010111.half true false

private def box_0001011100 : RayRectangle := box_000101110.half false false

private def box_00010111000 : RayRectangle := box_0001011100.half false false

private def box_000101110000 : RayRectangle := box_00010111000.half true false

private def box_0001011100000 : RayRectangle := box_000101110000.half false false

private theorem check_0001011100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100000 :=
  adaptiveCornerCheck_omitted (r:=box_0001011100000) (main:=1) ![⟨(7978319795984,7978319795999),
    (9248618931175,9248618931191),
    (9151649036351,9151649036368)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(299723761657,299723761667),
    (2962962962958,2962962963027),
    (2504042796019,2504042796085)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011100001 : RayRectangle := box_000101110000.half false true

private def pw185 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (3856435/33554432:ℚ) (324210062377,324210062388) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (33216563/33554432:ℚ) (9840876348725,9840876348729) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (29173709/33554432:ℚ) (8011253238893,8011253238908) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (8575027/33554432:ℚ) (1150500739376,1150500739396) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw185,pw17,![pw186,pw187,pw188,pw189]⟩

private def pw190 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1540935/16777216:ℚ) (227245868343,227245868352) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (16745287/16777216:ℚ) (9969853108225,9969853108228) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (14449849/16777216:ℚ) (7892321011888,7892321011904) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (3900231/16777216:ℚ) (990195386225,990195386243) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw185,pw190,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (3640137/33554432:ℚ) (295865410778,295865410788) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (33000265/33554432:ℚ) (9739503442306,9739503442311) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (28865719/33554432:ℚ) (7877618497134,7877618497150) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (8883017/33554432:ℚ) (1216680220463,1216680220483) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw195,pw17,![pw196,pw197,pw198,pw199]⟩

private def pw200 := cornerPower qLo qHi (1435117/16777216:ℚ) (203013721599,203013721608) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16639469/16777216:ℚ) (9870181706789,9870181706793) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (14293523/16777216:ℚ) (7757420627011,7757420627027) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4056557/16777216:ℚ) (1053833146110,1053833146129) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw195,pw190,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (-55/64:ℚ) (-27/32:ℚ) pw204.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((-55/64:ℚ):ℝ) ((-27/32:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw204 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw205 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-3/32:ℚ) pw205.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw205 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw206 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_0001011100001 : Fin 3 → ℚ := ![(32247/131072:ℚ), (6664641/16777216:ℚ), (6133/524288:ℚ)]

private def mixed_0001011100001 : ℚ := (2331/4096:ℚ)

private def form_0001011100001 : CornerBilinear := cornerBilinearOf 1 shift_0001011100001 mixed_0001011100001

private theorem check_0001011100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011100001) (cross:=mixed_0001011100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011100001) (ps:=profiles) box_0001011100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw22,pw16,pw206] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_000101110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110000 :=
  adaptiveCornerCheck_split box_000101110000 false check_0001011100000 check_0001011100001

private def box_000101110001 : RayRectangle := box_00010111000.half true true

private theorem check_000101110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110001 :=
  adaptiveCornerCheck_omitted (r:=box_000101110001) (main:=1) ![⟨(7864698390614,7864698390629),
    (9248618931175,9248618931191),
    (9053944576526,9053944576545)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(175838397709,175838397717),
    (2504042796019,2504042796085),
    (1975308641971,1975308642033)⟩,⟨(899171284973,899171284991),
    (4444444444440,4444444444509),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111000 :=
  adaptiveCornerCheck_split box_00010111000 true check_000101110000 check_000101110001

private def box_00010111001 : RayRectangle := box_0001011100.half false true

private def box_000101110010 : RayRectangle := box_00010111001.half true false

private def pw207 := cornerPower qLo qHi (153203/2097152:ℚ) (158091248607,158091248614) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2053747/2097152:ℚ) (9673949992870,9673949992876) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (1747341/2097152:ℚ) (7488385076048,7488385076066) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (546419/2097152:ℚ) (1186361046337,1186361046357) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw162,pw190,![pw207,pw208,pw209,pw210]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (-27/32:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((-27/32:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101110010 : Fin 3 → ℚ := ![(136925/524288:ℚ), (1719735/4194304:ℚ), (2437/32768:ℚ)]

private def mixed_000101110010 : ℚ := (10541/16384:ℚ)

private def form_000101110010 : CornerBilinear := cornerBilinearOf 1 shift_000101110010 mixed_000101110010

private theorem check_000101110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101110010) (cross:=mixed_000101110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101110010) (ps:=profiles) box_000101110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt34 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw22,pw16,pw99] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_000101110011 : RayRectangle := box_00010111001.half true true

private def box_0001011100110 : RayRectangle := box_000101110011.half false false

private def box_00010111001100 : RayRectangle := box_0001011100110.half true false

private theorem check_00010111001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001100 :=
  adaptiveCornerCheck_omitted (r:=box_00010111001100) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(204512365231,204512365239),
    (2504042796019,2504042796085),
    (2250731490695,2250731490759)⟩,⟨(1111111111109,1111111111128),
    (4604886430369,4604886430437),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111001101 : RayRectangle := box_0001011100110.half true true

private theorem check_00010111001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001101 :=
  adaptiveCornerCheck_omitted (r:=box_00010111001101) (main:=1) ![⟨(7527459094576,7527459094594),
    (9053944576526,9053944576545),
    (8955486226506,8955486226527)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(148795504765,148795504772),
    (2250731490695,2250731490759),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100110 :=
  adaptiveCornerCheck_split box_0001011100110 true check_00010111001100 check_00010111001101

private def box_0001011100111 : RayRectangle := box_000101110011.half false true

private def pw211 := cornerPower qLo qHi (53/64:ℚ) (7416262031325,7416262031343) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2659979/33554432:ℚ) (179953237082,179953237090) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (33068683/33554432:ℚ) (9771527174869,9771527174873) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (28273013/33554432:ℚ) (7622790396041,7622790396058) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (8427147/33554432:ℚ) (1119212693102,1119212693121) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw211,pw190,![pw212,pw213,pw214,pw215]⟩

private def pw216 := cornerPower qLo qHi (1920227/33554432:ℚ) (107361071522,107361071528) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (33377507/33554432:ℚ) (9916557456615,9916557456618) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (27964189/33554432:ℚ) (7491243645273,7491243645291) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7687395/33554432:ℚ) (967543383471,967543383489) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw211,pw15,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower qLo qHi (214913/4194304:ℚ) (90109130368,90109130374) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (4147073/4194304:ℚ) (9822110117425,9822110117429) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (3455103/4194304:ℚ) (7354410911366,7354410911384) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (1001345/4194304:ℚ) (1032838923519,1032838923538) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw162,pw15,![pw220,pw221,pw222,pw223]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (-53/64:ℚ) (-13/16:ℚ) pw50.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((-53/64:ℚ):ℝ) ((-13/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw50 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw224 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (-3/32:ℚ) (-1/16:ℚ) pw224.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((-3/32:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011100111 : Fin 3 → ℚ := ![(76837/262144:ℚ), (1849167/4194304:ℚ), (24795/65536:ℚ)]

private def mixed_0001011100111 : ℚ := (61/64:ℚ)

private def form_0001011100111 : CornerBilinear := cornerBilinearOf 1 shift_0001011100111 mixed_0001011100111

private theorem check_0001011100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011100111) (cross:=mixed_0001011100111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011100111) (ps:=profiles) box_0001011100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw22,pw204,pw206] (by decide +kernel) (gx:=gap26Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private theorem check_000101110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110011 :=
  adaptiveCornerCheck_split box_000101110011 false check_0001011100110 check_0001011100111

private theorem check_00010111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111001 :=
  adaptiveCornerCheck_split box_00010111001 true check_000101110010 check_000101110011

private theorem check_0001011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011100 :=
  adaptiveCornerCheck_split box_0001011100 false check_00010111000 check_00010111001

private def box_0001011101 : RayRectangle := box_000101110.half false true

private def pw225 := cornerPower qLo qHi (946373/33554432:ℚ) (34978674257,34978674261) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (32403653/33554432:ℚ) (9461901813642,9461901813649) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (26316603/33554432:ℚ) (6803848859378,6803848859399) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (9334981/33554432:ℚ) (1316245979254,1316245979275) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw225,pw226,pw227,pw228]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw224.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011101 : Fin 3 → ℚ := ![(173301/524288:ℚ), (61559/131072:ℚ), (479711/1048576:ℚ)]

private def mixed_0001011101 : ℚ := (70957/65536:ℚ)

private def form_0001011101 : CornerBilinear := cornerBilinearOf 1 shift_0001011101 mixed_0001011101

private theorem check_0001011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011101) (cross:=mixed_0001011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011101) (ps:=profiles) box_0001011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt43 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw22,pw204,pw136] (by decide +kernel) (gx:=gap21Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_000101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101110 :=
  adaptiveCornerCheck_split box_000101110 false check_0001011100 check_0001011101

private def box_000101111 : RayRectangle := box_00010111.half true true

private def box_0001011110 : RayRectangle := box_000101111.half false false

private def box_00010111100 : RayRectangle := box_0001011110.half true false

private theorem check_00010111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111100 :=
  adaptiveCornerCheck_omitted (r:=box_00010111100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1975308641971,1975308642033),
    (1316872427980,1316872428031)⟩,⟨(799522910413,799522910430),
    (4444444444440,4444444444509),
    (3376097236044,3376097236114)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111101 : RayRectangle := box_0001011110.half true true

private theorem check_00010111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111101 :=
  adaptiveCornerCheck_omitted (r:=box_00010111101) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(13717421123,13717421127),
    (1316872427980,1316872428031),
    (0,0)⟩,⟨(613537095697,613537095711),
    (4110497302741,4110497302810),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0001011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011110 :=
  adaptiveCornerCheck_split box_0001011110 true check_00010111100 check_00010111101

private def box_0001011111 : RayRectangle := box_000101111.half false true

private def box_00010111110 : RayRectangle := box_0001011111.half true false

private def box_000101111100 : RayRectangle := box_00010111110.half false false

private def box_0001011111000 : RayRectangle := box_000101111100.half true false

private def pw229 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (1367185/33554432:ℚ) (62664963272,62664963277) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (33348753/33554432:ℚ) (9903020693085,9903020693088) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (27468655/33554432:ℚ) (7281937576125,7281937576143) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (7658641/33554432:ℚ) (961813670245,961813670263) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw162,pw229,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (662855/16777216:ℚ) (59678784371,59678784376) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (16391495/16777216:ℚ) (9638063208247,9638063208253) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (13492921/16777216:ℚ) (7080117861977,7080117861997) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4332871/16777216:ℚ) (1169851108214,1169851108233) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw234,pw15,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (246721/8388608:ℚ) (37381406026,37381406031) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (8242113/8388608:ℚ) (9724626265705,9724626265709) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (6700095/8388608:ℚ) (7003151003904,7003151003923) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (2081729/8388608:ℚ) (1098187636004,1098187636023) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw234,pw229,![pw239,pw240,pw241,pw242]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (-13/16:ℚ) (-25/32:ℚ) pw34.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((-13/16:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw243 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-3/64:ℚ) pw243.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-3/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111000 : Fin 3 → ℚ := ![(91933/262144:ℚ), (514817/1048576:ℚ), (255643/262144:ℚ)]

private def mixed_0001011111000 : ℚ := (13293/8192:ℚ)

private def form_0001011111000 : CornerBilinear := cornerBilinearOf 1 shift_0001011111000 mixed_0001011111000

private theorem check_0001011111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111000) (cross:=mixed_0001011111000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111000) (ps:=profiles) box_0001011111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw204,pw206] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_0001011111001 : RayRectangle := box_000101111100.half true true

private def box_00010111110010 : RayRectangle := box_0001011111001.half false false

private theorem check_00010111110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110010 :=
  adaptiveCornerCheck_omitted (r:=box_00010111110010) (main:=1) ![⟨(7086352276654,7086352276674),
    (8856253776909,8856253776931),
    (8756226075852,8756226075877)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(58612799235,58612799240),
    (1669361864012,1669361864069),
    (1316872427980,1316872428031)⟩,⟨(1003074095170,1003074095188),
    (4444444444440,4444444444509),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00010111110011 : RayRectangle := box_0001011111001.half false true

private def pw244 := cornerPower qLo qHi (51/64:ℚ) (6977617654195,6977617654214) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (1175017/33554432:ℚ) (49290246200,49290246205) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (33156585/33554432:ℚ) (9812727504064,9812727504068) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (27136535/33554432:ℚ) (7142883908653,7142883908672) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (7990761/33554432:ℚ) (1028755082687,1028755082706) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw244,pw229,![pw245,pw246,pw247,pw248]⟩

private def pw249 := cornerPower qLo qHi (421743/16777216:ℚ) (29146059423,29146059427) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (16674671/16777216:ℚ) (9903297913122,9903297913125) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (13471889/16777216:ℚ) (7062634055519,7062634055539) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3829615/16777216:ℚ) (961930912264,961930912282) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw244,pw66,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (166309/8388608:ℚ) (20006302358,20006302362) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (8292773/8388608:ℚ) (9819533193347,9819533193351) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (6649435/8388608:ℚ) (6919410763715,6919410763735) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (2001317/8388608:ℚ) (1031716850048,1031716850066) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw234,pw66,![pw253,pw254,pw255,pw256]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (-51/64:ℚ) (-25/32:ℚ) pw34.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((-51/64:ℚ):ℝ) ((-25/32:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw34 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw257 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (-3/64:ℚ) (-1/32:ℚ) pw257.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((-3/64:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00010111110011 : Fin 3 → ℚ := ![(25915/65536:ℚ), (2218739/4194304:ℚ), (217323/131072:ℚ)]

private def mixed_00010111110011 : ℚ := (9883/4096:ℚ)

private def form_00010111110011 : CornerBilinear := cornerBilinearOf 1 shift_00010111110011 mixed_00010111110011

private theorem check_00010111110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00010111110011) (cross:=mixed_00010111110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00010111110011) (ps:=profiles) box_00010111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt49 pt47 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw50,pw108] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_0001011111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111001 :=
  adaptiveCornerCheck_split box_0001011111001 false check_00010111110010 check_00010111110011

private theorem check_000101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111100 :=
  adaptiveCornerCheck_split box_000101111100 true check_0001011111000 check_0001011111001

private def box_000101111101 : RayRectangle := box_00010111110.half false true

private def pw258 := cornerPower qLo qHi (166541/16777216:ℚ) (6683518196,6683518199) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (16419469/16777216:ℚ) (9664146442454,9664146442460) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (12940659/16777216:ℚ) (6626345505684,6626345505706) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (4360845/16777216:ℚ) (1181844636954,1181844636974) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw66,![pw258,pw259,pw260,pw261]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (-25/32:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((-25/32:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap34Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw257.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000101111101 : Fin 3 → ℚ := ![(239317/524288:ℚ), (9657703/16777216:ℚ), (1043389/524288:ℚ)]

private def mixed_000101111101 : ℚ := (47183/16384:ℚ)

private def form_000101111101 : CornerBilinear := cornerBilinearOf 1 shift_000101111101 mixed_000101111101

private theorem check_000101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000101111101) (cross:=mixed_000101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000101111101) (ps:=profiles) box_000101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt44 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw50,pw206] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_00010111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111110 :=
  adaptiveCornerCheck_split box_00010111110 false check_000101111100 check_000101111101

private def box_00010111111 : RayRectangle := box_0001011111.half true true

private def box_000101111110 : RayRectangle := box_00010111111.half true false

private def box_0001011111100 : RayRectangle := box_000101111110.half false false

private theorem check_0001011111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111100 :=
  adaptiveCornerCheck_omitted (r:=box_0001011111100) (main:=1) ![⟨(6977617654195,6977617654214),
    (8856253776909,8856253776931),
    (8655380965571,8655380965596)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (1316872427980,1316872428031),
    (877914951986,877914952028)⟩,⟨(950598675321,950598675339),
    (4444444444440,4444444444509),
    (3936112789734,3936112789804)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0001011111101 : RayRectangle := box_000101111110.half false true

private def pw262 := cornerPower qLo qHi (368729/33554432:ℚ) (7852192679,7852192683) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (33398873/33554432:ℚ) (9926620527898,9926620527901) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (26369959/33554432:ℚ) (6825725693324,6825725693344) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (7708761/33554432:ℚ) (971809043398,971809043417) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw234,pw65,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (11005/4194304:ℚ) (811149795,811149798) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (4139773/4194304:ℚ) (9794720796649,9794720796654) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3200259/4194304:ℚ) (6513387009778,6513387009800) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1059581/4194304:ℚ) (1129650515648,1129650515667) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw3,pw65,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw270.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0001011111101 : Fin 3 → ℚ := ![(36883/65536:ℚ), (5559419/8388608:ℚ), (626131/131072:ℚ)]

private def mixed_0001011111101 : ℚ := (51465/8192:ℚ)

private def form_0001011111101 : CornerBilinear := cornerBilinearOf 1 shift_0001011111101 mixed_0001011111101

private theorem check_0001011111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001011111101) (cross:=mixed_0001011111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001011111101) (ps:=profiles) box_0001011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw50,pw206] (by decide +kernel) (gx:=gap33Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private theorem check_000101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111110 :=
  adaptiveCornerCheck_split box_000101111110 false check_0001011111100 check_0001011111101

private def box_000101111111 : RayRectangle := box_00010111111.half true true

private theorem check_000101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111111 :=
  adaptiveCornerCheck_omitted (r:=box_000101111111) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(4572473707,4572473710),
    (877914951986,877914952028),
    (0,0)⟩,⟨(950598675321,950598675339),
    (4604886430369,4604886430437),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00010111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111111 :=
  adaptiveCornerCheck_split box_00010111111 true check_000101111110 check_000101111111

private theorem check_0001011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011111 :=
  adaptiveCornerCheck_split box_0001011111 true check_00010111110 check_00010111111

private theorem check_000101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101111 :=
  adaptiveCornerCheck_split box_000101111 false check_0001011110 check_0001011111

private theorem check_00010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010111 :=
  adaptiveCornerCheck_split box_00010111 true check_000101110 check_000101111

private theorem check_0001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001011 :=
  adaptiveCornerCheck_split box_0001011 false check_00010110 check_00010111

private theorem check_000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000101 :=
  adaptiveCornerCheck_split box_000101 true check_0001010 check_0001011

private theorem check_00010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00010 :=
  adaptiveCornerCheck_split box_00010 true check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half false true

private def box_000110 : RayRectangle := box_00011.half true false

private def pw271 := cornerPower qLo qHi (2028619/33554432:ℚ) (117123729044,117123729050) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (27194443/33554432:ℚ) (7167057860481,7167057860500) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (23137205/33554432:ℚ) (5547856810898,5547856810923) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (18805835/33554432:ℚ) (3994382553083,3994382553110) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw23,pw42,![pw271,pw272,pw273,pw274]⟩

private def shift_000110 : Fin 3 → ℚ := ![(1357187/4194304:ℚ), (7000225/16777216:ℚ), (-79913/524288:ℚ)]

private def mixed_000110 : ℚ := (162221/262144:ℚ)

private def form_000110 : CornerBilinear := cornerBilinearOf 1 shift_000110 mixed_000110

private theorem check_000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000110) (cross:=mixed_000110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000110) (ps:=profiles) box_000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt21 pt9 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw19,pw134,pw18] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_000111 : RayRectangle := box_00011.half true true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw275 := cornerPower qLo qHi (308329/33554432:ℚ) (5913581427,5913581430) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (29051799/33554432:ℚ) (7958258140228,7958258140243) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (21279849/33554432:ℚ) (4858743553346,4858743553373) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16468887/33554432:ℚ) (3236762605643,3236762605670) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw275,pw276,pw277,pw278]⟩

private def shift_0001110 : Fin 3 → ℚ := ![(2330203/4194304:ℚ), (10403737/16777216:ℚ), (172763/262144:ℚ)]

private def mixed_0001110 : ℚ := (405475/262144:ℚ)

private def form_0001110 : CornerBilinear := cornerBilinearOf 1 shift_0001110 mixed_0001110

private theorem check_0001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001110) (cross:=mixed_0001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001110) (ps:=profiles) box_0001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt35 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw20,pw204,pw89] (by decide +kernel) (gx:=gap2Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0001111 : RayRectangle := box_000111.half true true

private def box_00011110 : RayRectangle := box_0001111.half false false

private def box_000111100 : RayRectangle := box_00011110.half true false

private def pw279 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (196327/8388608:ℚ) (26024716461,26024716465) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (7536359/8388608:ℚ) (8438288203723,8438288203735) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (6095129/8388608:ℚ) (6027741351473,6027741351497) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (3342055/8388608:ℚ) (2325562630800,2325562630826) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw279,pw17,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (159719/33554432:ℚ) (2084940630,2084940633) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (31297561/33554432:ℚ) (8955125769629,8955125769638) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (23228391/33554432:ℚ) (5582551384570,5582551384594) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (12423193/33554432:ℚ) (2070438221895,2070438221920) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw279,pw15,![pw284,pw285,pw286,pw287]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) pw113.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_000111100 : Fin 3 → ℚ := ![(733191/1048576:ℚ), (3129655/4194304:ℚ), (2480159/1048576:ℚ)]

private def mixed_000111100 : ℚ := (237661/65536:ℚ)

private def form_000111100 : CornerBilinear := cornerBilinearOf 1 shift_000111100 mixed_000111100

private theorem check_000111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111100) (cross:=mixed_000111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111100) (ps:=profiles) box_000111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt44 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw20,pw50,pw171] (by decide +kernel) (gx:=gap36Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_000111101 : RayRectangle := box_00011110.half true true

private def box_0001111010 : RayRectangle := box_000111101.half false false

private def box_00011110100 : RayRectangle := box_0001111010.half true false

private def pw288 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (263401/33554432:ℚ) (4607273272,4607273275) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (31720681/33554432:ℚ) (9147769299703,9147769299711) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (24902423/33554432:ℚ) (6233532435749,6233532435771) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (10749161/33554432:ℚ) (1646014476387,1646014476410) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw288,pw15,![pw289,pw290,pw291,pw292]⟩

private def pw293 := cornerPower qLo qHi (96359/33554432:ℚ) (935946468,935946471) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (32409497/33554432:ℚ) (9464606622441,9464606622447) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (24213607/33554432:ℚ) (5962467511274,5962467511298) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (10389401/33554432:ℚ) (1559557788065,1559557788088) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw288,pw66,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-11/16:ℚ) pw297.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110100 : Fin 3 → ℚ := ![(436333/524288:ℚ), (14386087/16777216:ℚ), (2953369/524288:ℚ)]

private def mixed_00011110100 : ℚ := (253531/32768:ℚ)

private def form_00011110100 : CornerBilinear := cornerBilinearOf 1 shift_00011110100 mixed_00011110100

private theorem check_00011110100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110100) (cross:=mixed_00011110100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110100) (ps:=profiles) box_00011110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt51 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw50,pw136] (by decide +kernel) (gx:=gap37Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private def box_00011110101 : RayRectangle := box_0001111010.half true true

private def box_000111101010 : RayRectangle := box_00011110101.half true false

private def pw298 := cornerPower qLo qHi (173435/16777216:ℚ) (7127302030,7127302033) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (16341637/16777216:ℚ) (9591639658147,9591639658152) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (11969915/16777216:ℚ) (5855969467903,5855969467927) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (5069445/16777216:ℚ) (1500378092676,1500378092698) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw288,pw65,![pw298,pw299,pw300,pw301]⟩

private def shift_000111101010 : Fin 3 → ℚ := ![(608197/1048576:ℚ), (5667833/8388608:ℚ), (-24263/131072:ℚ)]

private def mixed_000111101010 : ℚ := (-5469/16384:ℚ)

private def form_000111101010 : CornerBilinear := cornerBilinearOf 1 shift_000111101010 mixed_000111101010

private theorem check_000111101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000111101010) (cross:=mixed_000111101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000111101010) (ps:=profiles) box_000111101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw34,pw99] (by decide +kernel) (gx:=gap37Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel) hx hy)

private def box_000111101011 : RayRectangle := box_00011110101.half true true

private def box_0001111010110 : RayRectangle := box_000111101011.half false false

private def box_00011110101100 : RayRectangle := box_0001111010110.half true false

private def pw302 := cornerPower qLo qHi (7349/33554432:ℚ) (15841466,15841469) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33299637/33554432:ℚ) (9879913727799,9879913727803) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (25420619/33554432:ℚ) (6440371886099,6440371886121) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (8395957/33554432:ℚ) (1112654324852,1112654324872) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw133,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (34145/16777216:ℚ) (542304701,542304705) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (16480927/16777216:ℚ) (9721541797882,9721541797887) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (12354913/16777216:ℚ) (6157293547648,6157293547671) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (4684447/16777216:ℚ) (1323832974386,1323832974407) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw306,pw65,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (178199/33554432:ℚ) (2480027907,2480027910) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (33114089/33554432:ℚ) (9792801320426,9792801320430) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (24557591/33554432:ℚ) (6097277177947,6097277177970) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (9258985/33554432:ℚ) (1299302724228,1299302724249) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw306,pw133,![pw311,pw312,pw313,pw314]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-23/32:ℚ) pw32.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw315 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw316 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (-1/64:ℚ) (-1/128:ℚ) pw316.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110101100 : Fin 3 → ℚ := ![(154761/262144:ℚ), (5774745/8388608:ℚ), (-650851/131072:ℚ)]

private def mixed_00011110101100 : ℚ := (-14609/2048:ℚ)

private def form_00011110101100 : CornerBilinear := cornerBilinearOf 1 shift_00011110101100 mixed_00011110101100

private theorem check_00011110101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110101100) (cross:=mixed_00011110101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110101100) (ps:=profiles) box_00011110101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw34,pw206] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel) hx hy)

private def box_00011110101101 : RayRectangle := box_0001111010110.half true true

private def pw317 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (43247/33554432:ℚ) (262896632,262896635) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (33511185/33554432:ℚ) (9979579737943,9979579737946) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (25209071/33554432:ℚ) (6355630970173,6355630970195) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (8345361/33554432:ℚ) (1102045715832,1102045715852) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw317,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (19207/2097152:ℚ) (5882695774,5882695778) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (2077945/2097152:ℚ) (9855228784419,9855228784423) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (1526535/2097152:ℚ) (6045009541269,6045009541293) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (570617/2097152:ℚ) (1270703281214,1270703281234) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw306,pw317,![pw322,pw323,pw324,pw325]⟩

private def gap40Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap40 : MomentBlendGap criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011110101101 : Fin 3 → ℚ := ![(260223/524288:ℚ), (10396409/16777216:ℚ), (-450983/32768:ℚ)]

private def mixed_00011110101101 : ℚ := (-78517/4096:ℚ)

private def form_00011110101101 : CornerBilinear := cornerBilinearOf 1 shift_00011110101101 mixed_00011110101101

private theorem check_00011110101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011110101101) (cross:=mixed_00011110101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011110101101) (ps:=profiles) box_00011110101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw34,pw206] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel) hx hy)

private theorem check_0001111010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010110 :=
  adaptiveCornerCheck_split box_0001111010110 true check_00011110101100 check_00011110101101

private def box_0001111010111 : RayRectangle := box_000111101011.half false true

private def pw326 := cornerPower qLo qHi (644577/33554432:ℚ) (19030550615,19030550619) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (32909855/33554432:ℚ) (9697245672263,9697245672268) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (23713249/33554432:ℚ) (5768367321124,5768367321149) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (9841183/33554432:ℚ) (1431154038856,1431154038877) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw288,pw317,![pw326,pw327,pw328,pw329]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (-23/32:ℚ) (-11/16:ℚ) pw297.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((-23/32:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := 4*(pw133.cert.values.hi)

private theorem gap42 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111010111 : Fin 3 → ℚ := ![(187023/524288:ℚ), (8712809/16777216:ℚ), (-1326633/262144:ℚ)]

private def mixed_0001111010111 : ℚ := (-58685/8192:ℚ)

private def form_0001111010111 : CornerBilinear := cornerBilinearOf 1 shift_0001111010111 mixed_0001111010111

private theorem check_0001111010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111010111) (cross:=mixed_0001111010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111010111) (ps:=profiles) box_0001111010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt65 pt60 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw18,pw99] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel) hx hy)

private theorem check_000111101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101011 :=
  adaptiveCornerCheck_split box_000111101011 false check_0001111010110 check_0001111010111

private theorem check_00011110101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110101 :=
  adaptiveCornerCheck_split box_00011110101 true check_000111101010 check_000111101011

private theorem check_0001111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111010 :=
  adaptiveCornerCheck_split box_0001111010 true check_00011110100 check_00011110101

private def box_0001111011 : RayRectangle := box_000111101.half false true

private def pw330 := cornerPower qLo qHi (88637/2097152:ℚ) (66410686679,66410686684) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (2008515/2097152:ℚ) (9338439265226,9338439265234) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (1399357/2097152:ℚ) (5266473394150,5266473394176) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (697795/2097152:ℚ) (1748006980661,1748006980684) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw279,pw317,![pw330,pw331,pw332,pw333]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-5/8:ℚ) pw113.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap44 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0001111011 : Fin 3 → ℚ := ![(274961/1048576:ℚ), (3811437/8388608:ℚ), (-3714847/1048576:ℚ)]

private def mixed_0001111011 : ℚ := (-350495/65536:ℚ)

private def form_0001111011 : CornerBilinear := cornerBilinearOf 1 shift_0001111011 mixed_0001111011

private theorem check_0001111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001111011) (cross:=mixed_0001111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001111011) (ps:=profiles) box_0001111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt66 pt57 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw18,pw82] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel) hx hy)

private theorem check_000111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111101 :=
  adaptiveCornerCheck_split box_000111101 false check_0001111010 check_0001111011

private theorem check_00011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011110 :=
  adaptiveCornerCheck_split box_00011110 true check_000111100 check_000111101

private def box_00011111 : RayRectangle := box_0001111.half false true

private def pw334 := cornerPower qLo qHi (3167001/33554432:ℚ) (237275151947,237275151955) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (30387431/33554432:ℚ) (8545903878960,8545903878972) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (19944217/33554432:ℚ) (4384346044869,4384346044897) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (13610215/33554432:ℚ) (2392638681774,2392638681800) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw23,pw317,![pw334,pw335,pw336,pw337]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) pw31.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap46Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap46 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00011111 : Fin 3 → ℚ := ![(348343/2097152:ℚ), (6614979/16777216:ℚ), (-52847/32768:ℚ)]

private def mixed_00011111 : ℚ := (-163793/65536:ℚ)

private def form_00011111 : CornerBilinear := cornerBilinearOf 1 shift_00011111 mixed_00011111

private theorem check_00011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00011111) (cross:=mixed_00011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00011111) (ps:=profiles) box_00011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt67 pt55 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw20,pw18,pw31] (by decide +kernel) (gx:=gap45Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel) hx hy)

private theorem check_0001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001111 :=
  adaptiveCornerCheck_split box_0001111 false check_00011110 check_00011111

private theorem check_000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000111 :=
  adaptiveCornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00011 :=
  adaptiveCornerCheck_split box_00011 true check_000110 check_000111

private theorem check_0001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def box_0010000 : RayRectangle := box_001000.half true false

private def box_00100000 : RayRectangle := box_0010000.half false false

private def box_001000000 : RayRectangle := box_00100000.half true false

private def box_0010000000 : RayRectangle := box_001000000.half false false

private theorem check_0010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000000 :=
  adaptiveCornerCheck_omitted (r:=box_0010000000) (main:=1) ![⟨(9509246078619,9509246078626),
    (10000000000000,10000000000000),
    (9629511313651,9629511313660)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(0,0),
    (1975308641971,1975308642033),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000001 : RayRectangle := box_001000000.half false true

private theorem check_0010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000001 :=
  adaptiveCornerCheck_omitted (r:=box_0010000001) (main:=1) ![⟨(8555388077909,8555388077921),
    (9629511313651,9629511313660),
    (9248618931175,9248618931191)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(123456790122,123456790128),
    (2962962962958,2962962963027),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000000 :=
  adaptiveCornerCheck_split box_001000000 false check_0010000000 check_0010000001

private def box_001000001 : RayRectangle := box_00100000.half true true

private def pw338 := cornerPower qLo qHi (33005/16777216:ℚ) (513889004,513889007) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (17858797/16777216:ℚ) (11040879896154,11040879896164) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (15695635/16777216:ℚ) (8997660285090,8997660285100) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw338,pw339,pw340,pw338]⟩

private def pw341 := cornerPower qLo qHi (936759/33554432:ℚ) (34417148131,34417148135) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (36811977/33554432:ℚ) (11581843786293,11581843786308) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (30296887/33554432:ℚ) (8505579853493,8505579853506) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw341,pw342,pw343,pw341]⟩

private def pw344 := cornerPower qLo qHi (262041/8388608:ℚ) (41126638595,41126638600) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (8650855/8388608:ℚ) (10500006637187,10500006637193) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (7077785/8388608:ℚ) (7639089537906,7639089537923) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (786535/8388608:ℚ) (234802745300,234802745308) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (2517873/33554432:ℚ) (164955653170,164955653177) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (35230863/33554432:ℚ) (10803364498854,10803364498863) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (27683697/33554432:ℚ) (7372499167813,7372499167831) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1676431/33554432:ℚ) (86573809803,86573809809) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw348,pw349,pw350,pw351]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw224.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw224 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw352 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001000001 : Fin 3 → ℚ := ![(724959/1048576:ℚ), (12668123/16777216:ℚ), (-3689713/1048576:ℚ)]

private def mixed_001000001 : ℚ := (-116735/32768:ℚ)

private def form_001000001 : CornerBilinear := cornerBilinearOf 1 shift_001000001 mixed_001000001

private theorem check_001000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001000001) (cross:=mixed_001000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001000001) (ps:=profiles) box_001000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw352,pw19,pw180] (by decide +kernel) (gx:=gap0Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_00100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100000 :=
  adaptiveCornerCheck_split box_00100000 true check_001000000 check_001000001

private def box_00100001 : RayRectangle := box_0010000.half false true

private def box_001000010 : RayRectangle := box_00100001.half true false

private def box_0010000100 : RayRectangle := box_001000010.half false false

private theorem check_0010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000100 :=
  adaptiveCornerCheck_omitted (r:=box_0010000100) (main:=1) ![⟨(7639265736443,7639265736460),
    (9248618931175,9248618931191),
    (8856253776909,8856253776931)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(370370370368,370370370380),
    (3756064194031,3756064194101),
    (1975308641971,1975308642033)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010000101 : RayRectangle := box_001000010.half false true

private theorem check_0010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000101 :=
  adaptiveCornerCheck_omitted (r:=box_0010000101) (main:=1) ![⟨(6762016379352,6762016379372),
    (8856253776909,8856253776931),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(41152263373,41152263377),
    (0,0),
    (1975308641971,1975308642033)⟩,⟨(704262036380,704262036395),
    (4444444444440,4444444444509),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000010 :=
  adaptiveCornerCheck_split box_001000010 false check_0010000100 check_0010000101

private def box_001000011 : RayRectangle := box_00100001.half true true

private theorem check_001000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000011 :=
  adaptiveCornerCheck_omitted (r:=box_001000011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(234754012125,234754012134),
    (3756064194031,3756064194101),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100001 :=
  adaptiveCornerCheck_split box_00100001 true check_001000010 check_001000011

private theorem check_0010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010000 :=
  adaptiveCornerCheck_split box_0010000 false check_00100000 check_00100001

private def box_0010001 : RayRectangle := box_001000.half true true

private def box_00100010 : RayRectangle := box_0010001.half false false

private def pw353 := cornerPower qLo qHi (3943619/33554432:ℚ) (335903699490,335903699500) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (37999421/33554432:ℚ) (12179540615603,12179540615623) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (29109443/33554432:ℚ) (7983300196476,7983300196491) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw42,![pw353,pw354,pw355,pw353]⟩

private def pw356 := cornerPower qLo qHi (2872191/16777216:ℚ) (609699467674,609699467689) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (18099329/16777216:ℚ) (11277497816241,11277497816253) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (13357951/16777216:ℚ) (6968195593726,6968195593746) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (775039/16777216:ℚ) (76462215717,76462215722) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw7,pw42,![pw356,pw357,pw358,pw359]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw180.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw180 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw360 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_00100010 : Fin 3 → ℚ := ![(735687/2097152:ℚ), (7955597/16777216:ℚ), (-666725/524288:ℚ)]

private def mixed_00100010 : ℚ := (-219649/262144:ℚ)

private def form_00100010 : CornerBilinear := cornerBilinearOf 1 shift_00100010 mixed_00100010

private theorem check_00100010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100010) (cross:=mixed_00100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100010) (ps:=profiles) box_00100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw360,pw134,pw180] (by decide +kernel) (gx:=gap0Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private def box_00100011 : RayRectangle := box_0010001.half false true

private theorem check_00100011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100011 :=
  adaptiveCornerCheck_omitted (r:=box_00100011) (main:=1) ![⟨(7195706193738,7195706193757),
    (9248618931175,9248618931191),
    (8451144436577,8451144436606)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(0,0),
    (2962962962958,2962962963027),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010001 :=
  adaptiveCornerCheck_split box_0010001 false check_00100010 check_00100011

private theorem check_001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001000 :=
  adaptiveCornerCheck_split box_001000 true check_0010000 check_0010001

private def box_001001 : RayRectangle := box_00100.half true true

private def pw361 := cornerPower qLo qHi (667883/2097152:ℚ) (1630742334729,1630742334752) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (2477845/2097152:ℚ) (13026309213752,13026309213779) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1716459/2097152:ℚ) (7279706161429,7279706161448) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw23,![pw361,pw362,pw363,pw361]⟩

private def pw364 := cornerPower qLo qHi (7620171/33554432:ℚ) (954167544259,954167544277) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (34322869/33554432:ℚ) (10365399178485,10365399178491) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (24397387/33554432:ℚ) (6034353755985,6034353756008) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (768437/33554432:ℚ) (25144154145,25144154149) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw42,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (7332539/16777216:ℚ) (2693150598398,2693150598425) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (17833285/16777216:ℚ) (11015891783715,11015891783725) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (11526843/16777216:ℚ) (5516149483564,5516149483589) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (3138235/16777216:ℚ) (701605076080,701605076096) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw23,![pw368,pw369,pw370,pw371]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw108.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw108 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001001 : Fin 3 → ℚ := ![(410075/2097152:ℚ), (3039745/8388608:ℚ), (-3757797/4194304:ℚ)]

private def mixed_001001 : ℚ := (-151199/524288:ℚ)

private def form_001001 : CornerBilinear := cornerBilinearOf 1 shift_001001 mixed_001001

private theorem check_001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001001) (cross:=mixed_001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001001) (ps:=profiles) box_001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw51,pw16,pw136] (by decide +kernel) (gx:=gap1Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_00100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def box_0010100 : RayRectangle := box_001010.half true false

private def box_00101000 : RayRectangle := box_0010100.half false false

private def box_001010000 : RayRectangle := box_00101000.half true false

private def box_0010100000 : RayRectangle := box_001010000.half false false

private def box_00101000000 : RayRectangle := box_0010100000.half true false

private def box_001010000000 : RayRectangle := box_00101000000.half true false

private def box_0010100000000 : RayRectangle := box_001010000000.half false false

private def box_00101000000000 : RayRectangle := box_0010100000000.half true false

private def box_001010000000000 : RayRectangle := box_00101000000000.half false false

private theorem check_001010000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000000000 :=
  adaptiveCornerCheck_omitted (r:=box_001010000000000) (main:=1) ![⟨(6234031151745,6234031151768),
    (8451144436577,8451144436606),
    (8347703019937,8347703019968)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(1524157901,1524157904),
    (0,0),
    (585276634656,585276634690)⟩,⟨(1138753302753,1138753302772),
    (4604886430369,4604886430437),
    (4362664867607,4362664867675)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010000000001 : RayRectangle := box_00101000000000.half false true

private def box_0010100000000010 : RayRectangle := box_001010000000001.half true false

private def pw372 := cornerPower qLo qHi (47/64:ℚ) (6130344405266,6130344405289) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (40329/8388608:ℚ) (2118078722,2118078725) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (8348279/8388608:ℚ) (9923908694952,9923908694956) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (6200713/8388608:ℚ) (6194074350700,6194074350723) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (2187895/8388608:ℚ) (1188270619537,1188270619557) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw372,pw317,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (222709/33554432:ℚ) (3531282463,3531282466) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33462795/33554432:ℚ) (9956749334567,9956749334571) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (24733173/33554432:ℚ) (6166516930405,6166516930428) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (8690187/33554432:ℚ) (1175085809427,1175085809447) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw372,pw315,![pw377,pw378,pw379,pw380]⟩

private def pw381 := cornerPower qLo qHi (94185/8388608:ℚ) (8124294949,8124294952) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8327191/8388608:ℚ) (9884206081559,9884206081563) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (6090729/8388608:ℚ) (6020846075391,6020846075414) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (2265111/8388608:ℚ) (1255421813541,1255421813562) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw306,pw315,![pw381,pw382,pw383,pw384]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (-47/64:ℚ) (-23/32:ℚ) pw32.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((-47/64:ℚ):ℝ) ((-23/32:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw32 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw385 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap51Cap : ℚ := 4*(pw385.cert.values.hi)

private theorem gap51 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_uniform pw385 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100000000010 : Fin 3 → ℚ := ![(29037/65536:ℚ), (1219261/2097152:ℚ), (-186751/32768:ℚ)]

private def mixed_0010100000000010 : ℚ := (-8035/1024:ℚ)

private def form_0010100000000010 : CornerBilinear := cornerBilinearOf 1 shift_0010100000000010 mixed_0010100000000010

private theorem check_0010100000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100000000010) (cross:=mixed_0010100000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100000000010) (ps:=profiles) box_0010100000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt65 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw18,pw206] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel) hx hy)

private def box_0010100000000011 : RayRectangle := box_001010000000001.half true true

private theorem check_0010100000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000000011 :=
  adaptiveCornerCheck_omitted (r:=box_0010100000000011) (main:=1) ![⟨(6027300907003,6027300907026),
    (8347703019937,8347703019968),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2898197679,2898197682),
    (390184423104,390184423130),
    (585276634656,585276634690)⟩,⟨(1237458607826,1237458607847),
    (4722659568330,4722659568398),
    (4525169989478,4525169989546)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000000001 :=
  adaptiveCornerCheck_split box_001010000000001 true check_0010100000000010 check_0010100000000011

private theorem check_00101000000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000000 :=
  adaptiveCornerCheck_split box_00101000000000 false check_001010000000000 check_001010000000001

private def box_00101000000001 : RayRectangle := box_0010100000000.half true true

private theorem check_00101000000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000001 :=
  adaptiveCornerCheck_omitted (r:=box_00101000000001) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(8694593040,8694593044),
    (585276634656,585276634690),
    (877914951986,877914952028)⟩,⟨(1138753302753,1138753302772),
    (4683635521618,4683635521686),
    (4279782806063,4279782806133)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000000 :=
  adaptiveCornerCheck_split box_0010100000000 true check_00101000000000 check_00101000000001

private def box_0010100000001 : RayRectangle := box_001010000000.half false true

private def box_00101000000010 : RayRectangle := box_0010100000001.half true false

private def pw386 := cornerPower qLo qHi (448725/33554432:ℚ) (10718781271,10718781275) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (33367851/33554432:ℚ) (9912010858839,9912010858842) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (24303829/33554432:ℚ) (5997718457216,5997718457239) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (8988459/33554432:ℚ) (1239649706835,1239649706855) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw306,pw133,![pw386,pw387,pw388,pw389]⟩

private def pw390 := cornerPower qLo qHi (803971/33554432:ℚ) (27011779617,27011779621) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (33012605/33554432:ℚ) (9745276435331,9745276435335) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (23610499/33554432:ℚ) (5728802282403,5728802282428) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (9681789/33554432:ℚ) (1394589243920,1394589243941) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw288,pw133,![pw390,pw391,pw392,pw393]⟩

private def gap52Cap : ℚ := 4*(pw315.cert.values.hi)

private theorem gap52 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_uniform pw315 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000000010 : Fin 3 → ℚ := ![(187023/524288:ℚ), (8712809/16777216:ℚ), (-13247/4096:ℚ)]

private def mixed_00101000000010 : ℚ := (-17981/4096:ℚ)

private def form_00101000000010 : CornerBilinear := cornerBilinearOf 1 shift_00101000000010 mixed_00101000000010

private theorem check_00101000000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000000010) (cross:=mixed_00101000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000000010) (ps:=profiles) box_00101000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt81 pt66 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw18,pw99] (by decide +kernel) (gx:=gap41Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel) hx hy)

private def box_00101000000011 : RayRectangle := box_0010100000001.half true true

private def pw394 := cornerPower qLo qHi (37439/2097152:ℚ) (16943419950,16943419954) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (2092481/2097152:ℚ) (9964721033718,9964721033722) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1511999/2097152:ℚ) (5954030511947,5954030511970) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (552385/2097152:ℚ) (1206956716106,1206956716126) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw306,pw65,![pw394,pw395,pw396,pw397]⟩

private def pw398 := cornerPower qLo qHi (968599/33554432:ℚ) (36289620101,36289620105) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (33110121/33554432:ℚ) (9790941506200,9790941506204) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (23512983/33554432:ℚ) (5691345687809,5691345687834) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (9517161/33554432:ℚ) (1357191708582,1357191708603) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw288,pw65,![pw398,pw399,pw400,pw401]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw316.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw316 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000000011 : Fin 3 → ℚ := ![(183371/524288:ℚ), (8637699/16777216:ℚ), (-174397/65536:ℚ)]

private def mixed_00101000000011 : ℚ := (-14329/4096:ℚ)

private def form_00101000000011 : CornerBilinear := cornerBilinearOf 1 shift_00101000000011 mixed_00101000000011

private theorem check_00101000000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000000011) (cross:=mixed_00101000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000000011) (ps:=profiles) box_00101000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw22,pw18,pw99] (by decide +kernel) (gx:=gap41Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel) hx hy)

private theorem check_0010100000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000001 :=
  adaptiveCornerCheck_split box_0010100000001 true check_00101000000010 check_00101000000011

private theorem check_001010000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000000 :=
  adaptiveCornerCheck_split box_001010000000 false check_0010100000000 check_0010100000001

private def box_001010000001 : RayRectangle := box_00101000000.half true true

private def box_0010100000010 : RayRectangle := box_001010000001.half false false

private theorem check_0010100000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000010 :=
  adaptiveCornerCheck_omitted (r:=box_0010100000010) (main:=1) ![⟨(6130344405266,6130344405289),
    (8451144436577,8451144436606),
    (8243344026051,8243344026083)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(1056582897622,1056582897641),
    (4604886430369,4604886430437),
    (4110497302741,4110497302810)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0010100000011 : RayRectangle := box_001010000001.half false true

private def box_00101000000110 : RayRectangle := box_0010100000011.half false false

private theorem check_00101000000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000110 :=
  adaptiveCornerCheck_omitted (r:=box_00101000000110) (main:=1) ![⟨(5823155146076,5823155146100),
    (8243344026051,8243344026083),
    (8138039096533,8138039096566)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(26083779124,26083779128),
    (877914951986,877914952028),
    (1316872427980,1316872428031)⟩,⟨(1223172958066,1223172958086),
    (4761456152524,4761456152591),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101000000111 : RayRectangle := box_0010100000011.half false true

private def pw402 := cornerPower qLo qHi (45/64:ℚ) (5722058739749,5722058739773) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (194995/8388608:ℚ) (25745419813,25745419817) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (8324685/8388608:ℚ) (9879491913143,9879491913146) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (5962163/8388608:ℚ) (5820659080223,5820659080247) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (2295373/8388608:ℚ) (1282109284314,1282109284334) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw402,pw65,![pw403,pw404,pw405,pw406]⟩

private def pw407 := cornerPower qLo qHi (138977/4194304:ℚ) (45154817123,45154817127) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (4186399/4194304:ℚ) (9970144700476,9970144700479) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (2957025/4194304:ℚ) (5746387554629,5746387554653) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (1106207/4194304:ℚ) (1209445921557,1209445921578) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw402,pw66,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (40949/1048576:ℚ) (58587852709,58587852714) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (1040395/1048576:ℚ) (9876623561675,9876623561679) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (729077/1048576:ℚ) (5621482868258,5621482868283) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (286731/1048576:ℚ) (1280759463240,1280759463261) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw288,pw66,![pw411,pw412,pw413,pw414]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (-45/64:ℚ) (-11/16:ℚ) pw297.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((-45/64:ℚ):ℝ) ((-11/16:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw297 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap55Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw270.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw270 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00101000000111 : Fin 3 → ℚ := ![(41729/131072:ℚ), (4144101/8388608:ℚ), (-516677/262144:ℚ)]

private def mixed_00101000000111 : ℚ := (-9933/4096:ℚ)

private def form_00101000000111 : CornerBilinear := cornerBilinearOf 1 shift_00101000000111 mixed_00101000000111

private theorem check_00101000000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101000000111) (cross:=mixed_00101000000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101000000111) (ps:=profiles) box_00101000000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt84 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw32,pw99] (by decide +kernel) (gx:=gap54Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_0010100000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000011 :=
  adaptiveCornerCheck_split box_0010100000011 false check_00101000000110 check_00101000000111

private theorem check_001010000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000001 :=
  adaptiveCornerCheck_split box_001010000001 false check_0010100000010 check_0010100000011

private theorem check_00101000000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000000 :=
  adaptiveCornerCheck_split box_00101000000 true check_001010000000 check_001010000001

private def box_00101000001 : RayRectangle := box_0010100000.half true true

private theorem check_00101000001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000001 :=
  adaptiveCornerCheck_omitted (r:=box_00101000001) (main:=1) ![⟨(5924903518724,5924903518747),
    (8451144436577,8451144436606),
    (8031758343689,8031758343724)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(78251337374,78251337380),
    (1316872427980,1316872428031),
    (1975308641971,1975308642033)⟩,⟨(1003074095170,1003074095188),
    (4761456152524,4761456152591),
    (3756064194031,3756064194101)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0010100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100000 :=
  adaptiveCornerCheck_split box_0010100000 true check_00101000000 check_00101000001

private def box_0010100001 : RayRectangle := box_001010000.half false true

private def box_00101000010 : RayRectangle := box_0010100001.half true false

private def box_001010000100 : RayRectangle := box_00101000010.half true false

private def pw415 := cornerPower qLo qHi (111145/2097152:ℚ) (95060473452,95060473458) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (2018775/2097152:ℚ) (9414159769147,9414159769153) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1389097/2097152:ℚ) (5205403882352,5205403882378) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (675287/2097152:ℚ) (1659488113846,1659488113869) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw279,pw65,![pw415,pw416,pw417,pw418]⟩

private def gap56Cap : ℚ := 4*(pw133.cert.values.hi)

private theorem gap56 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010000100 : Fin 3 → ℚ := ![(274961/1048576:ℚ), (3811437/8388608:ℚ), (-114761/65536:ℚ)]

private def mixed_001010000100 : ℚ := (-18053/8192:ℚ)

private def form_001010000100 : CornerBilinear := cornerBilinearOf 1 shift_001010000100 mixed_001010000100

private theorem check_001010000100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000100) (cross:=mixed_001010000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000100) (ps:=profiles) box_001010000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt84 pt67 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw32,pw136] (by decide +kernel) (gx:=gap43Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel) hx hy)

private def box_001010000101 : RayRectangle := box_00101000010.half true true

private def pw419 := cornerPower qLo qHi (1074025/16777216:ℚ) (128239417603,128239417609) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (16227479/16777216:ℚ) (9485657313535,9485657313541) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (11035497/16777216:ℚ) (5148147055400,5148147055426) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (5217431/16777216:ℚ) (1570387678519,1570387678542) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw279,pw66,![pw419,pw420,pw421,pw422]⟩

private def shift_001010000101 : Fin 3 → ℚ := ![(4169/16384:ℚ), (3775513/8388608:ℚ), (-96799/65536:ℚ)]

private def mixed_001010000101 : ℚ := (-27961/16384:ℚ)

private def form_001010000101 : CornerBilinear := cornerBilinearOf 1 shift_001010000101 mixed_001010000101

private theorem check_001010000101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000101) (cross:=mixed_001010000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000101) (ps:=profiles) box_001010000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw22,pw32,pw136] (by decide +kernel) (gx:=gap43Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel) hx hy)

private theorem check_00101000010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000010 :=
  adaptiveCornerCheck_split box_00101000010 true check_001010000100 check_001010000101

private def box_00101000011 : RayRectangle := box_0010100001.half true true

private def box_001010000110 : RayRectangle := box_00101000011.half false false

private def box_0010100001100 : RayRectangle := box_001010000110.half true false

private def pw423 := cornerPower qLo qHi (208159/4194304:ℚ) (85662223076,85662223081) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (4182753/4194304:ℚ) (9956385732952,9956385732955) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2895135/4194304:ℚ) (5556933088192,5556933088217) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (1102561/4194304:ℚ) (1203133926450,1203133926471) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw288,pw229,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (21/32:ℚ) (5129342821721,5129342821747) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1721499/33554432:ℚ) (90291533273,90291533278) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (32881509/33554432:ℚ) (9684010677640,9684010677645) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (22693019/33554432:ℚ) (5379997204478,5379997204504) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (9812837/33554432:ℚ) (1424625985779,1424625985800) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw427,pw66,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (2088975/33554432:ℚ) (122694707188,122694707195) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (33038321/33554432:ℚ) (9757311147332,9757311147336) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (22536207/33554432:ℚ) (5321192972715,5321192972741) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (9445361/33554432:ℚ) (1340999098506,1340999098527) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw427,pw229,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def gap57Cap : ℚ := cornerBlendUpper qHi (-11/16:ℚ) (-21/32:ℚ) pw436.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((-11/16:ℚ):ℝ) ((-21/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw436 (B:=(21/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (3/64:ℚ) pw257.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0010100001100 : Fin 3 → ℚ := ![(138301/524288:ℚ), (3842471/8388608:ℚ), (-5771/4096:ℚ)]

private def mixed_0010100001100 : ℚ := (-3143/2048:ℚ)

private def form_0010100001100 : CornerBilinear := cornerBilinearOf 1 shift_0010100001100 mixed_0010100001100

private theorem check_0010100001100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010100001100) (cross:=mixed_0010100001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010100001100) (ps:=profiles) box_0010100001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw224,pw22,pw32,pw99] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel) hx hy)

private def box_0010100001101 : RayRectangle := box_001010000110.half true true

private theorem check_0010100001101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100001101 :=
  adaptiveCornerCheck_omitted (r:=box_0010100001101) (main:=1) ![⟨(5324253436601,5324253436627),
    (8031758343689,8031758343724),
    (7816141442623,7816141442661)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(99907920551,99907920557),
    (1669361864012,1669361864069),
    (1975308641971,1975308642033)⟩,⟨(1280681587941,1280681587962),
    (4914454854596,4914454854663),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_001010000110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000110 :=
  adaptiveCornerCheck_split box_001010000110 true check_0010100001100 check_0010100001101

private def box_001010000111 : RayRectangle := box_00101000011.half false true

private def pw437 := cornerPower qLo qHi (308071/4194304:ℚ) (159454992966,159454992973) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (4148377/4194304:ℚ) (9827005646552,9827005646556) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (2798439/4194304:ℚ) (5265653230385,5265653230411) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1133721/4194304:ℚ) (1257470106755,1257470106775) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw427,pw15,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (2909889/33554432:ℚ) (207477196693,207477196701) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (32741695/33554432:ℚ) (9618827968250,9618827968255) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (21784257/33554432:ℚ) (5042544259488,5042544259514) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (9673023/33554432:ℚ) (1392588478752,1392588478774) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw279,pw15,![pw441,pw442,pw443,pw444]⟩

private def gap59Cap : ℚ := cornerBlendUpper qHi (-21/32:ℚ) (-5/8:ℚ) pw113.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((-21/32:ℚ):ℝ) ((-5/8:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw257.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw257 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001010000111 : Fin 3 → ℚ := ![(116507/524288:ℚ), (7235385/16777216:ℚ), (-612951/524288:ℚ)]

private def mixed_001010000111 : ℚ := (-9385/8192:ℚ)

private def form_001010000111 : CornerBilinear := cornerBilinearOf 1 shift_001010000111 mixed_001010000111

private theorem check_001010000111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010000111) (cross:=mixed_001010000111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010000111) (ps:=profiles) box_001010000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt89 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw205,pw22,pw297,pw99] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel) hx hy)

private theorem check_00101000011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000011 :=
  adaptiveCornerCheck_split box_00101000011 false check_001010000110 check_001010000111

private theorem check_0010100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100001 :=
  adaptiveCornerCheck_split box_0010100001 true check_00101000010 check_00101000011

private theorem check_001010000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010000 :=
  adaptiveCornerCheck_split box_001010000 false check_0010100000 check_0010100001

private def box_001010001 : RayRectangle := box_00101000.half true true

private theorem check_001010001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010001 :=
  adaptiveCornerCheck_omitted (r:=box_001010001) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(234754012125,234754012134),
    (1975308641971,1975308642033),
    (2962962962958,2962962963027)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101000 :=
  adaptiveCornerCheck_split box_00101000 true check_001010000 check_001010001

private def box_00101001 : RayRectangle := box_0010100.half false true

private def box_001010010 : RayRectangle := box_00101001.half true false

private def pw445 := cornerPower qLo qHi (4778511/33554432:ℚ) (455404081524,455404081537) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (30873073/33554432:ℚ) (8763384275513,8763384275524) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (19458575/33554432:ℚ) (4216346386011,4216346386039) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (11998705/33554432:ℚ) (1959436326945,1959436326969) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw23,pw15,![pw445,pw446,pw447,pw448]⟩

private def gap61Cap : ℚ := 4*(pw66.cert.values.hi)

private theorem gap61 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_uniform pw66 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001010010 : Fin 3 → ℚ := ![(348343/2097152:ℚ), (6614979/16777216:ℚ), (-521093/524288:ℚ)]

private def mixed_001010010 : ℚ := (-119813/131072:ℚ)

private def form_001010010 : CornerBilinear := cornerBilinearOf 1 shift_001010010 mixed_001010010

private theorem check_001010010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010010) (cross:=mixed_001010010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010010) (ps:=profiles) box_001010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt94 pt68 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw161,pw22,pw297,pw171] (by decide +kernel) (gx:=gap45Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel) hx hy)

private def box_001010011 : RayRectangle := box_00101001.half true true

private def pw449 := cornerPower qLo qHi (4497119/33554432:ℚ) (413637727690,413637727702) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (33251617/33554432:ℚ) (9857341649372,9857341649376) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (21274335/33554432:ℚ) (4856748253025,4856748253052) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (8085793/33554432:ℚ) (1048213982248,1048213982267) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw279,pw17,![pw449,pw450,pw451,pw452]⟩

private def pw453 := cornerPower qLo qHi (402699/2097152:ℚ) (731370841428,731370841444) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1956597/2097152:ℚ) (8958749982904,8958749982914) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1189131/2097152:ℚ) (4068786579607,4068786579635) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (645877/2097152:ℚ) (1546404974864,1546404974887) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw23,pw17,![pw453,pw454,pw455,pw456]⟩

private def shift_001010011 : Fin 3 → ℚ := ![(305973/2097152:ℚ), (3249331/8388608:ℚ), (-925869/1048576:ℚ)]

private def mixed_001010011 : ℚ := (-77443/131072:ℚ)

private def form_001010011 : CornerBilinear := cornerBilinearOf 1 shift_001010011 mixed_001010011

private theorem check_001010011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010011) (cross:=mixed_001010011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010011) (ps:=profiles) box_001010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt96 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw135,pw22,pw436,pw82] (by decide +kernel) (gx:=gap45Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel) hx hy)

private theorem check_00101001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101001 :=
  adaptiveCornerCheck_split box_00101001 true check_001010010 check_001010011

private theorem check_0010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010100 :=
  adaptiveCornerCheck_split box_0010100 false check_00101000 check_00101001

private def box_0010101 : RayRectangle := box_001010.half true true

private def box_00101010 : RayRectangle := box_0010101.half false false

private theorem check_00101010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101010 :=
  adaptiveCornerCheck_omitted (r:=box_00101010) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_00101011 : RayRectangle := box_0010101.half false true

private def box_001010110 : RayRectangle := box_00101011.half false false

private theorem check_001010110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010110 :=
  adaptiveCornerCheck_omitted (r:=box_001010110) (main:=1) ![⟨(4376936354876,4376936354903),
    (7596218781107,7596218781148),
    (7142184228789,7142184228836)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(704262036380,704262036395),
    (2962962962958,2962962963027),
    (4444444444440,4444444444509)⟩,⟨(899171284973,899171284991),
    (5064145854069,5064145854135),
    (2962962962958,2962962963027)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001010111 : RayRectangle := box_00101011.half false true

private def pw457 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (682307/4194304:ℚ) (562304619925,562304619939) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (4036285/4194304:ℚ) (9409485288490,9409485288496) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (2517315/4194304:ℚ) (4452238327912,4452238327939) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (1152701/4194304:ℚ) (1290999303582,1290999303603) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw457,pw17,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (8843079/33554432:ℚ) (1208021585476,1208021585497) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (33099961/33554432:ℚ) (9786180076171,9786180076176) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (19328839/33554432:ℚ) (4171877501631,4171877501658) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (5836985/33554432:ℚ) (625350929584,625350929598) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw457,pw42,![pw462,pw463,pw464,pw465]⟩

private def pw466 := cornerPower qLo qHi (4937911/16777216:ℚ) (1439146307226,1439146307247) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (16033609/16777216:ℚ) (9306669589550,9306669589557) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (9132215/16777216:ℚ) (3813660532241,3813660532269) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (3450697/16777216:ℚ) (815505772665,815505772681) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw23,pw42,![pw466,pw467,pw468,pw469]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (-9/16:ℚ) (-1/2:ℚ) pw31.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((-9/16:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_001010111 : Fin 3 → ℚ := ![(111863/1048576:ℚ), (3136483/8388608:ℚ), (-859803/1048576:ℚ)]

private def mixed_001010111 : ℚ := (-48015/131072:ℚ)

private def form_001010111 : CornerBilinear := cornerBilinearOf 1 shift_001010111 mixed_001010111

private theorem check_001010111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001010111) (cross:=mixed_001010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001010111) (ps:=profiles) box_001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw22,pw113,pw99] (by decide +kernel) (gx:=gap62Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_00101011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101011 :=
  adaptiveCornerCheck_split box_00101011 false check_001010110 check_001010111

private theorem check_0010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010101 :=
  adaptiveCornerCheck_split box_0010101 false check_00101010 check_00101011

private theorem check_001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001010 :=
  adaptiveCornerCheck_split box_001010 true check_0010100 check_0010101

private def box_001011 : RayRectangle := box_00101.half true true

private theorem check_001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001011 :=
  adaptiveCornerCheck_omitted (r:=box_001011) (main:=1) ![⟨(4747636738191,4747636738218),
    (8451144436577,8451144436606),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(0,0),
    (4444444444440,4444444444509),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw470 := cornerPower qLo qHi (25072671/33554432:ℚ) (6301212435595,6301212435617) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (42036193/33554432:ℚ) (14293079348239,14293079348276) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw470,pw471,pw470,pw470]⟩

private def pw472 := cornerPower qLo qHi (29445155/33554432:ℚ) (8129718227196,8129718227210) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (37663709/33554432:ℚ) (12009436528459,12009436528477) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (21056547/33554432:ℚ) (4778181576451,4778181576478) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw472,pw473,pw474,pw474]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw31.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw31 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw475 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_00110 : Fin 3 → ℚ := ![(76111/524288:ℚ), (6135967/16777216:ℚ), (-7572071/8388608:ℚ)]

private def mixed_00110 : ℚ := (-196767/1048576:ℚ)

private def form_00110 : CornerBilinear := cornerBilinearOf 1 shift_00110 mixed_00110

private theorem check_00110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00110) (cross:=mixed_00110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00110) (ps:=profiles) box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt101 pt77 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw475,pw204,pw18] (by decide +kernel) (gx:=gap1Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel) hx hy)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half false false

private theorem check_001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_omitted (r:=box_001110) (main:=1) ![⟨(5521833861285,5521833861310),
    (8451144436577,8451144436606),
    (7596218781107,7596218781148)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(2697513854924,2697513854951),
    (2962962962958,2962962963027),
    (8451144436577,8451144436606)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private theorem check_001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_omitted (r:=box_001111) (main:=1) ![⟨(4017478628693,4017478628721),
    (7596218781107,7596218781148),
    (6666666666663,6666666666715)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(1582545579396,1582545579418),
    (0,0),
    (7596218781107,7596218781148)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_00111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def box_01000 : RayRectangle := box_0100.half true false

private def pw476 := cornerPower qLo qHi (18458121/33554432:ℚ) (3877959995903,3877959995931) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (23484919/33554432:ℚ) (5680582915859,5680582915884) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (43623945/33554432:ℚ) (15158149050643,15158149050688) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw42,pw0,![pw476,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (2240541/16777216:ℚ) (411302256832,411302256844) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (10629149/16777216:ℚ) (4850946811131,4850946811158) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (10342371/16777216:ℚ) (4645149779879,4645149779906) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (14823453/16777216:ℚ) (8218181901639,8218181901652) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw42,pw23,![pw479,pw480,pw481,pw482]⟩

private def pw483 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_01000 : Fin 3 → ℚ := ![(632633/4194304:ℚ), (929897/4194304:ℚ), (-5471189/8388608:ℚ)]

private def mixed_01000 : ℚ := (58621/1048576:ℚ)

private def form_01000 : CornerBilinear := cornerBilinearOf 1 shift_01000 mixed_01000

private theorem check_01000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01000) (cross:=mixed_01000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01000) (ps:=profiles) box_01000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw297,pw18,pw204,pw483] (by decide +kernel) (gx:=gap12Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw484 := cornerPower qLo qHi (221077/1048576:ℚ) (848156580216,848156580233) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (827499/1048576:ℚ) (6870912938529,6870912938549) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (483221/1048576:ℚ) (2929090881618,2929090881645) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (565355/1048576:ℚ) (3756542953147,3756542953174) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw42,pw317,![pw484,pw485,pw486,pw487]⟩

private def gap64Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap64 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01001 : Fin 3 → ℚ := ![(286841/4194304:ℚ), (5795289/16777216:ℚ), (-106109/262144:ℚ)]

private def mixed_01001 : ℚ := (-114275/1048576:ℚ)

private def form_01001 : CornerBilinear := cornerBilinearOf 1 shift_01001 mixed_01001

private theorem check_01001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01001) (cross:=mixed_01001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01001) (ps:=profiles) box_01001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt68 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw134,pw34,pw134] (by decide +kernel) (gx:=gap12Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel) hx hy)

private theorem check_0100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half false true

private def pw488 := cornerPower qLo qHi (3668633/8388608:ℚ) (2695902879090,2695902879116) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (4719975/8388608:ℚ) (4019345092387,4019345092415) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (12057241/8388608:ℚ) (17771479597559,17771479597631) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw317,pw0,![pw488,pw488,pw489,pw490]⟩

private def pw491 := cornerPower qLo qHi (2911469/8388608:ℚ) (1868902013076,1868902013100) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (5477139/8388608:ℚ) (5088223323945,5088223323971) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw317,pw317,![pw491,pw492,pw491,pw492]⟩

private def gap65Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap65 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := 4*(pw23.cert.values.hi)

private theorem gap66 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_uniform pw23 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw493 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_0101 : Fin 3 → ℚ := ![(-94277/1048576:ℚ), (1282835/4194304:ℚ), (-1192899/2097152:ℚ)]

private def mixed_0101 : ℚ := (-787823/4194304:ℚ)

private def form_0101 : CornerBilinear := cornerBilinearOf 1 shift_0101 mixed_0101

private theorem check_0101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101) (cross:=mixed_0101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101) (ps:=profiles) box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw50,pw32,pw493] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel) hx hy)

private theorem check_010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half false false

private def box_01100000 : RayRectangle := box_0110000.half true false

private def pw494 := cornerPower qLo qHi (5068943/33554432:ℚ) (500047538208,500047538221) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (28485489/33554432:ℚ) (7713786609445,7713786609462) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (17651855/33554432:ℚ) (3612930350735,3612930350763) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (15902577/33554432:ℚ) (3062136744708,3062136744736) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw68,pw317,![pw494,pw495,pw496,pw497]⟩

private def pw498 := cornerPower qLo qHi (8473367/33554432:ℚ) (1128957575050,1128957575069) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (29275369/33554432:ℚ) (8055544709669,8055544709683) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (16861975/33554432:ℚ) (3360063672437,3360063672465) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (12498153/33554432:ℚ) (2090273703142,2090273703167) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw68,pw17,![pw498,pw499,pw500,pw501]⟩

private def gap67Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap67 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01100000 : Fin 3 → ℚ := ![(97605/1048576:ℚ), (6002447/16777216:ℚ), (-1691995/2097152:ℚ)]

private def mixed_01100000 : ℚ := (-128241/262144:ℚ)

private def form_01100000 : CornerBilinear := cornerBilinearOf 1 shift_01100000 mixed_01100000

private theorem check_01100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100000) (cross:=mixed_01100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100000) (ps:=profiles) box_01100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt97 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw206,pw19,pw113,pw31] (by decide +kernel) (gx:=gap8Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel) hx hy)

private def box_01100001 : RayRectangle := box_0110000.half true true

private def pw502 := cornerPower qLo qHi (11987491/33554432:ℚ) (1956534593099,1956534593123) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (29955549/33554432:ℚ) (8354197991255,8354197991268) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (16181795/33554432:ℚ) (3147788977294,3147788977321) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (8984029/33554432:ℚ) (1238681487289,1238681487310) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw68,pw42,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_01100001 : Fin 3 → ℚ := ![(148455/2097152:ℚ), (2985941/8388608:ℚ), (-830715/1048576:ℚ)]

private def mixed_01100001 : ℚ := (-40743/131072:ℚ)

private def form_01100001 : CornerBilinear := cornerBilinearOf 1 shift_01100001 mixed_01100001

private theorem check_01100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01100001) (cross:=mixed_01100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01100001) (ps:=profiles) box_01100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt100 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw20,pw506,pw82] (by decide +kernel) (gx:=gap8Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel) hx hy)

private theorem check_0110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110000 :=
  adaptiveCornerCheck_split box_0110000 true check_01100000 check_01100001

private def box_0110001 : RayRectangle := box_011000.half false true

private def pw507 := cornerPower qLo qHi (14157407/33554432:ℚ) (2546886945677,2546886945703) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (27785633/33554432:ℚ) (7415572101729,7415572101747) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (11008417/33554432:ℚ) (1709379514668,1709379514691) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw42,pw42,![pw507,pw508,pw507,pw509]⟩

private def gap68Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap68 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0110001 : Fin 3 → ℚ := ![(91631/2097152:ℚ), (2845855/8388608:ℚ), (-3217429/4194304:ℚ)]

private def mixed_0110001 : ℚ := (-164395/524288:ℚ)

private def form_0110001 : CornerBilinear := cornerBilinearOf 1 shift_0110001 mixed_0110001

private theorem check_0110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110001) (cross:=mixed_0110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110001) (ps:=profiles) box_0110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt110 pt105 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw134,pw84,pw89] (by decide +kernel) (gx:=gap11Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel) hx hy)

private theorem check_011000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011000 :=
  adaptiveCornerCheck_split box_011000 false check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def box_0110010 : RayRectangle := box_011001.half false false

private theorem check_0110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110010 :=
  adaptiveCornerCheck_omitted (r:=box_0110010) (main:=1) ![⟨(2697513854924,2697513854951),
    (6666666666663,6666666666715),
    (5634096291049,5634096291111)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(2112786109142,2112786109167),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩,⟨(704262036380,704262036395),
    (5634096291049,5634096291111),
    (0,0)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private def box_0110011 : RayRectangle := box_011001.half false true

private def pw510 := cornerPower qLo qHi (600335/1048576:ℚ) (4131542048676,4131542048704) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (972529/1048576:ℚ) (8875154497908,8875154497918) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (469263/1048576:ℚ) (2796128249634,2796128249661) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (55025/1048576:ℚ) (93580383193,93580383199) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw68,pw23,![pw510,pw511,pw512,pw513]⟩

private def pw514 := cornerPower qLo qHi (21480095/33554432:ℚ) (4931409408707,4931409408733) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (28851553/33554432:ℚ) (7871491940561,7871491940577) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (13091487/33554432:ℚ) (2249724207588,2249724207613) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (3685729/33554432:ℚ) (301760215168,301760215178) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw42,pw23,![pw514,pw515,pw516,pw517]⟩

private def shift_0110011 : Fin 3 → ℚ := ![(26695/2097152:ℚ), (5801583/16777216:ℚ), (-1663651/2097152:ℚ)]

private def mixed_0110011 : ℚ := (-99459/524288:ℚ)

private def form_0110011 : CornerBilinear := cornerBilinearOf 1 shift_0110011 mixed_0110011

private theorem check_0110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0110011) (cross:=mixed_0110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0110011) (ps:=profiles) box_0110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt112 pt111 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw436,pw19,pw31,pw136] (by decide +kernel) (gx:=gap11Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel) hx hy)

private theorem check_011001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011001 :=
  adaptiveCornerCheck_split box_011001 false check_0110010 check_0110011

private theorem check_01100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01100 :=
  adaptiveCornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private theorem check_01101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01101 :=
  adaptiveCornerCheck_omitted (r:=box_01101) (main:=1) ![⟨(2112786109142,2112786109167),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (6666666666663,6666666666715)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0110 :=
  adaptiveCornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw518 := cornerPower qLo qHi (26170129/33554432:ℚ) (6743925486568,6743925486588) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (24161519/33554432:ℚ) (5942150969170,5942150969194) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (9392913/33554432:ℚ) (1329216219982,1329216220003) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (7384303/33554432:ℚ) (907782166617,907782166635) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw317,pw23,![pw518,pw519,pw520,pw521]⟩

private def gap69Cap : ℚ := 4*(pw42.cert.values.hi)

private theorem gap69 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_uniform pw42 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01110 : Fin 3 → ℚ := ![(-94277/1048576:ℚ), (1282835/4194304:ℚ), (-6135645/8388608:ℚ)]

private def mixed_01110 : ℚ := (-59311/1048576:ℚ)

private def form_01110 : CornerBilinear := cornerBilinearOf 1 shift_01110 mixed_01110

private theorem check_01110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01110) (cross:=mixed_01110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01110) (ps:=profiles) box_01110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt113 pt107 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw16,pw83,pw436] (by decide +kernel) (gx:=gap65Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel) hx hy)

private def box_01111 : RayRectangle := box_0111.half true true

private theorem check_01111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01111 :=
  adaptiveCornerCheck_omitted (r:=box_01111) (main:=1) ![⟨(370370370368,370370370380),
    (4444444444440,4444444444509),
    (0,0)⟩,⟨(10000000000000,10000000000000),
    (10000000000000,10000000000000),
    (10000000000000,10000000000000)⟩,⟨(6338358327432,6338358327455),
    (6666666666663,6666666666715),
    (10000000000000,10000000000000)⟩,⟨(370370370368,370370370380),
    (6666666666663,6666666666715),
    (4444444444440,4444444444509)⟩]
    qloStrict qBounds.1 qBounds.2 hOmitted (by decide +kernel)

private theorem check_0111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0111 :=
  adaptiveCornerCheck_split box_0111 true check_01110 check_01111

private theorem check_011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def pw522 := cornerPower qLo qHi (20730561/16777216:ℚ) (13984406549532,13984406549567) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (12823871/16777216:ℚ) (6531812041573,6531812041595) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (3953345/16777216:ℚ) (1011653014790,1011653014809) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw317,pw0,![pw522,pw523,pw524,pw524]⟩

private def pw525 := cornerPower qLo qHi (26005/33554432:ℚ) (117400024,117400027) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (67082859/33554432:ℚ) (29981576675795,29981576676020) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw525,pw525,pw525,pw526]⟩

private def pw527 := cornerPower qLo qHi (64790967/33554432:ℚ) (28374363479451,28374363479653) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (2317897/33554432:ℚ) (144678549821,144678549828) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw527,pw528,pw528,pw528]⟩

private def gap70Cap : ℚ := 4*(pw23.cert.values.hi)

private theorem gap70 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_uniform pw23 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap71Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap71 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw529 := cornerPower (2-qHi) (2-qLo) (16/31:ℚ) (7599480737076,7599480737133) (by decide +kernel)

private def pw530 := cornerPower (2-qHi) (2-qLo) (1/2:ℚ) (7499999999946,7500000000004) (by decide +kernel)

private def shift_1 : Fin 3 → ℚ := ![(-2237975/16777216:ℚ), (3383921/16777216:ℚ), (-11290611/16777216:ℚ)]

private def mixed_1 : ℚ := (-2157327/8388608:ℚ)

private def form_1 : CornerBilinear := cornerBilinearOf 1 shift_1 mixed_1

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1) (cross:=mixed_1)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1) (ps:=profiles) box_1 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw529,pw34,pw506,pw530] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel) hx hy)

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)], ![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaExplicitHighZeroBox10001Ray1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(247/1980:ℚ), (437/1056:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(247/2000:ℚ), (1311/3200:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(1799/15840:ℚ), (17/40:ℚ), (7309/15840:ℚ), (0:ℚ)], ![(1799/16000:ℚ), (1683/4000:ℚ), (7309/16000:ℚ), (1/100:ℚ)], ![(247/1980:ℚ), (1063/2640:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(247/2000:ℚ), (3189/8000:ℚ), (3743/8000:ℚ), (1/100:ℚ)], ![(811/7920:ℚ), (17/40:ℚ), (3743/7920:ℚ), (0:ℚ)], ![(811/8000:ℚ), (1683/4000:ℚ), (3743/8000:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(7309/15840:ℚ), (437/1056:ℚ), (247/1980:ℚ)], ![(3712212857659777/8177664000000000:ℚ), (6079322645168339/14719795200000000:ℚ), (1224055881902539/9199872000000000:ℚ)], ![(7309/15840:ℚ), (17/40:ℚ), (1799/15840:ℚ)], ![(3717428963605781/8177664000000000:ℚ), (708233506412633/1672704000000000:ℚ), (8979841045392119/73598976000000000:ℚ)], ![(3743/7920:ℚ), (1063/2640:ℚ), (247/1980:ℚ)], ![(1421284084966109/3066624000000000:ℚ), (3710428157283341/9199872000000000:ℚ), (306397896954583/2299968000000000:ℚ)], ![(3743/7920:ℚ), (17/40:ℚ), (811/7920:ℚ)], ![(1425152420296391/3066624000000000:ℚ), (177388948999403/418176000000000:ℚ), (1021857861123961/9199872000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  obtain ⟨h,H⟩ := HlawkaExplicitHighZeroBox10001Ray1.verified x y hx hy
  refine ⟨h,?_⟩
  intro j
  have Hj := H j
  fin_cases j <;> exact Hj


#print axioms solution

