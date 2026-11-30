-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_101_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:39.939161+00:00
-- url     : https://prove2.me/submissions/580c8392-4de0-42f3-8531-b861ecc370a8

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCompactBox101Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1744575/2097152:ℚ), (674255/4194304:ℚ), (-255859/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)],
  cornerProfileOf 0 ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)],
  cornerProfileOf 0 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)] ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)] ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]
]

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3632529/4194304:ℚ) (7961919841844,7961919841859) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (4756079/4194304:ℚ) (12204549801259,12204549801278) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (10079953/16777216:ℚ) (4459734408693,4459734408721) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (15085871/16777216:ℚ) (8449962142448,8449962142460) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (18468561/16777216:ℚ) (11644311047002,11644311047017) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (25540183/33554432:ℚ) (6488449277605,6488449277627) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (33180073/33554432:ℚ) (9823747335198,9823747335202) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (33928791/33554432:ℚ) (10177406719613,10177406719618) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (16639857/33554432:ℚ) (3290182164597,3290182164625) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (25303183/33554432:ℚ) (6393278764070,6393278764092) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (33417073/33554432:ℚ) (9935195430483,9935195430486) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (25028465/33554432:ℚ) (6283612962664,6283612962687) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00000 : CornerCheck form profiles criticalQ box_00000 :=
  cornerCheck_leaf box_00000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00001 : RayRectangle := box_0000.half false true

private def box_000010 : RayRectangle := box_00001.half true false

private def pw19 := cornerPower qLo qHi (5272505/8388608:ℚ) (4790226136967,4790226136994) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (7310407/8388608:ℚ) (8040834358887,8040834358902) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (7369657/8388608:ℚ) (8144370993717,8144370993731) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw19,pw20,pw21,pw21]⟩

private def pw22 := cornerPower qLo qHi (11010067/16777216:ℚ) (5129356851322,5129356851348) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (14155757/16777216:ℚ) (7639249485059,7639249485076) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (19398675/16777216:ℚ) (12587379522093,12587379522116) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw22,pw23,pw22,pw24]⟩

private def pw25 := cornerPower qLo qHi (17569971/33554432:ℚ) (3586402793424,3586402793452) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (24373069/33554432:ℚ) (6024823432294,6024823432318) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (25958579/33554432:ℚ) (6657724995052,6657724995073) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (34347187/33554432:ℚ) (10377041491544,10377041491550) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw25,pw26,pw27,pw28]⟩

private def gap2Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000010 : CornerCheck form profiles criticalQ box_000010 :=
  cornerCheck_leaf box_000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_000011 : RayRectangle := box_00001.half true true

private def pw29 := cornerPower qLo qHi (204997/524288:ℚ) (2257442878051,2257442878077) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (319291/524288:ℚ) (4556439838941,4556439838968) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (467141/524288:ℚ) (8328343286207,8328343286220) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw29,pw30,pw31,pw31]⟩

private theorem check_000011 : CornerCheck form profiles criticalQ box_000011 :=
  cornerCheck_leaf box_000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_split box_00001 true check_000010 check_000011

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def pw32 := cornerPower qLo qHi (15709743/33554432:ℚ) (3003494031223,3003494031250) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (26233297/33554432:ℚ) (6769743891536,6769743891556) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (40875567/33554432:ℚ) (13672669458387,13672669458419) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (6094847/16777216:ℚ) (2009099779867,2009099779892) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (10682369/16777216:ℚ) (4889499704527,4889499704553) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (18677759/16777216:ℚ) (11854055973320,11854055973337) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (10289151/16777216:ℚ) (4607321301349,4607321301376) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000100 : CornerCheck form profiles criticalQ box_000100 :=
  cornerCheck_leaf box_000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt8 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_000101 : RayRectangle := box_00010.half false true

private def pw40 := cornerPower qLo qHi (8669645/33554432:ℚ) (1170686325707,1170686325727) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16496179/33554432:ℚ) (3245268330967,3245268330995) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (33835469/33554432:ℚ) (10133074229949,10133074229953) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (25446861/33554432:ℚ) (6450912643923,6450912643945) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw40,pw41,pw42,pw43]⟩

private theorem check_000101 : CornerCheck form profiles criticalQ box_000101 :=
  cornerCheck_leaf box_000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt9 pt7 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def pw44 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (2814895/8388608:ℚ) (1771604919826,1771604919850) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (5573713/8388608:ℚ) (5231152256583,5231152256609) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (11203503/8388608:ℚ) (15818766805915,15818766805967) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw45,pw46,pw47,pw45]⟩

private def pw48 := cornerPower qLo qHi (7739531/33554432:ℚ) (977964344296,977964344315) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (17426293/33554432:ℚ) (3540030760873,3540030760901) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (41293963/33554432:ℚ) (13895150216874,13895150216908) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (16128139/33554432:ℚ) (3131261954879,3131261954906) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw48,pw49,pw50,pw51]⟩

private def gap4Cap : ℚ := pw15.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_000110 : CornerCheck form profiles criticalQ box_000110 :=
  cornerCheck_leaf box_000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_000111 : RayRectangle := box_00011.half false true

private def pw52 := cornerPower qLo qHi (2109741/16777216:ℚ) (373900395191,373900395202) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (6278867/16777216:ℚ) (2106089417828,2106089417853) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (18886957/16777216:ℚ) (12065179639016,12065179639035) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (10498349/16777216:ℚ) (4756674070313,4756674070340) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw52,pw53,pw54,pw55]⟩

private theorem check_000111 : CornerCheck form profiles criticalQ box_000111 :=
  cornerCheck_leaf box_000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def pw56 := cornerPower qLo qHi (18500085/33554432:ℚ) (3891942994123,3891942994151) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (23442955/33554432:ℚ) (5664503412890,5664503412915) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (43665909/33554432:ℚ) (15181266465252,15181266465297) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw56,pw57,pw56,pw58]⟩

private def pw59 := cornerPower qLo qHi (7024961/16777216:ℚ) (2516307730436,2516307730462) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (9752255/16777216:ℚ) (4232132950144,4232132950171) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (11219265/16777216:ℚ) (5284684954110,5284684954136) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (19607873/16777216:ℚ) (12803206349961,12803206349985) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw59,pw60,pw61,pw62]⟩

private theorem check_001000 : CornerCheck form profiles criticalQ box_001000 :=
  cornerCheck_leaf box_001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt6 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_001001 : RayRectangle := box_00100.half true true

private def pw63 := cornerPower qLo qHi (9599759/33554432:ℚ) (1375908095079,1375908095101) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (15566065/33554432:ℚ) (2960072793624,2960072793651) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (26376975/33554432:ℚ) (6828604296112,6828604296133) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (34765583/33554432:ℚ) (10578103895967,10578103895974) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw63,pw64,pw65,pw66]⟩

private theorem check_001001 : CornerCheck form profiles criticalQ box_001001 :=
  cornerCheck_leaf box_001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw67 := cornerPower qLo qHi (3745009/8388608:ℚ) (2785399118984,2785399119011) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (4643599/8388608:ℚ) (3916750007824,3916750007852) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (12133617/8388608:ℚ) (17950233166238,17950233166312) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw67,pw68,pw67,pw69]⟩

private def pw70 := cornerPower qLo qHi (10529873/33554432:ℚ) (1593110728709,1593110728732) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (14635951/33554432:ℚ) (2684677571590,2684677571617) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (18918481/33554432:ℚ) (4032370985122,4032370985150) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (44084305/33554432:ℚ) (15412465390327,15412465390374) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw44,pw7,![pw70,pw71,pw72,pw73]⟩

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_leaf box_001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw74 := cornerPower qLo qHi (3039855/16777216:ℚ) (667065655009,667065655024) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (5348753/16777216:ℚ) (1633495200913,1633495200936) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (11428463/16777216:ℚ) (5441716626000,5441716626026) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (19817071/16777216:ℚ) (13020384386016,13020384386043) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw74,pw75,pw76,pw77]⟩

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_leaf box_001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw78 := cornerPower qLo qHi (1287399/8388608:ℚ) (512716627611,512716627624) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (2906905/8388608:ℚ) (1864260711594,1864260711618) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (7578855/8388608:ℚ) (8513827847268,8513827847281) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw78,pw79,pw80,pw80]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt10 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw81 := cornerPower qLo qHi (12889127/67108864:ℚ) (731619043269,731619043285) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (29053913/67108864:ℚ) (2653058667984,2653058668011) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (71609383/67108864:ℚ) (11083582632156,11083582632167) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (46443559/67108864:ℚ) (5580033148514,5580033148539) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower qLo qHi (5849029/67108864:ℚ) (209132437505,209132437514) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (19316795/67108864:ℚ) (1389252692987,1389252693008) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (64569285/67108864:ℚ) (9406881669531,9406881669538) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (56180677/67108864:ℚ) (7544876201768,7544876201785) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw85,pw86,pw87,pw88]⟩

private def pw89 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw90 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw90.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw90 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt21 pt20 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw91 := cornerPower qLo qHi (699433/33554432:ℚ) (21660678518,21660678522) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7689175/33554432:ℚ) (967898490815,967898490833) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (34253865/33554432:ℚ) (10332389584019,10332389584025) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (25865257/33554432:ℚ) (6619829215416,6619829215437) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw17,pw44,![pw91,pw92,pw93,pw94]⟩

private def gap6Cap : ℚ := pw89.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw89 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt13 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw95 := cornerPower qLo qHi (15679469/67108864:ℚ) (998108487301,998108487320) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (26263571/67108864:ℚ) (2260710188448,2260710188474) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (49233901/67108864:ℚ) (6120652964071,6120652964094) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (74399725/67108864:ℚ) (11775863354960,11775863354976) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (6779143/67108864:ℚ) (264242861271,264242861281) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (18386681/67108864:ℚ) (1284732645021,1284732645042) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (57110791/67108864:ℚ) (7743812230735,7743812230751) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (65499399/67108864:ℚ) (9622555361814,9622555361820) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw99,pw100,pw101,pw102]⟩

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt20 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw103 := cornerPower qLo qHi (1629547/33554432:ℚ) (82767856158,82767856164) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (6759061/33554432:ℚ) (789009815890,789009815907) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (26795371/33554432:ℚ) (7001076573733,7001076573753) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (35183979/33554432:ℚ) (10780586776517,10780586776526) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw44,pw17,![pw103,pw104,pw105,pw106]⟩

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt25 pt19 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw107 := cornerPower qLo qHi (582245/16777216:ℚ) (48592175294,48592175299) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3612059/16777216:ℚ) (876769411761,876769411778) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (15262309/16777216:ℚ) (8607134503732,8607134503744) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw107,pw108,pw109,pw109]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt22 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw110 := cornerPower qLo qHi (2121183/67108864:ℚ) (41902167025,41902167030) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (10509791/67108864:ℚ) (529432611186,529432611199) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (64987681/67108864:ℚ) (9503675524980,9503675524986) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (56599073/67108864:ℚ) (7634127727405,7634127727422) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw44,![pw110,pw111,pw112,pw113]⟩

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw114 := cornerPower qLo qHi (1191069/67108864:ℚ) (16787249857,16787249861) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (9579677/67108864:ℚ) (457116296523,457116296535) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (57529187/67108864:ℚ) (7833921982915,7833921982930) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (65917795/67108864:ℚ) (9720159794845,9720159794850) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw114,pw115,pw116,pw117]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt26 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw118 := cornerPower qLo qHi (207797/134217728:ℚ) (351548267,351548270) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (24958027/134217728:ℚ) (695067494994,695067495010) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (126036917/134217728:ℚ) (9051307663668,9051307663677) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (117648309/134217728:ℚ) (8115248049599,8115248049613) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw89,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (1137911/134217728:ℚ) (5205119103,5205119106) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (24027913/134217728:ℚ) (654461783516,654461783531) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (118578423/134217728:ℚ) (8217171298719,8217171298733) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (126967031/134217728:ℚ) (9157404920959,9157404920967) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw89,pw15,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower qLo qHi (828063/33554432:ℚ) (28305912880,28305912884) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (5022367/33554432:ℚ) (492784725402,492784725415) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (30629217/33554432:ℚ) (8653928455510,8653928455521) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw126,pw127,pw128,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw130.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw131 := cornerPower qLo qHi (7762415/134217728:ℚ) (109172378428,109172378435) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16151023/134217728:ℚ) (348700746151,348700746162) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (126455313/134217728:ℚ) (9098977245582,9098977245591) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (118066705/134217728:ℚ) (8161038393369,8161038393384) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw89,pw44,![pw131,pw132,pw133,pw134]⟩

private def gap8Cap : ℚ := pw129.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt28 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw135 := cornerPower qLo qHi (6832301/134217728:ℚ) (89178160987,89178160993) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (15220909/134217728:ℚ) (317413300215,317413300225) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (118996819/134217728:ℚ) (8263172685930,8263172685944) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (127385427/134217728:ℚ) (9205279631134,9205279631142) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw44,pw89,![pw135,pw136,pw137,pw138]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt32 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def box_001111111100 : RayRectangle := box_00111111110.half true false

private def pw139 := cornerPower qLo qHi (11074667/268435456:ℚ) (63915300145,63915300150) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (36240491/268435456:ℚ) (418450421136,418450421148) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (248972181/268435456:ℚ) (8875423272348,8875423272358) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (240583573/268435456:ℚ) (8406150083141,8406150083154) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw89,pw129,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (10144553/268435456:ℚ) (55618761017,55618761022) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (35310377/268435456:ℚ) (401556868471,401556868482) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (241513687/268435456:ℚ) (8457717678810,8457717678823) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (249902295/268435456:ℚ) (8928033169614,8928033169623) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw129,pw89,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (3648679/67108864:ℚ) (98988859015,98988859021) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (7842983/67108864:ℚ) (332921358376,332921358387) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (61363033/67108864:ℚ) (8677360529016,8677360529027) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw147,pw148,pw149,pw149]⟩

private def pw150 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw151 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw151.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw151 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111100 : CornerCheck form profiles criticalQ box_001111111100 :=
  cornerCheck_leaf box_001111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111101 : RayRectangle := box_00111111110.half true true

private def pw152 := cornerPower qLo qHi (19044879/268435456:ℚ) (150931662764,150931662771) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (27433487/268435456:ℚ) (269154313054,269154313063) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (249390577/268435456:ℚ) (8899074741604,8899074741614) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (241001969/268435456:ℚ) (8429332487646,8429332487658) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw129,pw44,![pw152,pw153,pw154,pw155]⟩

private def gap10Cap : ℚ := pw150.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111101 : CornerCheck form profiles criticalQ box_001111111101 :=
  cornerCheck_leaf box_001111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt33 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_split box_00111111110 true check_001111111100 check_001111111101

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw156 := cornerPower qLo qHi (18114765/268435456:ℚ) (139416614780,139416614787) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (26503373/268435456:ℚ) (254834850222,254834850231) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (241932083/268435456:ℚ) (8480952423066,8480952423079) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (250320691/268435456:ℚ) (8951736241382,8951736241392) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw44,pw129,![pw156,pw157,pw158,pw159]⟩

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt37 pt34 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def box_0011111111110 : RayRectangle := box_001111111111.half false false

private def pw160 := cornerPower qLo qHi (32709481/536870912:ℚ) (118565833501,118565833508) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (57875305/536870912:ℚ) (292916876368,292916876378) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (487384215/536870912:ℚ) (8578949029252,8578949029263) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (495772823/536870912:ℚ) (8814154349867,8814154349877) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw150,pw129,![pw160,pw161,pw162,pw163]⟩

private def pw164 := cornerPower qLo qHi (41609807/536870912:ℚ) (173629328440,173629328448) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (49998415/536870912:ℚ) (232295364491,232295364500) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (495261105/536870912:ℚ) (8799739289225,8799739289235) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (486872497/536870912:ℚ) (8564677224074,8564677224086) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw150,pw44,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw169 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw169.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw169 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt38 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half false true

private def box_00111111111110 : RayRectangle := box_0011111111111.half true false

private def pw170 := cornerPower qLo qHi (9289911/134217728:ℚ) (145131986329,145131986336) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (13484215/134217728:ℚ) (261958469198,261958469207) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (122830665/134217728:ℚ) (8689085332922,8689085332933) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw170,pw171,pw172,pw172]⟩

private def pw173 := cornerPower qLo qHi (40679693/536870912:ℚ) (167518150211,167518150218) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (49068301/536870912:ℚ) (225483533253,225483533261) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (487802611/536870912:ℚ) (8590624601080,8590624601091) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (496191219/536870912:ℚ) (8825947005676,8825947005687) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw44,pw150,![pw173,pw174,pw175,pw176]⟩

private def gap12Cap : ℚ := pw168.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111110 : CornerCheck form profiles criticalQ box_00111111111110 :=
  cornerCheck_leaf box_00111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt42 pt39 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_00111111111111 : RayRectangle := box_0011111111111.half true true

private def box_001111111111110 : RayRectangle := box_00111111111111.half false false

private def pw177 := cornerPower qLo qHi (77839337/1073741824:ℚ) (156176994977,156176994984) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (103005161/1073741824:ℚ) (243468832740,243468832749) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (979125271/1073741824:ℚ) (8639803201306,8639803201318) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (987513879/1073741824:ℚ) (8757417494091,8757417494102) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw168,pw150,![pw177,pw178,pw179,pw180]⟩

private def pw181 := cornerPower qLo qHi (86739663/1073741824:ℚ) (185412830475,185412830483) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (95128271/1073741824:ℚ) (214626774473,214626774482) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (987002161/1073741824:ℚ) (8750226040202,8750226040213) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (978613553/1073741824:ℚ) (8632647554764,8632647554776) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw168,pw44,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw186 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap13Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw186.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw186 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111111110 : CornerCheck form profiles criticalQ box_001111111111110 :=
  cornerCheck_leaf box_001111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_001111111111111 : RayRectangle := box_00111111111111.half false true

private def box_0011111111111110 : RayRectangle := box_001111111111111.half true false

private def pw187 := cornerPower qLo qHi (20572375/268435456:ℚ) (170563637736,170563637744) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (24766679/268435456:ℚ) (228880096026,228880096035) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (245765929/268435456:ℚ) (8694949925759,8694949925770) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw187,pw188,pw189,pw189]⟩

private def pw190 := cornerPower qLo qHi (85809549/1073741824:ℚ) (182271519173,182271519181) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (94198157/1073741824:ℚ) (211310243674,211310243682) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (979543667/1073741824:ℚ) (8645655498576,8645655498588) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (987932275/1073741824:ℚ) (8763299062776,8763299062787) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw44,pw168,![pw190,pw191,pw192,pw193]⟩

private def gap14Cap : ℚ := pw185.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw185 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111110 : CornerCheck form profiles criticalQ box_0011111111111110 :=
  cornerCheck_leaf box_0011111111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt46 pt43 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_0011111111111111 : RayRectangle := box_001111111111111.half true true

private def pw194 := cornerPower qLo qHi (352577/4194304:ℚ) (197479461132,197479461140) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (3841727/4194304:ℚ) (8700815978842,8700815978853) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw44,pw44,![pw194,pw194,pw195,pw195]⟩

private theorem check_0011111111111111 : CornerCheck form profiles criticalQ box_0011111111111111 :=
  cornerCheck_leaf box_0011111111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_001111111111111 : CornerCheck form profiles criticalQ box_001111111111111 :=
  cornerCheck_split box_001111111111111 true check_0011111111111110 check_0011111111111111

private theorem check_00111111111111 : CornerCheck form profiles criticalQ box_00111111111111 :=
  cornerCheck_split box_00111111111111 false check_001111111111110 check_001111111111111

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_split box_0011111111111 true check_00111111111110 check_00111111111111

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 false check_0011111111110 check_0011111111111

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 true check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 false check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 true check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 false check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 true check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 false check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 true check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 false check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 true check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 false check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half false false

private def box_0100 : RayRectangle := box_010.half true false

private def box_01000 : RayRectangle := box_0100.half true false

private def box_010000 : RayRectangle := box_01000.half true false

private def pw196 := cornerPower qLo qHi (18068997/67108864:ℚ) (1249728603771,1249728603792) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (40651259/67108864:ℚ) (4517980305048,4517980305075) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (93566469/67108864:ℚ) (16934565068614,16934565068677) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw196,pw197,pw198,pw196]⟩

private def pw199 := cornerPower qLo qHi (3988801/67108864:ℚ) (114007915967,114007915974) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (21177023/67108864:ℚ) (1607194887638,1607194887660) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (79486273/67108864:ℚ) (13077181590641,13077181590668) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (37543233/67108864:ℚ) (3982869095974,3982869096001) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw199,pw200,pw201,pw202]⟩

private def gap15Cap : ℚ := pw89.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw89 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010000 : CornerCheck form profiles criticalQ box_010000 :=
  cornerCheck_leaf box_010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt49 pt13 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_010001 : RayRectangle := box_01000.half true true

private def pw203 := cornerPower qLo qHi (6809417/33554432:ℚ) (798346885496,798346885513) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (18356407/33554432:ℚ) (3844144598377,3844144598405) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (48752457/33554432:ℚ) (18078184016996,18078184017071) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw203,pw204,pw205,pw203]⟩

private def pw206 := cornerPower qLo qHi (230681/33554432:ℚ) (3733715873,3733715876) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8619289/33554432:ℚ) (1159927362167,1159927362187) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (41712359/33554432:ℚ) (14118953532260,14118953532296) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (16546535/33554432:ℚ) (3260983710714,3260983710741) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw206,pw207,pw208,pw209]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw90.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw90 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_010001 : CornerCheck form profiles criticalQ box_010001 :=
  cornerCheck_leaf box_010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt51 pt50 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_split box_01000 true check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def pw210 := cornerPower qLo qHi (1179627/16777216:ℚ) (148791306465,148791306473) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (7208981/16777216:ℚ) (2621578234145,2621578234172) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (26345451/16777216:ℚ) (20447021380217,20447021380318) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw210,pw211,pw212,pw210]⟩

private def pw213 := cornerPower qLo qHi (1170211/8388608:ℚ) (440739835409,440739835421) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (11412701/8388608:ℚ) (16289478128599,16289478128655) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (3024093/8388608:ℚ) (1984775659598,1984775659623) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw213,pw213,pw214,pw215]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt53 pt52 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw216 := cornerPower qLo qHi (408817/2097152:ℚ) (749059995256,749059995272) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (3785487/2097152:ℚ) (25499400151950,25499400152113) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw216,pw216,pw217,pw216]⟩

private def pw218 := cornerPower qLo qHi (6790585/16777216:ℚ) (2384550865690,2384550865716) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (1598023/16777216:ℚ) (240733401649,240733401658) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (26763847/16777216:ℚ) (20964079237659,20964079237766) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw218,pw219,pw220,pw219]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt55 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def pw221 := cornerPower qLo qHi (3051297/67108864:ℚ) (74561067600,74561067605) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (11439905/67108864:ℚ) (605594920804,605594920818) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (72446175/67108864:ℚ) (11289563156089,11289563156101) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (47280351/67108864:ℚ) (5740219228212,5740219228236) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw221,pw222,pw223,pw224]⟩

private theorem check_0110000 : CornerCheck form profiles criticalQ box_0110000 :=
  cornerCheck_leaf box_0110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt50 pt23 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_0110001 : RayRectangle := box_011000.half true true

private def pw225 := cornerPower qLo qHi (1875365/16777216:ℚ) (310238472781,310238472791) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (19096155/16777216:ℚ) (12277675685063,12277675685083) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (10707547/16777216:ℚ) (4907778023747,4907778023773) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw225,pw225,pw226,pw227]⟩

private theorem check_0110001 : CornerCheck form profiles criticalQ box_0110001 :=
  cornerCheck_leaf box_0110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt52 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def pw228 := cornerPower qLo qHi (8200893/33554432:ℚ) (1071961734807,1071961734826) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (187715/33554432:ℚ) (2693188548,2693188551) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (42130755/33554432:ℚ) (14344073882323,14344073882360) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (16964931/33554432:ℚ) (3392638637064,3392638637092) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw228,pw229,pw230,pw231]⟩

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt54 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw232 := cornerPower qLo qHi (3285673/33554432:ℚ) (251520762268,251520762278) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (34463063/33554432:ℚ) (10432583680013,10432583680019) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (26074455/33554432:ℚ) (6704890416586,6704890416607) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw232,pw232,pw233,pw234]⟩

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt57 pt28 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw235 := cornerPower qLo qHi (11021509/67108864:ℚ) (570867577419,570867577433) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2632901/67108864:ℚ) (59019475385,59019475390) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (72864571/67108864:ℚ) (11393077511264,11393077511277) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (47698747/67108864:ℚ) (5820938185146,5820938185170) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw235,pw236,pw237,pw238]⟩

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw239 := cornerPower qLo qHi (8692529/134217728:ℚ) (130620864740,130620864747) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (17081137/134217728:ℚ) (381060557345,381060557356) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (133913807/134217728:ℚ) (9964134077701,9964134077704) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (108747983/134217728:ℚ) (7163947284035,7163947284054) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw15,pw89,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (6106289/67108864:ℚ) (223897901409,223897901418) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (65196879/67108864:ℚ) (9552209470470,9552209470476) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (56808271/67108864:ℚ) (7678898606795,7678898606812) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw243,pw243,pw244,pw245]⟩

private def gap19Cap : ℚ := pw129.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101000 : CornerCheck form profiles criticalQ box_0110101000 :=
  cornerCheck_leaf box_0110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt62 pt33 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw246 := cornerPower qLo qHi (16662741/134217728:ℚ) (366372970560,366372970571) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8274133/134217728:ℚ) (120797201066,120797201073) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (134332203/134217728:ℚ) (10013521599647,10013521599650) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (109166379/134217728:ℚ) (7207681954555,7207681954574) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw89,pw15,![pw246,pw247,pw248,pw249]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw130.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101001 : CornerCheck form profiles criticalQ box_0110101001 :=
  cornerCheck_leaf box_0110101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def box_011010101000 : RayRectangle := box_01101010100.half true false

private def pw250 := cornerPower qLo qHi (19974993/268435456:ℚ) (162780516663,162780516671) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (28363601/268435456:ℚ) (283760644568,283760644578) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (256849071/268435456:ℚ) (9324577004657,9324577004664) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (231683247/268435456:ℚ) (7918614132281,7918614132296) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw89,pw129,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (11747521/134217728:ℚ) (210535714874,210535714882) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (126664511/134217728:ℚ) (9122846676015,9122846676024) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (118275903/134217728:ℚ) (8183969206307,8183969206321) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw254,pw254,pw255,pw256]⟩

private def gap21Cap : ℚ := pw150.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw150 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101000 : CornerCheck form profiles criticalQ box_011010101000 :=
  cornerCheck_leaf box_011010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt65 pt38 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_011010101001 : RayRectangle := box_01101010100.half true true

private def pw257 := cornerPower qLo qHi (27945205/268435456:ℚ) (277154993042,277154993051) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (19556597/268435456:ℚ) (157409633797,157409633804) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (257267467/268435456:ℚ) (9348662993179,9348662993186) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (232101643/268435456:ℚ) (7941291379653,7941291379668) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw129,pw89,![pw257,pw258,pw259,pw260]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw151.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw151 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101001 : CornerCheck form profiles criticalQ box_011010101001 :=
  cornerCheck_leaf box_011010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_split box_01101010100 true check_011010101000 check_011010101001

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def box_0110101010100 : RayRectangle := box_011010101010.half false false

private def pw261 := cornerPower qLo qHi (50510133/536870912:ℚ) (236074828913,236074828922) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (42121525/536870912:ℚ) (177025845189,177025845197) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (503137995/536870912:ℚ) (9022593328806,9022593328815) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (477972171/536870912:ℚ) (8317853765536,8317853765550) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw150,pw129,![pw261,pw262,pw263,pw264]⟩

private theorem check_0110101010100 : CornerCheck form profiles criticalQ box_0110101010100 :=
  cornerCheck_leaf box_0110101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt66 pt41 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_0110101010101 : RayRectangle := box_011010101010.half false true

private def box_01101010101010 : RayRectangle := box_0110101010101.half true false

private def box_011010101010100 : RayRectangle := box_01101010101010.half false false

private def pw265 := cornerPower qLo qHi (23029985/268435456:ℚ) (203969029960,203969029969) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (249599775/268435456:ℚ) (8910909185639,8910909185649) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (241211167/268435456:ℚ) (8440932523901,8440932523913) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw265,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (95639989/1073741824:ℚ) (216459537118,216459537127) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (87251381/1073741824:ℚ) (187149510671,187149510679) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (994879051/1073741824:ℚ) (8861165582116,8861165582126) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (969713227/1073741824:ℚ) (8508539652286,8508539652298) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw168,pw150,![pw268,pw269,pw270,pw271]⟩

private def gap23Cap : ℚ := pw168.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_uniform pw168 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010100 : CornerCheck form profiles criticalQ box_011010101010100 :=
  cornerCheck_leaf box_011010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt69 pt45 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_011010101010101 : RayRectangle := box_01101010101010.half false true

private def box_0110101010101010 : RayRectangle := box_011010101010101.half true false

private def pw272 := cornerPower qLo qHi (45594913/536870912:ℚ) (200714565494,200714565502) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (495470303/536870912:ℚ) (8805631330098,8805631330109) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (487081695/536870912:ℚ) (8570510692479,8570510692491) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw272,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (94709875/1073741824:ℚ) (213132530771,213132530780) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (86321267/1073741824:ℚ) (183997313701,183997313709) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (987420557/1073741824:ℚ) (8756105826249,8756105826259) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (979031949/1073741824:ℚ) (8638498063072,8638498063084) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw44,pw168,![pw275,pw276,pw277,pw278]⟩

private def gap24Cap : ℚ := pw185.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw185 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101010 : CornerCheck form profiles criticalQ box_0110101010101010 :=
  cornerCheck_leaf box_0110101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt71 pt48 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_0110101010101011 : RayRectangle := box_011010101010101.half true true

private def pw279 := cornerPower qLo qHi (49580019/536870912:ℚ) (229221920312,229221920321) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (41191411/536870912:ℚ) (170870320284,170870320292) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (495679501/536870912:ℚ) (8811524826388,8811524826398) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (487290893/536870912:ℚ) (8576345626652,8576345626664) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw44,pw150,![pw279,pw280,pw281,pw282]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw186.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw186 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101011 : CornerCheck form profiles criticalQ box_0110101010101011 :=
  cornerCheck_leaf box_0110101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt70 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_011010101010101 : CornerCheck form profiles criticalQ box_011010101010101 :=
  cornerCheck_split box_011010101010101 true check_0110101010101010 check_0110101010101011

private theorem check_01101010101010 : CornerCheck form profiles criticalQ box_01101010101010 :=
  cornerCheck_split box_01101010101010 false check_011010101010100 check_011010101010101

private def box_01101010101011 : RayRectangle := box_0110101010101.half true true

private def pw283 := cornerPower qLo qHi (27015091/268435456:ℚ) (262677205335,262677205345) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (18626483/268435456:ℚ) (145710100212,145710100219) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (249808973/268435456:ℚ) (8922749433250,8922749433260) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (241420365/268435456:ℚ) (8452538446663,8452538446676) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw44,pw129,![pw283,pw284,pw285,pw286]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw169.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw169 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010101011 : CornerCheck form profiles criticalQ box_01101010101011 :=
  cornerCheck_leaf box_01101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt68 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_0110101010101 : CornerCheck form profiles criticalQ box_0110101010101 :=
  cornerCheck_split box_0110101010101 true check_01101010101010 check_01101010101011

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_split box_011010101010 false check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw287 := cornerPower qLo qHi (15732627/134217728:ℚ) (334492375641,334492375651) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (7344019/134217728:ℚ) (99993947829,99993947835) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (126873709/134217728:ℚ) (9146739178308,9146739178317) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (118485101/134217728:ℚ) (8206923756668,8206923756682) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw44,pw89,![pw287,pw288,pw289,pw290]⟩

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw291 := cornerPower qLo qHi (10091395/67108864:ℚ) (496417856881,496417856894) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1702787/67108864:ℚ) (29580317404,29580317408) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (65406077/67108864:ℚ) (9600834598674,9600834598680) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (57017469/67108864:ℚ) (7723766033045,7723766033061) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw44,pw15,![pw291,pw292,pw293,pw294]⟩

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def pw295 := cornerPower qLo qHi (7270779/33554432:ℚ) (885762162113,885762162130) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1117829/33554432:ℚ) (45542491665,45542491670) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (34672261/33554432:ℚ) (10533134183632,10533134183638) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (26283653/33554432:ℚ) (6790351769439,6790351769460) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw44,pw17,![pw295,pw296,pw297,pw298]⟩

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw299 := cornerPower qLo qHi (19921835/67108864:ℚ) (1458850067062,1458850067084) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (5243989/67108864:ℚ) (175897352785,175897352793) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (80741461/67108864:ℚ) (13405992855129,13405992855158) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (38798421/67108864:ℚ) (4195976753449,4195976753476) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw299,pw300,pw301,pw302]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt61 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def pw303 := cornerPower qLo qHi (5860471/16777216:ℚ) (1888031084659,1888031084683) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (2528137/16777216:ℚ) (498068120213,498068120226) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (19305353/16777216:ℚ) (12491537851333,12491537851355) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (10916745/16777216:ℚ) (5060618878404,5060618878431) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw44,pw3,![pw303,pw304,pw305,pw306]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt78 pt77 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw307 := cornerPower qLo qHi (17101219/33554432:ℚ) (3435937872893,3435937872921) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (8064605/33554432:ℚ) (1043863842730,1043863842749) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (50007645/33554432:ℚ) (18821430235525,18821430235608) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw307,pw308,pw309,pw308]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt56 pt59 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def box_0111100 : RayRectangle := box_011110.half false false

private def pw310 := cornerPower qLo qHi (790691/2097152:ℚ) (2130949956162,2130949956187) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (257885/2097152:ℚ) (360878547560,360878547571) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (2879325/2097152:ℚ) (16526739160025,16526739160084) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (782173/2097152:ℚ) (2094679712926,2094679712951) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (28822161/67108864:ℚ) (2619595335951,2619595335978) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (13120879/67108864:ℚ) (752578320762,752578320778) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (88618351/67108864:ℚ) (15537257345342,15537257345392) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (29898095/67108864:ℚ) (2776272052760,2776272052787) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw314,pw315,pw316,pw317]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half false true

private def pw318 := cornerPower qLo qHi (16171105/33554432:ℚ) (3144493702151,3144493702178) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (8994719/33554432:ℚ) (1241018366638,1241018366658) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (42549151/33554432:ℚ) (14570505822671,14570505822711) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (17383327/33554432:ℚ) (3526206798798,3526206798826) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw44,pw7,![pw318,pw319,pw320,pw321]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt82 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 false check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half true true

private def pw322 := cornerPower qLo qHi (5155317/8388608:ℚ) (4622577556249,4622577556276) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (3233291/8388608:ℚ) (2206754556440,2206754556465) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (11621899/8388608:ℚ) (16765264024332,16765264024393) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw44,pw0,![pw322,pw323,pw324,pw323]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_split box_01111 true check_011110 check_011111

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 false check_01110 check_01111

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 true check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 false check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def box_10000 : RayRectangle := box_1000.half false false

private def pw325 := cornerPower qLo qHi (11459987/33554432:ℚ) (1821842192460,1821842192484) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (13705837/33554432:ℚ) (2419336735419,2419336735445) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (53403027/33554432:ℚ) (20886745015196,20886745015302) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw325,pw326,pw325,pw327]⟩

private def pw328 := cornerPower qLo qHi (2559661/33554432:ℚ) (169315811043,169315811051) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (5828947/33554432:ℚ) (623986575088,623986575102) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (19336877/33554432:ℚ) (4174627583289,4174627583316) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (44502701/33554432:ℚ) (15644951462250,15644951462300) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw328,pw329,pw330,pw331]⟩

private def gap29Cap : ℚ := pw15.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt19 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw332 := cornerPower qLo qHi (3969969/16777216:ℚ) (1018403809252,1018403809270) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (4418639/16777216:ℚ) (1206765816629,1206765816650) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (29135793/16777216:ℚ) (23984270973191,23984270973335) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw332,pw333,pw332,pw334]⟩

private def pw335 := cornerPower qLo qHi (240097/8388608:ℚ) (35803241965,35803241970) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (3954207/8388608:ℚ) (3036007963662,3036007963690) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (12342815/8388608:ℚ) (18443220419066,18443220419145) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw335,pw335,pw336,pw337]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw338 := cornerPower qLo qHi (945251/16777216:ℚ) (104738906055,104738906062) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (11637661/16777216:ℚ) (5600438853519,5600438853544) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (20026269/16777216:ℚ) (13238907691640,13238907691668) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw338,pw338,pw339,pw340]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt26 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw341 := cornerPower qLo qHi (260955/67108864:ℚ) (1513215465,1513215469) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (8649563/67108864:ℚ) (388797083539,388797083551) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (50070693/67108864:ℚ) (6286351459475,6286351459497) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (75236517/67108864:ℚ) (11986474837621,11986474837638) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw341,pw342,pw343,pw344]⟩

private def pw345 := cornerPower qLo qHi (2355559/33554432:ℚ) (148422127233,148422127240) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (27004569/33554432:ℚ) (7087906828678,7087906828698) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (35393177/33554432:ℚ) (10882358692115,10882358692125) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw345,pw345,pw346,pw347]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt29 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw348 := cornerPower qLo qHi (5902187/134217728:ℚ) (70717640880,70717640886) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (14290795/134217728:ℚ) (287224968344,287224968354) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (111538325/134217728:ℚ) (7457471073344,7457471073361) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (136704149/134217728:ℚ) (10295205604786,10295205604791) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw89,pw15,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (5176175/67108864:ℚ) (172305759289,172305759297) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (57738385/67108864:ℚ) (7879120995971,7879120995986) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (66126993/67108864:ℚ) (9769098222515,9769098222520) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw352,pw352,pw353,pw354]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt34 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw355 := cornerPower qLo qHi (17184651/268435456:ℚ) (128242386408,128242386415) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (25573259/268435456:ℚ) (240806393487,240806393496) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (234473589/268435456:ℚ) (8070303659110,8070303659124) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (259639413/268435456:ℚ) (9485642779407,9485642779413) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw129,pw89,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (10817407/134217728:ℚ) (184734314215,184734314223) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (119206017/134217728:ℚ) (8286208904633,8286208904646) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (127594625/134217728:ℚ) (9229251520442,9229251520450) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw359,pw359,pw360,pw361]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt39 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def box_1001010101010 : RayRectangle := box_100101010101.half false false

private def box_10010101010100 : RayRectangle := box_1001010101010.half true false

private def pw362 := cornerPower qLo qHi (39749579/536870912:ℚ) (161488168429,161488168436) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (48138187/536870912:ℚ) (218746819286,218746819295) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (480344117/536870912:ℚ) (8383371960526,8383371960539) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (505509941/536870912:ℚ) (9090103013672,9090103013681) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw150,pw129,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (22099871/268435456:ℚ) (191067664157,191067664166) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (242141281/268435456:ℚ) (8492578615081,8492578615094) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (250529889/268435456:ℚ) (8963596473223,8963596473233) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw366,pw366,pw367,pw368]⟩

private theorem check_10010101010100 : CornerCheck form profiles criticalQ box_10010101010100 :=
  cornerCheck_leaf box_10010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt43 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010101010101 : RayRectangle := box_1001010101010.half true true

private def box_100101010101010 : RayRectangle := box_10010101010101.half false false

private def box_1001010101010100 : RayRectangle := box_100101010101010.half true false

private def pw369 := cornerPower qLo qHi (84879435/1073741824:ℚ) (179150062851,179150062859) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (93268043/1073741824:ℚ) (208012813922,208012813931) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (972085173/1073741824:ℚ) (8541549687116,8541549687128) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (997250997/1073741824:ℚ) (8894673465264,8894673465274) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw168,pw150,![pw369,pw370,pw371,pw372]⟩

private def pw373 := cornerPower qLo qHi (44664799/536870912:ℚ) (194263799431,194263799439) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (488011809/536870912:ℚ) (8596464584426,8596464584438) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (496400417/536870912:ℚ) (8831845515516,8831845515527) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw373,pw373,pw374,pw375]⟩

private theorem check_1001010101010100 : CornerCheck form profiles criticalQ box_1001010101010100 :=
  cornerCheck_leaf box_1001010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt47 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001010101010101 : RayRectangle := box_100101010101010.half true true

private def pw376 := cornerPower qLo qHi (93779761/1073741824:ℚ) (209824582570,209824582579) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (85391153/1073741824:ℚ) (180864922775,180864922783) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (979962063/1073741824:ℚ) (8651509258267,8651509258279) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (988350671/1073741824:ℚ) (8769182088715,8769182088726) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw168,pw44,![pw376,pw377,pw378,pw379]⟩

private theorem check_1001010101010101 : CornerCheck form profiles criticalQ box_1001010101010101 :=
  cornerCheck_leaf box_1001010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt48 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_100101010101010 : CornerCheck form profiles criticalQ box_100101010101010 :=
  cornerCheck_split box_100101010101010 true check_1001010101010100 check_1001010101010101

private def box_100101010101011 : RayRectangle := box_10010101010101.half false true

private def pw380 := cornerPower qLo qHi (48649905/536870912:ℚ) (222443806205,222443806214) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (40261297/536870912:ℚ) (164795571597,164795571604) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (488221007/536870912:ℚ) (8602306032381,8602306032393) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (496609615/536870912:ℚ) (8837745479641,8837745479651) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw150,pw44,![pw380,pw381,pw382,pw383]⟩

private theorem check_100101010101011 : CornerCheck form profiles criticalQ box_100101010101011 :=
  cornerCheck_leaf box_100101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt100 pt97 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_10010101010101 : CornerCheck form profiles criticalQ box_10010101010101 :=
  cornerCheck_split box_10010101010101 false check_100101010101010 check_100101010101011

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_split box_1001010101010 true check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half false true

private def pw384 := cornerPower qLo qHi (26084977/268435456:ℚ) (248488122493,248488122502) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (17696369/268435456:ℚ) (134347466114,134347466121) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (242350479/268435456:ℚ) (8504210684209,8504210684221) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (250739087/268435456:ℚ) (8975462499689,8975462499698) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw129,pw44,![pw384,pw385,pw386,pw387]⟩

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_leaf box_1001010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt101 pt95 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 false check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def box_100101010110 : RayRectangle := box_10010101011.half true false

private def pw388 := cornerPower qLo qHi (25154863/268435456:ℚ) (234591974561,234591974570) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (16766255/268435456:ℚ) (123328975290,123328975297) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (234891985/268435456:ℚ) (8093140130860,8093140130874) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (260057809/268435456:ℚ) (9509881364225,9509881364231) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw89,pw129,![pw388,pw389,pw390,pw391]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt93 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half true true

private def pw392 := cornerPower qLo qHi (14802513/134217728:ℚ) (303695900994,303695901004) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (6413905/134217728:ℚ) (80678916931,80678916936) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (119415215/134217728:ℚ) (8309268783712,8309268783726) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (127803823/134217728:ℚ) (9253246411657,9253246411665) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw89,pw44,![pw392,pw393,pw394,pw395]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_leaf box_100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 true check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw396 := cornerPower qLo qHi (13872399/134217728:ℚ) (274011340891,274011340901) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (5483791/134217728:ℚ) (62938534978,62938534983) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (111956721/134217728:ℚ) (7501857475928,7501857475946) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (137122545/134217728:ℚ) (10345191591766,10345191591771) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw89,![pw396,pw397,pw398,pw399]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt93 pt91 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def pw400 := cornerPower qLo qHi (9161281/67108864:ℚ) (425879654159,425879654171) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (772673/67108864:ℚ) (8454731581,8454731584) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (57947583/67108864:ℚ) (7924415907316,7924415907331) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (66336191/67108864:ℚ) (9818127298392,9818127298396) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw44,![pw400,pw401,pw402,pw403]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw404 := cornerPower qLo qHi (8231167/67108864:ℚ) (359413505363,359413505374) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (157441/67108864:ℚ) (679335428,679335431) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (50489089/67108864:ℚ) (6369811861691,6369811861713) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (75654913/67108864:ℚ) (12092296500199,12092296500218) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw404,pw405,pw406,pw407]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt91 pt89 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw408 := cornerPower qLo qHi (6340665/33554432:ℚ) (713012638939,713012638955) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (2047943/33554432:ℚ) (118896967484,118896967491) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (27213767/33554432:ℚ) (7175131456329,7175131456348) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (35602375/33554432:ℚ) (10984483097679,10984483097689) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw17,pw44,![pw408,pw409,pw410,pw411]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw412 := cornerPower qLo qHi (5410551/33554432:ℚ) (554503012578,554503012591) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (2978057/33554432:ℚ) (215233406104,215233406113) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (19755273/33554432:ℚ) (4318696260285,4318696260312) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (44921097/33554432:ℚ) (15878719644576,15878719644628) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw412,pw413,pw414,pw415]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt89 pt88 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def pw416 := cornerPower qLo qHi (15271265/67108864:ℚ) (957237895941,957237895960) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (9894559/67108864:ℚ) (481158781409,481158781422) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (43448991/67108864:ℚ) (5020636462435,5020636462461) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (85392031/67108864:ℚ) (14650297493740,14650297493780) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw416,pw417,pw418,pw419]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt107 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half true true

private def pw420 := cornerPower qLo qHi (4930357/16777216:ℚ) (1435658413388,1435658413410) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (3458251/16777216:ℚ) (818337126073,818337126090) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (11846859/16777216:ℚ) (5760838956020,5760838956044) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (20235467/16777216:ℚ) (13458770416268,13458770416298) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw44,![pw420,pw421,pw422,pw423]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 true check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw424 := cornerPower qLo qHi (3515/131072:ℚ) (32292178700,32292178704) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (265659/131072:ℚ) (30640062521828,30640062522062) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw424,pw424,pw424,pw425]⟩

private def pw426 := cornerPower qLo qHi (4000243/16777216:ℚ) (1030740203723,1030740203742) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (4388365/16777216:ℚ) (1193687516930,1193687516950) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (29554189/16777216:ℚ) (24532450561756,24532450561907) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw426,pw427,pw427,pw428]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw429 := cornerPower qLo qHi (12450649/33554432:ℚ) (2077695367788,2077695367813) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (12715175/33554432:ℚ) (2148093281423,2148093281448) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (54658215/33554432:ℚ) (21670171841636,21670171841751) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw429,pw430,pw430,pw431]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt109 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw432 := cornerPower qLo qHi (4225203/8388608:ℚ) (3372337954646,3372337954673) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (4163405/8388608:ℚ) (3294496436304,3294496436331) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (12552013/8388608:ℚ) (18941119877064,18941119877149) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw44,![pw432,pw433,pw433,pw434]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt111 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 true check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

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

private def pw435 := cornerPower qLo qHi (24557481/268435456:ℚ) (225823477427,225823477436) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (20363177/268435456:ℚ) (167822801407,167822801415) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (245975127/268435456:ℚ) (8706683491912,8706683491923) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw168,pw168,![pw435,pw436,pw437,pw437]⟩

private theorem check_1100000000000000 : CornerCheck form profiles criticalQ box_1100000000000000 :=
  cornerCheck_leaf box_1100000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt72 pt100 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half true true

private def pw438 := cornerPower qLo qHi (102680087/1073741824:ℚ) (242252130289,242252130298) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (77514263/1073741824:ℚ) (155144499747,155144499755) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (987838953/1073741824:ℚ) (8761987069862,8761987069873) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (979450345/1073741824:ℚ) (8644350034118,8644350034130) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw168,pw150,![pw438,pw439,pw440,pw441]⟩

private theorem check_1100000000000001 : CornerCheck form profiles criticalQ box_1100000000000001 :=
  cornerCheck_leaf box_1100000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110000000000000 : CornerCheck form profiles criticalQ box_110000000000000 :=
  cornerCheck_split box_110000000000000 true check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half false true

private def pw442 := cornerPower qLo qHi (13275017/134217728:ℚ) (255546316345,255546316354) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (9080713/134217728:ℚ) (139986230302,139986230309) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (123039863/134217728:ℚ) (8712552464711,8712552464723) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw150,pw150,![pw442,pw443,pw444,pw444]⟩

private theorem check_110000000000001 : CornerCheck form profiles criticalQ box_110000000000001 :=
  cornerCheck_leaf box_110000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt117 pt101 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_split box_11000000000000 false check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half true true

private def pw445 := cornerPower qLo qHi (57550231/536870912:ℚ) (290313495420,290313495429) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (32384407/536870912:ℚ) (116703655616,116703655623) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (496097897/536870912:ℚ) (8823316184198,8823316184208) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (487709289/536870912:ℚ) (8588019891257,8588019891269) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw150,pw129,![pw445,pw446,pw447,pw448]⟩

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_leaf box_11000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 true check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half false true

private def pw449 := cornerPower qLo qHi (7633785/67108864:ℚ) (318956942352,318956942363) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (3439481/67108864:ℚ) (90145392356,90145392362) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (61572231/67108864:ℚ) (8724294788470,8724294788481) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw129,pw129,![pw449,pw450,pw451,pw451]⟩

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_leaf box_1100000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt119 pt102 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 false check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw452 := cornerPower qLo qHi (34985303/268435456:ℚ) (395713362961,395713362972) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (9819479/268435456:ℚ) (52820542330,52820542335) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (250227369/268435456:ℚ) (8946447331134,8946447331144) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (241838761/268435456:ℚ) (8475767943243,8475767943255) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw129,pw89,![pw452,pw453,pw454,pw455]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def box_110000000010 : RayRectangle := box_11000000001.half true false

private def pw456 := cornerPower qLo qHi (34055189/268435456:ℚ) (379169100933,379169100944) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (8889365/268435456:ℚ) (45113280751,45113280756) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (242768875/268435456:ℚ) (8527492445379,8527492445391) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (251157483/268435456:ℚ) (8999211928467,8999211928476) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw89,pw129,![pw456,pw457,pw458,pw459]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt120 pt104 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half true true

private def pw460 := cornerPower qLo qHi (4813169/33554432:ℚ) (460650297975,460650297988) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (618865/33554432:ℚ) (17841484515,17841484518) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (30838415/33554432:ℚ) (8747796941422,8747796941433) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw89,pw89,![pw460,pw461,pw462,pw462]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 true check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw463 := cornerPower qLo qHi (23702839/134217728:ℚ) (640483806641,640483806656) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1462985/134217728:ℚ) (7751756635,7751756638) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (127292105/134217728:ℚ) (9194593335324,9194593335332) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (118903497/134217728:ℚ) (8252904000090,8252904000104) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw89,pw15,![pw463,pw464,pw465,pw466]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw467 := cornerPower qLo qHi (22772725/134217728:ℚ) (601108684553,601108684567) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (2393099/134217728:ℚ) (16909842813,16909842817) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (119833611/134217728:ℚ) (8355459454198,8355459454211) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (128222219/134217728:ℚ) (9301305137311,9301305137318) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw15,pw89,![pw467,pw468,pw469,pw470]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt123 pt106 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw471 := cornerPower qLo qHi (3402861/16777216:ℚ) (797660376549,797660376566) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (791443/16777216:ℚ) (79043076103,79043076109) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (15471507/16777216:ℚ) (8794871211583,8794871211593) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw471,pw472,pw473,pw473]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt124 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def pw474 := cornerPower qLo qHi (18061607/67108864:ℚ) (1248918588629,1248918588650) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (7104217/67108864:ℚ) (284605741347,284605741357) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (65824473/67108864:ℚ) (9698357919149,9698357919154) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (57435865/67108864:ℚ) (7813789938174,7813789938190) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw474,pw475,pw476,pw477]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt77 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw478 := cornerPower qLo qHi (17131493/67108864:ℚ) (1148527843082,1148527843102) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (8034331/67108864:ℚ) (345886612257,345886612268) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (58365979/67108864:ℚ) (8015292850245,8015292850259) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (66754587/67108864:ℚ) (9916456920269,9916456920272) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw478,pw479,pw480,pw481]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt126 pt108 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw482 := cornerPower qLo qHi (2697707/8388608:ℚ) (1656138709680,1656138709703) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (1496597/8388608:ℚ) (650909783014,650909783029) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (7788053/8388608:ℚ) (8889299151111,8889299151121) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw482,pw483,pw484,pw484]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt127 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def box_110001000 : RayRectangle := box_11000100.half false false

private def pw485 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (18991721/67108864:ℚ) (1352380456658,1352380456680) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6174103/67108864:ℚ) (227851724651,227851724660) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (73282967/67108864:ℚ) (11496940148410,11496940148424) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (48117143/67108864:ℚ) (5902072385488,5902072385512) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw44,pw485,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower qLo qHi (32603165/134217728:ℚ) (1061600472949,1061600472968) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (9339875/134217728:ℚ) (146371096445,146371096452) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (135168995/134217728:ℚ) (10112566717881,10112566717884) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (110003171/134217728:ℚ) (7295445623691,7295445623709) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw89,pw17,![pw490,pw491,pw492,pw493]⟩

private def pw494 := cornerPower qLo qHi (41503491/134217728:ℚ) (1556340380238,1556340380260) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (17216765/134217728:ℚ) (385867311279,385867311291) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (143045885/134217728:ℚ) (11062384718936,11062384718946) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (101102845/134217728:ℚ) (6382280710011,6382280710033) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw89,pw485,![pw494,pw495,pw496,pw497]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110001000 : CornerCheck form profiles criticalQ box_110001000 :=
  cornerCheck_leaf box_110001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt130 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110001001 : RayRectangle := box_11000100.half false true

private def pw498 := cornerPower qLo qHi (11255885/33554432:ℚ) (1770683544809,1770683544832) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (5521331/33554432:ℚ) (572605093907,572605093921) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (34881459/33554432:ℚ) (10634040200784,10634040200791) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (26492851/33554432:ℚ) (6876211949010,6876211949030) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw15,pw485,![pw498,pw499,pw500,pw501]⟩

private theorem check_110001001 : CornerCheck form profiles criticalQ box_110001001 :=
  cornerCheck_leaf box_110001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt127 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_split box_11000100 false check_110001000 check_110001001

private def box_11000101 : RayRectangle := box_1100010.half true true

private def box_110001010 : RayRectangle := box_11000101.half false false

private def pw502 := cornerPower qLo qHi (50403817/134217728:ℚ) (2117589701237,2117589701262) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (25093655/134217728:ℚ) (701063669821,701063669836) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (150922775/134217728:ℚ) (12043306924395,12043306924413) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (92202519/134217728:ℚ) (5514990474904,5514990474929) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw89,pw3,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw506.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw506 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110001010 : CornerCheck form profiles criticalQ box_110001010 :=
  cornerCheck_leaf box_110001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt79 pt132 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_110001011 : RayRectangle := box_11000101.half false true

private def pw507 := cornerPower qLo qHi (26961933/67108864:ℚ) (2356726061068,2356726061094) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (14981107/67108864:ℚ) (928571586348,928571586365) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (73701363/67108864:ℚ) (11601150240856,11601150240871) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (48535539/67108864:ℚ) (5983620326810,5983620326834) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw507,pw508,pw509,pw510]⟩

private theorem check_110001011 : CornerCheck form profiles criticalQ box_110001011 :=
  cornerCheck_leaf box_110001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt134 pt133 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_split box_11000101 false check_110001010 check_110001011

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw511 := cornerPower qLo qHi (26031819/67108864:ℚ) (2229173948511,2229173948537) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (15911221/67108864:ℚ) (1021591753822,1021591753841) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (66242869/67108864:ℚ) (9796244523690,9796244523694) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (57854261/67108864:ℚ) (7904198274473,7904198274488) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw17,pw485,![pw511,pw512,pw513,pw514]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt133 pt129 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw515 := cornerPower qLo qHi (15240991/33554432:ℚ) (2862695838635,2862695838662) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (9924833/33554432:ℚ) (1450482670152,1450482670173) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (35090657/33554432:ℚ) (10735300844981,10735300844989) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (26702049/33554432:ℚ) (6962469645172,6962469645192) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw515,pw516,pw517,pw518]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt135 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_split box_1100011 true check_11000110 check_11000111

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def pw519 := cornerPower qLo qHi (16201379/67108864:ℚ) (1051276400148,1051276400167) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (8964445/67108864:ℚ) (411468186792,411468186804) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (50907485/67108864:ℚ) (6453677823858,6453677823880) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (76073309/67108864:ℚ) (12198461054682,12198461054701) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw485,pw44,![pw519,pw520,pw521,pw522]⟩

private def pw523 := cornerPower qLo qHi (10325771/33554432:ℚ) (1544446114473,1544446114495) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (6451445/33554432:ℚ) (732857637902,732857637917) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (27422965/33554432:ℚ) (7262749195588,7262749195607) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (35811573/33554432:ℚ) (11086959132085,11086959132096) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw485,pw15,![pw523,pw524,pw525,pw526]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_leaf box_11001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt128 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw527 := cornerPower qLo qHi (24171591/67108864:ℚ) (1982025827572,1982025827596) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (17771449/67108864:ℚ) (1217268037438,1217268037459) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (51325881/67108864:ℚ) (6537947959211,6537947959233) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (76491705/67108864:ℚ) (12304967717091,12304967717112) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw527,pw528,pw529,pw530]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt111 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw531 := cornerPower qLo qHi (25101705/67108864:ℚ) (2104260483909,2104260483934) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (16841335/67108864:ℚ) (1117849068413,1117849068433) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (58784375/67108864:ℚ) (8106551669735,8106551669749) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (67172983/67108864:ℚ) (10015147716748,10015147716751) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw485,pw17,![pw531,pw532,pw533,pw534]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt129 pt139 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw535 := cornerPower qLo qHi (14310877/33554432:ℚ) (2590784585233,2590784585260) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (10854947/33554432:ℚ) (1671763031163,1671763031187) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (27632163/33554432:ℚ) (7350758799003,7350758799021) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (36020771/33554432:ℚ) (11189785941345,11189785941357) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw535,pw536,pw537,pw538]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt141 pt140 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def pw539 := cornerPower qLo qHi (7387967/16777216:ℚ) (2725488556089,2725488556116) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (5194945/16777216:ℚ) (1559674132280,1559674132303) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (15680705/16777216:ℚ) (8984098756590,8984098756600) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw485,pw485,![pw539,pw540,pw541,pw541]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_leaf box_11001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt136 pt141 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw542 := cornerPower qLo qHi (34002031/67108864:ℚ) (3404083094408,3404083094436) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (24718225/67108864:ℚ) (2053537013295,2053537013320) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (66661265/67108864:ℚ) (9894493458205,9894493458209) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (58272657/67108864:ℚ) (7994989885604,7994989885619) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw485,pw3,![pw542,pw543,pw544,pw545]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt137 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw546 := cornerPower qLo qHi (33071917/67108864:ℚ) (3257680613734,3257680613762) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (25648339/67108864:ℚ) (2177351007156,2177351007182) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (59202771/67108864:ℚ) (8198191235346,8198191235360) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (67591379/67108864:ℚ) (10114198752435,10114198752439) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw3,pw485,![pw546,pw547,pw548,pw549]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt143 pt142 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw550 := cornerPower qLo qHi (1172565/2097152:ℚ) (3979312915894,3979312915922) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (924587/2097152:ℚ) (2730594228311,2730594228338) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (1973163/2097152:ℚ) (9079268997025,9079268997034) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw550,pw551,pw552,pw552]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 true check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 false check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def box_11010000 : RayRectangle := box_1101000.half false false

private def pw553 := cornerPower qLo qHi (68204469/134217728:ℚ) (3419996795556,3419996795583) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (40847435/134217728:ℚ) (1517528660696,1517528660718) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (166676555/134217728:ℚ) (14095773588935,14095773588970) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (74401867/134217728:ℚ) (3925466904249,3925466904277) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw89,pw7,![pw553,pw554,pw555,pw556]⟩

private theorem check_11010000 : CornerCheck form profiles criticalQ box_11010000 :=
  cornerCheck_leaf box_11010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt83 pt134 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_11010001 : RayRectangle := box_1101000.half false true

private def pw557 := cornerPower qLo qHi (35862259/67108864:ℚ) (3703946862300,3703946862327) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (22857997/67108864:ℚ) (1814040255542,1814040255566) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (81578253/67108864:ℚ) (13626870351787,13626870351819) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (39635213/67108864:ℚ) (4340314013951,4340314013978) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw557,pw558,pw559,pw560]⟩

private theorem check_11010001 : CornerCheck form profiles criticalQ box_11010001 :=
  cornerCheck_leaf box_11010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt147 pt135 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_split box_1101000 false check_11010000 check_11010001

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def pw561 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (245407/524288:ℚ) (3002374435453,3002374435481) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (147809/524288:ℚ) (1344244267623,1344244267645) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (606561/524288:ℚ) (12598979299663,12598979299686) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (344417/524288:ℚ) (5137686287195,5137686287221) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw15,pw561,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (34932145/67108864:ℚ) (3552847280485,3552847280512) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (23788111/67108864:ℚ) (1932419004358,1932419004383) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (74119759/67108864:ℚ) (11705706968583,11705706968598) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (48953935/67108864:ℚ) (6065580525057,6065580525081) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw17,pw561,![pw566,pw567,pw568,pw569]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw18.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11010010 : CornerCheck form profiles criticalQ box_11010010 :=
  cornerCheck_leaf box_11010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt149 pt137 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw570 := cornerPower qLo qHi (9845577/16777216:ℚ) (4296500874319,4296500874346) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (6931639/16777216:ℚ) (2463532634482,2463532634508) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (19514551/16777216:ℚ) (12706759974000,12706759974024) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (11125943/16777216:ℚ) (5215182740609,5215182740635) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw570,pw571,pw572,pw573]⟩

private def pw574 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw574.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw574 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11010011 : CornerCheck form profiles criticalQ box_11010011 :=
  cornerCheck_leaf box_11010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt148 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw575 := cornerPower qLo qHi (44762585/67108864:ℚ) (5263334845183,5263334845209) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (30734887/67108864:ℚ) (2900432182845,2900432182873) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (89455143/67108864:ℚ) (15770433120188,15770433120239) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw575,pw576,pw577,pw576]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt84 pt148 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw578 := cornerPower qLo qHi (24141317/33554432:ℚ) (5934278217125,5934278217149) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (17801723/33554432:ℚ) (3661668944765,3661668944793) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (42967547/33554432:ℚ) (14798243984893,14798243984935) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw578,pw579,pw580,pw579]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt152 pt151 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def box_110110000 : RayRectangle := box_11011000.half false false

private def pw581 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (64484013/134217728:ℚ) (3129066434088,3129066434115) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (44567891/134217728:ℚ) (1742365614758,1742365614781) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (136842579/134217728:ℚ) (10311734016738,10311734016743) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (111676755/134217728:ℚ) (7472145943319,7472145943337) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw581,pw3,![pw582,pw583,pw584,pw585]⟩

private def pw586 := cornerPower qLo qHi (73384339/134217728:ℚ) (3840719019577,3840719019604) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (52444781/134217728:ℚ) (2255094506985,2255094507011) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (144719469/134217728:ℚ) (11268220605116,11268220605128) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (102776429/134217728:ℚ) (6550537206457,6550537206479) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw581,pw561,![pw586,pw587,pw588,pw589]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw39.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110000 : CornerCheck form profiles criticalQ box_110110000 :=
  cornerCheck_leaf box_110110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt150 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110110001 : RayRectangle := box_11011000.half false true

private def pw590 := cornerPower qLo qHi (19226097/33554432:ℚ) (4136784818509,4136784818537) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (14328335/33554432:ℚ) (2595795689498,2595795689524) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (35299855/33554432:ℚ) (10836915237224,10836915237233) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (26911247/33554432:ℚ) (7049123562359,7049123562379) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw485,pw561,![pw590,pw591,pw592,pw593]⟩

private def pw594 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw594.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw594 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110001 : CornerCheck form profiles criticalQ box_110110001 :=
  cornerCheck_leaf box_110110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt144 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_split box_11011000 false check_110110000 check_110110001

private def box_11011001 : RayRectangle := box_1101100.half true true

private def box_110110010 : RayRectangle := box_11011001.half false false

private def pw595 := cornerPower qLo qHi (82284665/134217728:ℚ) (4604789360649,4604789360676) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (60321671/134217728:ℚ) (2815040463412,2815040463439) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (152596359/134217728:ℚ) (12255661495336,12255661495356) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (93876103/134217728:ℚ) (5674491060760,5674491060785) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw581,pw7,![pw595,pw596,pw597,pw598]⟩

private theorem check_110110010 : CornerCheck form profiles criticalQ box_110110010 :=
  cornerCheck_leaf box_110110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt155 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_110110011 : RayRectangle := box_11011001.half false true

private def pw599 := cornerPower qLo qHi (42902357/67108864:ℚ) (4920891521361,4920891521388) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (32595115/67108864:ℚ) (3183555166177,3183555166205) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (74538155/67108864:ℚ) (11810609518130,11810609518147) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (49372331/67108864:ℚ) (6147951514170,6147951514193) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw485,pw7,![pw599,pw600,pw601,pw602]⟩

private theorem check_110110011 : CornerCheck form profiles criticalQ box_110110011 :=
  cornerCheck_leaf box_110110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt157 pt156 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_split box_11011001 false check_110110010 check_110110011

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def box_110110100 : RayRectangle := box_11011010.half true false

private def pw603 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (72454225/134217728:ℚ) (3763850498717,3763850498745) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (53374895/134217728:ℚ) (2318812065048,2318812065074) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (137260975/134217728:ℚ) (10361749561359,10361749561364) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (112095151/134217728:ℚ) (7516564501673,7516564501690) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw485,pw603,![pw604,pw605,pw606,pw607]⟩

private def pw608 := cornerPower qLo qHi (79494323/134217728:ℚ) (4359760257009,4359760257036) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (63112013/134217728:ℚ) (3024204780159,3024204780187) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (130220877/134217728:ℚ) (9532144209272,9532144209278) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (121832269/134217728:ℚ) (8577410782048,8577410782060) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw3,pw603,![pw608,pw609,pw610,pw611]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw18.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110100 : CornerCheck form profiles criticalQ box_110110100 :=
  cornerCheck_leaf box_110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt159 pt146 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_110110101 : RayRectangle := box_11011010.half true true

private def pw612 := cornerPower qLo qHi (41972243/67108864:ℚ) (4752876993661,4752876993687) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (33525229/67108864:ℚ) (3328736436721,3328736436749) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (67079661/67108864:ℚ) (9993103777092,9993103777095) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (58691053/67108864:ℚ) (8086163627002,8086163627017) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw3,pw561,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw616.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw616 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110101 : CornerCheck form profiles criticalQ box_110110101 :=
  cornerCheck_leaf box_110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt156 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_split box_11011010 true check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half false false

private def box_1101101100 : RayRectangle := box_110110110.half true false

private def pw617 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (81354551/134217728:ℚ) (4522564039753,4522564039781) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (61251785/134217728:ℚ) (2884146583159,2884146583186) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (145137865/134217728:ℚ) (11319898144679,11319898144692) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (103194825/134217728:ℚ) (6592853382315,6592853382337) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw485,pw617,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (80424437/134217728:ℚ) (4440886797879,4440886797907) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (62181899/134217728:ℚ) (2953869303745,2953869303772) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (137679371/134217728:ℚ) (10411854366867,10411854366873) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (112513547/134217728:ℚ) (7561080148595,7561080148613) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw622,pw561,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (10609325/16777216:ℚ) (4836614993708,4836614993735) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (8265043/16777216:ℚ) (3255847134347,3255847134375) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (17702227/16777216:ℚ) (10887854816198,10887854816208) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (13507923/16777216:ℚ) (7092598702885,7092598702905) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw622,pw617,![pw627,pw628,pw629,pw630]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw506.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw506 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap39Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw574.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw574 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101100 : CornerCheck form profiles criticalQ box_1101101100 :=
  cornerCheck_leaf box_1101101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt162 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1101101101 : RayRectangle := box_110110110.half true true

private def pw631 := cornerPower qLo qHi (89324763/134217728:ℚ) (5244672629909,5244672629934) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (70058789/134217728:ℚ) (3568536849016,3568536849044) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (145556261/134217728:ℚ) (11371662901676,11371662901689) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (103613221/134217728:ℚ) (6635270038259,6635270038280) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw622,pw7,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap40Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw635.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw635 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101101 : CornerCheck form profiles criticalQ box_1101101101 :=
  cornerCheck_leaf box_1101101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt158 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_110110110 : CornerCheck form profiles criticalQ box_110110110 :=
  cornerCheck_split box_110110110 true check_1101101100 check_1101101101

private def box_110110111 : RayRectangle := box_11011011.half false true

private def box_1101101110 : RayRectangle := box_110110111.half true false

private def pw636 := cornerPower qLo qHi (88394649/134217728:ℚ) (5158379724102,5158379724128) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (70988903/134217728:ℚ) (3643918002299,3643918002327) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (138097767/134217728:ℚ) (10462048320579,10462048320585) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (112931943/134217728:ℚ) (7605692734079,7605692734096) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw3,pw617,![pw636,pw637,pw638,pw639]⟩

private def pw640 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw640.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw640 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101110 : CornerCheck form profiles criticalQ box_1101101110 :=
  cornerCheck_leaf box_1101101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt161 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1101101111 : RayRectangle := box_110110111.half true true

private def pw641 := cornerPower qLo qHi (23211203/33554432:ℚ) (5576005566560,5576005566585) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (18731837/33554432:ℚ) (3969499960304,3969499960331) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (35509053/33554432:ℚ) (10938882505900,10938882505910) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (27120445/33554432:ℚ) (7136172419287,7136172419307) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw641,pw642,pw643,pw644]⟩

private theorem check_1101101111 : CornerCheck form profiles criticalQ box_1101101111 :=
  cornerCheck_leaf box_1101101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt165 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_110110111 : CornerCheck form profiles criticalQ box_110110111 :=
  cornerCheck_split box_110110111 true check_1101101110 check_1101101111

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_split box_11011011 false check_110110110 check_110110111

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def box_110111000 : RayRectangle := box_11011100.half false false

private def pw645 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (43832471/67108864:ℚ) (5091050474046,5091050474072) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (31665001/67108864:ℚ) (3040777395132,3040777395160) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (81996649/67108864:ℚ) (13737807950571,13737807950603) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (40053609/67108864:ℚ) (4413156261174,4413156261201) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw17,pw645,![pw646,pw647,pw648,pw649]⟩

private def pw650 := cornerPower qLo qHi (91184991/134217728:ℚ) (5418837855817,5418837855842) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (68198561/134217728:ℚ) (3419527267722,3419527267750) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (160473249/134217728:ℚ) (13273382789592,13273382789620) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (84975777/134217728:ℚ) (4845756461567,4845756461593) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw581,pw645,![pw650,pw651,pw652,pw653]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw16.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110111000 : CornerCheck form profiles criticalQ box_110111000 :=
  cornerCheck_leaf box_110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt168 pt157 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_110111001 : RayRectangle := box_11011100.half false true

private def pw654 := cornerPower qLo qHi (5919065/8388608:ℚ) (5754112715585,5754112715609) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (4566695/8388608:ℚ) (3814438280604,3814438280632) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (9809575/8388608:ℚ) (12814879118502,12814879118526) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (5615271/8388608:ℚ) (5293106559888,5293106559914) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw485,pw645,![pw654,pw655,pw656,pw657]⟩

private theorem check_110111001 : CornerCheck form profiles criticalQ box_110111001 :=
  cornerCheck_leaf box_110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt169 pt158 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11011100 : CornerCheck form profiles criticalQ box_11011100 :=
  cornerCheck_split box_11011100 false check_110111000 check_110111001

private def box_11011101 : RayRectangle := box_1101110.half true true

private def pw658 := cornerPower qLo qHi (51802683/67108864:ℚ) (6634472780089,6634472780110) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (40472005/67108864:ℚ) (4486444976444,4486444976471) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (82415045/67108864:ℚ) (13849077174804,13849077174837) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw485,pw0,![pw658,pw659,pw660,pw659]⟩

private def pw661 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw661.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw661 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011101 : CornerCheck form profiles criticalQ box_11011101 :=
  cornerCheck_leaf box_11011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt153 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def box_1101111000 : RayRectangle := box_110111100.half true false

private def pw662 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (90254877/134217728:ℚ) (5331492761115,5331492761141) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (69128675/134217728:ℚ) (3493738856181,3493738856209) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (153014755/134217728:ℚ) (12308963937484,12308963937504) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (94294499/134217728:ℚ) (5714627957421,5714627957445) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw485,pw662,![pw663,pw664,pw665,pw666]⟩

private def pw667 := cornerPower qLo qHi (46887463/67108864:ℚ) (5664800794527,5664800794552) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (36998617/67108864:ℚ) (3891684084694,3891684084722) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (74747353/67108864:ℚ) (11863190223653,11863190223670) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (49581529/67108864:ℚ) (6189290601985,6189290602008) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw622,pw662,![pw667,pw668,pw669,pw670]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw16.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111000 : CornerCheck form profiles criticalQ box_1101111000 :=
  cornerCheck_leaf box_1101111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt172 pt165 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1101111001 : RayRectangle := box_110111100.half true true

private def pw671 := cornerPower qLo qHi (98225089/134217728:ℚ) (6096758228780,6096758228803) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (77935679/134217728:ℚ) (4225053969331,4225053969359) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (153433151/134217728:ℚ) (12362351704790,12362351704810) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (94712895/134217728:ℚ) (5754869166912,5754869166937) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw622,pw645,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw675.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw675 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111001 : CornerCheck form profiles criticalQ box_1101111001 :=
  cornerCheck_leaf box_1101111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt170 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_split box_110111100 true check_1101111000 check_1101111001

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def pw676 := cornerPower qLo qHi (97294975/134217728:ℚ) (6005509745686,6005509745710) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (78865793/134217728:ℚ) (4305251671971,4305251671998) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (145974657/134217728:ℚ) (11423514771966,11423514771980) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (104031617/134217728:ℚ) (6677787005689,6677787005710) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw3,pw662,![pw676,pw677,pw678,pw679]⟩

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_leaf box_1101111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt173 pt167 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def pw680 := cornerPower qLo qHi (50872569/67108864:ℚ) (6446663561968,6446663561991) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (41402119/67108864:ℚ) (4650959061202,4650959061229) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (74956551/67108864:ℚ) (11915857082513,11915857082530) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (49790727/67108864:ℚ) (6230731845711,6230731845734) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw3,pw645,![pw680,pw681,pw682,pw683]⟩

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_leaf box_1101111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt174 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw684 := cornerPower qLo qHi (107125415/134217728:ℚ) (6995272667259,6995272667279) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (85812569/134217728:ℚ) (4921605539841,4921605539868) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (161310041/134217728:ℚ) (13383252218870,13383252218899) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw622,pw0,![pw684,pw685,pw686,pw685]⟩

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_leaf box_110111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt171 pt174 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def pw687 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (25668813/33554432:ℚ) (6540319366357,6540319366379) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (20468531/33554432:ℚ) (4568428702451,4568428702478) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (39342899/33554432:ℚ) (12869065382428,12869065382453) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (22565683/33554432:ℚ) (5332228213196,5332228213221) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw622,pw687,![pw688,pw689,pw690,pw691]⟩

private def pw692 := cornerPower qLo qHi (106195301/134217728:ℚ) (6899252669004,6899252669024) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (86742683/134217728:ℚ) (5006422681693,5006422681719) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (153851547/134217728:ℚ) (12415824700608,12415824700629) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (95131291/134217728:ℚ) (5795214497735,5795214497759) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw3,pw687,![pw692,pw693,pw694,pw695]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw661.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw661 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111110 : CornerCheck form profiles criticalQ box_1101111110 :=
  cornerCheck_leaf box_1101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt178 pt176 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def pw696 := cornerPower qLo qHi (13830683/16777216:ℚ) (7363075600834,7363075600852) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (11335141/16777216:ℚ) (5371456088461,5371456088487) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (19723749/16777216:ℚ) (12923335983039,12923335983064) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw696,pw697,pw698,pw697]⟩

private def pw699 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw699.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw699 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111111 : CornerCheck form profiles criticalQ box_1101111111 :=
  cornerCheck_leaf box_1101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt178 pt177 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw700 := cornerPower qLo qHi (13380763/33554432:ℚ) (2329021976944,2329021976970) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (11785061/33554432:ℚ) (1904427395794,1904427395818) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (20173669/33554432:ℚ) (4464560986317,4464560986345) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (45339493/33554432:ℚ) (16113764967420,16113764967475) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw7,pw44,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower qLo qHi (31211689/67108864:ℚ) (2972071273795,2972071273822) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (27508567/67108864:ℚ) (2432904887334,2432904887360) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (44285783/67108864:ℚ) (5174752788719,5174752788745) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (86228823/67108864:ℚ) (14878492904169,14878492904212) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw704,pw705,pw706,pw707]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt140 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw708 := cornerPower qLo qHi (8915463/16777216:ℚ) (3671194093733,3671194093761) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (7861753/16777216:ℚ) (3007665615759,3007665615786) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (12056057/16777216:ℚ) (5922904571411,5922904571435) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (20444665/16777216:ℚ) (13679966795191,13679966795223) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw708,pw709,pw710,pw711]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt142 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw712 := cornerPower qLo qHi (21350975/33554432:ℚ) (4884508365011,4884508365037) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (20592065/33554432:ℚ) (4612206205008,4612206205035) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (45757889/33554432:ℚ) (16350082525974,16350082526031) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw712,pw713,pw713,pw714]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt183 pt115 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def pw715 := cornerPower qLo qHi (32141803/67108864:ℚ) (3113667187028,3113667187055) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (26578453/67108864:ℚ) (2303819956833,2303819956859) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (51744277/67108864:ℚ) (6622620897022,6622620897044) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (76910101/67108864:ℚ) (12411815709530,12411815709551) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw561,pw17,![pw715,pw716,pw717,pw718]⟩

private def pw719 := cornerPower qLo qHi (18295983/33554432:ℚ) (3824108092646,3824108092674) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (15258449/33554432:ℚ) (2867894851996,2867894852023) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (27841361/33554432:ℚ) (7439159032513,7439159032531) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (36229969/33554432:ℚ) (11292962678497,11292962678509) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw561,pw485,![pw719,pw720,pw721,pw722]⟩

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_leaf box_11101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt145 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw723 := cornerPower qLo qHi (40112015/67108864:ℚ) (4423360233086,4423360233113) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (35385457/67108864:ℚ) (3626198916772,3626198916800) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (52162673/67108864:ℚ) (6707695282284,6707695282305) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (77328497/67108864:ℚ) (12519004260096,12519004260118) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw7,pw485,![pw723,pw724,pw725,pw726]⟩

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_leaf box_11101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt186 pt183 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw727 := cornerPower qLo qHi (41042129/67108864:ℚ) (4587026489782,4587026489809) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (34455343/67108864:ℚ) (3476293298137,3476293298164) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (59621167/67108864:ℚ) (8290210427966,8290210427979) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (68009775/67108864:ℚ) (10213609100146,10213609100150) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw561,pw3,![pw727,pw728,pw729,pw730]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt146 pt186 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw731 := cornerPower qLo qHi (22281089/33554432:ℚ) (5226034891034,5226034891060) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (19661951/33554432:ℚ) (4286405980981,4286405981009) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (28050559/33554432:ℚ) (7527948675212,7527948675230) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (36439167/33554432:ℚ) (11396488503513,11396488503526) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw731,pw732,pw733,pw734]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt188 pt187 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw735 := cornerPower qLo qHi (47152113/67108864:ℚ) (5715562313927,5715562313952) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (45122575/67108864:ℚ) (5330582088321,5330582088347) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (87065615/67108864:ℚ) (15107987401143,15107987401188) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw0,pw485,![pw735,pw736,pw736,pw737]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt187 pt184 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw738 := cornerPower qLo qHi (12900569/16777216:ℚ) (6593838357704,6593838357725) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (12265255/16777216:ℚ) (6086623642734,6086623642757) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (20653863/16777216:ℚ) (13902491147421,13902491147454) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw738,pw739,pw739,pw740]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt189 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half false false

private def box_11110000 : RayRectangle := box_1111000.half true false

private def box_111100000 : RayRectangle := box_11110000.half false false

private def pw741 := cornerPower qLo qHi (78564209/134217728:ℚ) (4279187082389,4279187082416) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (64042127/134217728:ℚ) (3095149247928,3095149247956) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (122762383/134217728:ℚ) (8681430744216,8681430744227) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (131150991/134217728:ℚ) (9640280282571,9640280282576) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw603,pw3,![pw741,pw742,pw743,pw744]⟩

private def pw745 := cornerPower qLo qHi (87464535/134217728:ℚ) (5072616339177,5072616339203) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (71919017/134217728:ℚ) (3719879132481,3719879132508) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (130639273/134217728:ℚ) (9580731675548,9580731675553) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (122250665/134217728:ℚ) (8624145130089,8624145130101) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw603,pw561,![pw745,pw746,pw747,pw748]⟩

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_leaf box_111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt161 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half false true

private def pw749 := cornerPower qLo qHi (11373073/16777216:ℚ) (5399973788907,5399973788933) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (9598447/16777216:ℚ) (4126830185817,4126830185845) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (15889903/16777216:ℚ) (9174808851108,9174808851116) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw561,pw561,![pw749,pw750,pw751,pw751]⟩

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_leaf box_111100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt193 pt188 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 false check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half true true

private def box_111100010 : RayRectangle := box_11110001.half true false

private def pw752 := cornerPower qLo qHi (95434747/134217728:ℚ) (5824541364350,5824541364374) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (80726021/134217728:ℚ) (4467309959345,4467309959372) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (131057669/134217728:ℚ) (9629410253377,9629410253383) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (122669061/134217728:ℚ) (8670973134195,8670973134207) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw561,pw617,![pw752,pw753,pw754,pw755]⟩

private theorem check_111100010 : CornerCheck form profiles criticalQ box_111100010 :=
  cornerCheck_leaf box_111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt166 pt194 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111100011 : RayRectangle := box_11110001.half true true

private def box_1111000110 : RayRectangle := box_111100011.half false false

private def pw756 := cornerPower qLo qHi (45957349/67108864:ℚ) (5487729173790,5487729173815) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (37928731/67108864:ℚ) (4047882959533,4047882959561) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (67288859/67108864:ℚ) (10042544162464,10042544162467) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (58900251/67108864:ℚ) (8131893442045,8131893442059) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw603,pw617,![pw756,pw757,pw758,pw759]⟩

private def pw760 := cornerPower qLo qHi (96364861/134217728:ℚ) (5914770113294,5914770113318) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (79795907/134217728:ℚ) (4386004567035,4386004567062) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (138516163/134217728:ℚ) (10512331310297,10512331310304) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (113350339/134217728:ℚ) (7650402108903,7650402108920) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw603,pw7,![pw760,pw761,pw762,pw763]⟩

private theorem check_1111000110 : CornerCheck form profiles criticalQ box_1111000110 :=
  cornerCheck_leaf box_1111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt167 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111000111 : RayRectangle := box_111100011.half false true

private def pw764 := cornerPower qLo qHi (49942455/67108864:ℚ) (6260852337726,6260852337748) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (42332233/67108864:ℚ) (4817649489684,4817649489711) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (67498057/67108864:ℚ) (10092074543109,10092074543112) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (59109449/67108864:ℚ) (8177718365675,8177718365689) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw561,pw7,![pw764,pw765,pw766,pw767]⟩

private theorem check_1111000111 : CornerCheck form profiles criticalQ box_1111000111 :=
  cornerCheck_leaf box_1111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt196 pt197 pt195 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_111100011 : CornerCheck form profiles criticalQ box_111100011 :=
  cornerCheck_split box_111100011 false check_1111000110 check_1111000111

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_split box_11110001 true check_111100010 check_111100011

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw768 := cornerPower qLo qHi (86534421/134217728:ℚ) (4987384805053,4987384805080) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (72849131/134217728:ℚ) (3796417114498,3796417114526) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (123180779/134217728:ℚ) (8728373113749,8728373113760) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (131569387/134217728:ℚ) (9689070129905,9689070129910) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw561,pw603,![pw768,pw769,pw770,pw771]⟩

private def pw772 := cornerPower qLo qHi (93574519/134217728:ℚ) (5645624788228,5645624788253) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (82586249/134217728:ℚ) (4631567674233,4631567674260) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (116140681/134217728:ℚ) (7951039575262,7951039575277) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (141306505/134217728:ℚ) (10849944405978,10849944405987) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw7,pw603,![pw772,pw773,pw774,pw775]⟩

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_leaf box_111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt199 pt189 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw776 := cornerPower qLo qHi (49012341/67108864:ℚ) (6077054468867,6077054468890) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (43262347/67108864:ℚ) (4986496284222,4986496284248) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (60039563/67108864:ℚ) (8382608139618,8382608139631) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (68428171/67108864:ℚ) (10313377840780,10313377840785) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw7,pw561,![pw776,pw777,pw778,pw779]⟩

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_leaf box_111100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt194 pt200 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def pw780 := cornerPower qLo qHi (94504633/134217728:ℚ) (5734825559555,5734825559579) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (81656135/134217728:ℚ) (4549165197814,4549165197841) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (123599175/134217728:ℚ) (8775408845190,8775408845200) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (131987783/134217728:ℚ) (9737950820910,9737950820915) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw617,pw561,![pw780,pw781,pw782,pw783]⟩

private def pw784 := cornerPower qLo qHi (103404959/134217728:ℚ) (6614144052044,6614144052066) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (89533025/134217728:ℚ) (5264066813312,5264066813337) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (131476065/134217728:ℚ) (9678179821925,9678179821930) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (123087457/134217728:ℚ) (8717894661655,8717894661666) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw617,pw7,![pw784,pw785,pw786,pw787]⟩

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt198 pt202 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half false true

private def box_1111001110 : RayRectangle := box_111100111.half true false

private def pw788 := cornerPower qLo qHi (24738699/33554432:ℚ) (6168700757969,6168700757992) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (21398645/33554432:ℚ) (4901804565525,4901804565552) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (31884405/33554432:ℚ) (9222717066719,9222717066727) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw617,pw617,![pw788,pw789,pw790,pw790]⟩

private def pw791 := cornerPower qLo qHi (102474845/134217728:ℚ) (6520097697766,6520097697787) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (90463139/134217728:ℚ) (5351004684550,5351004684575) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (124017571/134217728:ℚ) (8822537807241,8822537807251) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (132406179/134217728:ℚ) (9786922235957,9786922235961) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw7,pw617,![pw791,pw792,pw793,pw794]⟩

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_leaf box_1111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt202 pt204 pt201 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half true true

private def pw795 := cornerPower qLo qHi (6682813/8388608:ℚ) (6974542335564,6974542335583) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (5900099/8388608:ℚ) (5724917437792,5724917437816) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (7997251/8388608:ℚ) (9270717307063,9270717307070) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw795,pw796,pw797,pw797]⟩

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_leaf box_1111001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt203 pt205 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_split box_111100111 true check_1111001110 check_1111001111

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 false check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 true check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 false check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half false false

private def box_11110100 : RayRectangle := box_1111010.half true false

private def box_111101000 : RayRectangle := box_11110100.half false false

private def box_1111010000 : RayRectangle := box_111101000.half true false

private def pw798 := cornerPower qLo qHi (6300939/8388608:ℚ) (6353507249920,6353507249942) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (5233397/8388608:ℚ) (4734033495803,4734033495830) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (8903413/8388608:ℚ) (10989998198514,10989998198524) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (6806261/8388608:ℚ) (7179844553594,7179844553613) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw603,pw662,![pw798,pw799,pw800,pw801]⟩

private theorem check_1111010000 : CornerCheck form profiles criticalQ box_1111010000 :=
  cornerCheck_leaf box_1111010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt175 pt197 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111010001 : RayRectangle := box_111101000.half true true

private def pw802 := cornerPower qLo qHi (105265187/134217728:ℚ) (6803723366685,6803723366706) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (87672797/134217728:ℚ) (5091773506872,5091773506898) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (146393053/134217728:ℚ) (11475453651835,11475453651848) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (104450013/134217728:ℚ) (6720404116967,6720404116988) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw603,pw645,![pw802,pw803,pw804,pw805]⟩

private theorem check_1111010001 : CornerCheck form profiles criticalQ box_1111010001 :=
  cornerCheck_leaf box_1111010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt176 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_split box_111101000 true check_1111010000 check_1111010001

private def box_111101001 : RayRectangle := box_11110100.half false true

private def box_1111010010 : RayRectangle := box_111101001.half true false

private def pw806 := cornerPower qLo qHi (104335073/134217728:ℚ) (6708686555204,6708686555225) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (88602911/134217728:ℚ) (5177655658122,5177655658148) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (138934559/134217728:ℚ) (10562703224303,10562703224310) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (113768735/134217728:ℚ) (7695208124629,7695208124646) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw561,pw662,![pw806,pw807,pw808,pw809]⟩

private theorem check_1111010010 : CornerCheck form profiles criticalQ box_1111010010 :=
  cornerCheck_leaf box_1111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt207 pt198 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111010011 : RayRectangle := box_111101001.half true true

private def pw810 := cornerPower qLo qHi (27196309/33554432:ℚ) (7167837331709,7167837331728) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (23135339/33554432:ℚ) (5547147666404,5547147666429) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (35718251/33554432:ℚ) (11041201786674,11041201786684) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (27329643/33554432:ℚ) (7223614948691,7223614948710) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw561,pw645,![pw810,pw811,pw812,pw813]⟩

private theorem check_1111010011 : CornerCheck form profiles criticalQ box_1111010011 :=
  cornerCheck_leaf box_1111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt207 pt208 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_split box_111101001 true check_1111010010 check_1111010011

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 false check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half true true

private def box_111101010 : RayRectangle := box_11110101.half false false

private def box_1111010100 : RayRectangle := box_111101010.half true false

private def pw814 := cornerPower qLo qHi (54857675/67108864:ℚ) (7265214416564,7265214416582) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (45805621/67108864:ℚ) (5459041015690,5459041015715) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (75165749/67108864:ℚ) (11968609994832,11968609994849) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (49999925/67108864:ℚ) (6272275066986,6272275067009) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw603,pw687,![pw814,pw815,pw816,pw817]⟩

private theorem check_1111010100 : CornerCheck form profiles criticalQ box_1111010100 :=
  cornerCheck_leaf box_1111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt179 pt208 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111010101 : RayRectangle := box_111101010.half true true

private def pw818 := cornerPower qLo qHi (114165513/134217728:ℚ) (7737788215200,7737788215216) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (95549687/134217728:ℚ) (5835663759582,5835663759607) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (154269943/134217728:ℚ) (12469382828667,12469382828688) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw603,pw0,![pw818,pw819,pw820,pw819]⟩

private theorem check_1111010101 : CornerCheck form profiles criticalQ box_1111010101 :=
  cornerCheck_leaf box_1111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt180 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111101010 : CornerCheck form profiles criticalQ box_111101010 :=
  cornerCheck_split box_111101010 true check_1111010100 check_1111010101

private def box_111101011 : RayRectangle := box_11110101.half false true

private def box_1111010110 : RayRectangle := box_111101011.half true false

private def pw821 := cornerPower qLo qHi (113235399/134217728:ℚ) (7638110102385,7638110102402) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (96479801/134217728:ℚ) (5925955752607,5925955752630) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (146811449/134217728:ℚ) (11527479437984,11527479437998) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (104868409/134217728:ℚ) (6763121205405,6763121205426) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw561,pw687,![pw821,pw822,pw823,pw824]⟩

private theorem check_1111010110 : CornerCheck form profiles criticalQ box_1111010110 :=
  cornerCheck_leaf box_1111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt208 pt211 pt210 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111010111 : RayRectangle := box_111101011.half true true

private def pw825 := cornerPower qLo qHi (58842781/67108864:ℚ) (8119321257443,8119321257457) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (50209123/67108864:ℚ) (6313920088510,6313920088533) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (75374947/67108864:ℚ) (12021448861128,12021448861146) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw561,pw0,![pw825,pw826,pw827,pw826]⟩

private theorem check_1111010111 : CornerCheck form profiles criticalQ box_1111010111 :=
  cornerCheck_leaf box_1111010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt211 pt212 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111101011 : CornerCheck form profiles criticalQ box_111101011 :=
  cornerCheck_split box_111101011 true check_1111010110 check_1111010111

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_split box_11110101 false check_111101010 check_111101011

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 true check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half false true

private def box_11110110 : RayRectangle := box_1111011.half true false

private def box_111101100 : RayRectangle := box_11110110.half false false

private def box_1111011000 : RayRectangle := box_111101100.half true false

private def pw828 := cornerPower qLo qHi (53927561/67108864:ℚ) (7070946059885,7070946059904) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (46735735/67108864:ℚ) (5635773857772,5635773857797) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (67707255/67108864:ℚ) (10141694803158,10141694803162) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (59318647/67108864:ℚ) (8223638258043,8223638258057) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw617,pw662,![pw828,pw829,pw830,pw831]⟩

private theorem check_1111011000 : CornerCheck form profiles criticalQ box_1111011000 :=
  cornerCheck_leaf box_1111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt209 pt203 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111011001 : RayRectangle := box_111101100.half true true

private def pw832 := cornerPower qLo qHi (112305285/134217728:ℚ) (7538909785339,7538909785356) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (97409915/134217728:ℚ) (6016758376378,6016758376402) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (139352955/134217728:ℚ) (10613163951354,10613163951361) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (114187131/134217728:ℚ) (7740110633590,7740110633606) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw617,pw645,![pw832,pw833,pw834,pw835]⟩

private theorem check_1111011001 : CornerCheck form profiles criticalQ box_1111011001 :=
  cornerCheck_leaf box_1111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt210 pt215 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_split box_111101100 true check_1111011000 check_1111011001

private def box_111101101 : RayRectangle := box_11110110.half false true

private def box_1111011010 : RayRectangle := box_111101101.half true false

private def pw836 := cornerPower qLo qHi (111375171/134217728:ℚ) (7440188902477,7440188902494) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (98340029/134217728:ℚ) (6108069601562,6108069601585) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (131894461/134217728:ℚ) (9727040260901,9727040260905) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (123505853/134217728:ℚ) (8764909580396,8764909580407) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw7,pw662,![pw836,pw837,pw838,pw839]⟩

private theorem check_1111011010 : CornerCheck form profiles criticalQ box_1111011010 :=
  cornerCheck_leaf box_1111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt203 pt215 pt206 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111011011 : RayRectangle := box_111101101.half true true

private def pw840 := cornerPower qLo qHi (57912667/67108864:ℚ) (7916849340680,7916849340695) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (51139237/67108864:ℚ) (6500305700087,6500305700108) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (67916453/67108864:ℚ) (10191404827249,10191404827253) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (59527845/67108864:ℚ) (8269652979999,8269652980013) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw7,pw645,![pw840,pw841,pw842,pw843]⟩

private theorem check_1111011011 : CornerCheck form profiles criticalQ box_1111011011 :=
  cornerCheck_leaf box_1111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt215 pt216 pt217 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_split box_111101101 true check_1111011010 check_1111011011

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 false check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half true true

private def box_111101110 : RayRectangle := box_11110111.half false false

private def box_1111011100 : RayRectangle := box_111101110.half true false

private def pw844 := cornerPower qLo qHi (14594431/16777216:ℚ) (8017849417323,8017849417338) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (12668545/16777216:ℚ) (6406862742779,6406862742802) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (17911425/16777216:ℚ) (11092493163458,11092493163468) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (13717121/16777216:ℚ) (7267483448319,7267483448338) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw617,pw687,![pw844,pw845,pw846,pw847]⟩

private theorem check_1111011100 : CornerCheck form profiles criticalQ box_1111011100 :=
  cornerCheck_leaf box_1111011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt210 pt213 pt216 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111011101 : RayRectangle := box_111101110.half true true

private def pw848 := cornerPower qLo qHi (121205611/134217728:ℚ) (8507589287433,8507589287445) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (105286805/134217728:ℚ) (6805938105259,6805938105280) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (147229845/134217728:ℚ) (11579592027535,11579592027550) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw617,pw0,![pw848,pw849,pw850,pw849]⟩

private theorem check_1111011101 : CornerCheck form profiles criticalQ box_1111011101 :=
  cornerCheck_leaf box_1111011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt213 pt214 pt219 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_split box_111101110 true check_1111011100 check_1111011101

private def box_111101111 : RayRectangle := box_11110111.half false true

private def box_1111011110 : RayRectangle := box_111101111.half true false

private def pw851 := cornerPower qLo qHi (120275497/134217728:ℚ) (8404345941175,8404345941188) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (106216919/134217728:ℚ) (6901478832774,6901478832794) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (139771351/134217728:ℚ) (10663713380682,10663713380689) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (114605527/134217728:ℚ) (7785109488884,7785109488901) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw7,pw687,![pw851,pw852,pw853,pw854]⟩

private theorem check_1111011110 : CornerCheck form profiles criticalQ box_1111011110 :=
  cornerCheck_leaf box_1111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt216 pt219 pt218 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111011111 : RayRectangle := box_111101111.half true true

private def pw855 := cornerPower qLo qHi (31181415/33554432:ℚ) (8902510407939,8902510407949) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (27538841/33554432:ℚ) (7311449897062,7311449897080) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (35927449/33554432:ℚ) (11143872222386,11143872222397) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw855,pw856,pw857,pw856]⟩

private theorem check_1111011111 : CornerCheck form profiles criticalQ box_1111011111 :=
  cornerCheck_leaf box_1111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt219 pt220 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_split box_111101111 true check_1111011110 check_1111011111

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 false check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 true check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 false check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw858 := cornerPower qLo qHi (48082227/67108864:ℚ) (5895285727206,5895285727230) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (44192461/67108864:ℚ) (5157480078912,5157480078938) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (52581069/67108864:ℚ) (6793169775405,6793169775426) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (77746893/67108864:ℚ) (12626532602809,12626532602832) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw645,pw3,![pw858,pw859,pw860,pw861]⟩

private def pw862 := cornerPower qLo qHi (26266195/33554432:ℚ) (6783204574257,6783204574278) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (24065453/33554432:ℚ) (5904748305514,5904748305538) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (28259757/33554432:ℚ) (7617126519103,7617126519120) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (36648365/33554432:ℚ) (11500362583201,11500362583215) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw645,pw561,![pw862,pw863,pw864,pw865]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt201 pt223 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw866 := cornerPower qLo qHi (56052439/67108864:ℚ) (7517598313489,7517598313507) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (52999465/67108864:ℚ) (6879043051913,6879043051934) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (78165289/67108864:ℚ) (12734399977529,12734399977553) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw0,pw561,![pw866,pw867,pw867,pw868]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt223 pt224 pt191 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw869 := cornerPower qLo qHi (109514943/134217728:ℚ) (7244192089932,7244192089950) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (100200257/134217728:ℚ) (6292209874381,6292209874404) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (116977473/134217728:ℚ) (8042028678733,8042028678748) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (142143297/134217728:ℚ) (10951956770024,10951956770034) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw645,pw617,![pw869,pw870,pw871,pw872]⟩

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt201 pt205 pt224 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def box_1111101010 : RayRectangle := box_111110101.half false false

private def pw873 := cornerPower qLo qHi (52997447/67108864:ℚ) (6878627914516,6878627914536) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (47665849/67108864:ℚ) (5814576284550,5814576284574) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (60248761/67108864:ℚ) (8428948596838,8428948596851) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (68637369/67108864:ℚ) (10363396323407,10363396323412) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw662,pw617,![pw873,pw874,pw875,pw876]⟩

private def pw877 := cornerPower qLo qHi (110445057/134217728:ℚ) (7341949111529,7341949111547) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (99270143/134217728:ℚ) (6199887426057,6199887426080) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (124435967/134217728:ℚ) (8869759869230,8869759869240) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (132824575/134217728:ℚ) (9835984255950,9835984255954) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw662,pw7,![pw877,pw878,pw879,pw880]⟩

private theorem check_1111101010 : CornerCheck form profiles criticalQ box_1111101010 :=
  cornerCheck_leaf box_1111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt205 pt206 pt227 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111101011 : RayRectangle := box_111110101.half false true

private def pw881 := cornerPower qLo qHi (56982553/67108864:ℚ) (7716270770467,7716270770484) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (52069351/67108864:ℚ) (6688684974464,6688684974485) (by decide +kernel)

private def pw883 := cornerPower qLo qHi (60457959/67108864:ℚ) (8475383273276,8475383273288) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (68846567/67108864:ℚ) (10413504063205,10413504063211) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw645,pw7,![pw881,pw882,pw883,pw884]⟩

private theorem check_1111101011 : CornerCheck form profiles criticalQ box_1111101011 :=
  cornerCheck_leaf box_1111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt227 pt228 pt226 pt229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_split box_111110101 false check_1111101010 check_1111101011

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw885 := cornerPower qLo qHi (30251301/33554432:ℚ) (8485304651450,8485304651462) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (28468955/33554432:ℚ) (7706691368873,7706691368890) (by decide +kernel)

private def pw887 := cornerPower qLo qHi (36857563/33554432:ℚ) (11604584091109,11604584091124) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw885,pw886,pw886,pw887]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt224 pt229 pt225 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def box_1111110000 : RayRectangle := box_111111000.half true false

private def pw888 := cornerPower qLo qHi (28723805/33554432:ℚ) (7816322596193,7816322596209) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (25802147/33554432:ℚ) (6594247067041,6594247067063) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (32093603/33554432:ℚ) (9318809447131,9318809447139) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw662,pw662,![pw888,pw889,pw890,pw890]⟩

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_leaf box_1111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt217 pt228 pt231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111110001 : RayRectangle := box_111111000.half true true

private def pw891 := cornerPower qLo qHi (119345383/134217728:ℚ) (8301568578110,8301568578124) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (107147033/134217728:ℚ) (6997510214771,6997510214791) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (132312857/134217728:ℚ) (9775991450554,9775991450559) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (123924249/134217728:ℚ) (8812017758977,8812017758988) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw662,pw645,![pw891,pw892,pw893,pw894]⟩

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_leaf box_1111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt217 pt218 pt231 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 true check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half false true

private def box_1111110010 : RayRectangle := box_111111001.half true false

private def pw895 := cornerPower qLo qHi (118415269/134217728:ℚ) (8199258702097,8199258702111) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (108077147/134217728:ℚ) (7094030478968,7094030478988) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (124854363/134217728:ℚ) (8917074901108,8917074901118) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (133242971/134217728:ℚ) (9885136762327,9885136762331) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw645,pw662,![pw895,pw896,pw897,pw898]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_leaf box_1111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt228 pt231 pt229 pt233 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half true true

private def pw899 := cornerPower qLo qHi (15358179/16777216:ℚ) (8692983760037,8692983760048) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (14001949/16777216:ℚ) (7508110726428,7508110726446) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (16099101/16777216:ℚ) (9366993362495,9366993362502) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw645,pw645,![pw899,pw900,pw901,pw901]⟩

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_leaf box_1111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt231 pt232 pt233 pt234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 true check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def box_1111110100 : RayRectangle := box_111111010.half true false

private def pw902 := cornerPower qLo qHi (61897773/67108864:ℚ) (8797516865258,8797516865269) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (55542739/67108864:ℚ) (7409539505627,7409539505645) (by decide +kernel)

private def pw904 := cornerPower qLo qHi (68125651/67108864:ℚ) (10241204500523,10241204500528) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (59737043/67108864:ℚ) (8315762393086,8315762393099) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw662,pw687,![pw902,pw903,pw904,pw905]⟩

private theorem check_1111110100 : CornerCheck form profiles criticalQ box_1111110100 :=
  cornerCheck_leaf box_1111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt218 pt221 pt232 pt235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111110101 : RayRectangle := box_111111010.half true true

private def pw906 := cornerPower qLo qHi (128245709/134217728:ℚ) (9304006020992,9304006021000) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (115023923/134217728:ℚ) (7830204544373,7830204544389) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (140189747/134217728:ℚ) (10714351401986,10714351401994) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw662,pw0,![pw906,pw907,pw908,pw907]⟩

private theorem check_1111110101 : CornerCheck form profiles criticalQ box_1111110101 :=
  cornerCheck_leaf box_1111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt221 pt222 pt235 pt236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_split box_111111010 true check_1111110100 check_1111110101

private def box_111111011 : RayRectangle := box_11111101.half false true

private def box_1111110110 : RayRectangle := box_111111011.half true false

private def pw909 := cornerPower qLo qHi (127315595/134217728:ℚ) (9197282742162,9197282742170) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (115954037/134217728:ℚ) (7930796879595,7930796879610) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (132731253/134217728:ℚ) (9825033271672,9825033271676) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (124342645/134217728:ℚ) (8859219066589,8859219066599) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw645,pw687,![pw909,pw910,pw911,pw912]⟩

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_leaf box_1111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt232 pt235 pt234 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111110111 : RayRectangle := box_111111011.half true true

private def pw913 := cornerPower qLo qHi (65882879/67108864:ℚ) (9712000607287,9712000607292) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (59946241/67108864:ℚ) (8361966359532,8361966359545) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (68334849/67108864:ℚ) (10291093708621,10291093708626) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw645,pw0,![pw913,pw914,pw915,pw914]⟩

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_leaf box_1111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt235 pt236 pt237 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_split box_111111011 true check_1111110110 check_1111110111

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw916 := cornerPower qLo qHi (117485155/134217728:ℚ) (8097417833672,8097417833686) (by decide +kernel)

private def pw917 := cornerPower qLo qHi (109007261/134217728:ℚ) (7191037874718,7191037874737) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (117395869/134217728:ℚ) (8087666380067,8087666380082) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (142561693/134217728:ℚ) (11003094968982,11003094968993) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw687,pw7,![pw916,pw917,pw918,pw919]⟩

private def pw920 := cornerPower qLo qHi (60967659/67108864:ℚ) (8588912535758,8588912535770) (by decide +kernel)

private def pw921 := cornerPower qLo qHi (56472853/67108864:ℚ) (7607161895640,7607161895657) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (60667157/67108864:ℚ) (8521912033484,8521912033496) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (69055765/67108864:ℚ) (10463700947510,10463700947516) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw687,pw662,![pw920,pw921,pw922,pw923]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt229 pt233 pt239 pt240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw924 := cornerPower qLo qHi (125455367/134217728:ℚ) (8985202903095,8985202903105) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (117814265/134217728:ℚ) (8133399325908,8133399325922) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (142980089/134217728:ℚ) (11054321036078,11054321036089) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw0,pw662,![pw924,pw925,pw925,pw926]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt239 pt240 pt230 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def pw927 := cornerPower qLo qHi (126385481/134217728:ℚ) (9091014573820,9091014573829) (by decide +kernel)

private def pw928 := cornerPower qLo qHi (116884151/134217728:ℚ) (8031862328848,8031862328863) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (125272759/134217728:ℚ) (8964482773445,8964482773454) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (133661367/134217728:ℚ) (9934379637052,9934379637055) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw687,pw645,![pw927,pw928,pw929,pw930]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_leaf box_1111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt233 pt234 pt240 pt242 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def pw931 := cornerPower qLo qHi (64952765/67108864:ℚ) (9495583899369,9495583899375) (by decide +kernel)

private def pw932 := cornerPower qLo qHi (60876355/67108864:ℚ) (8568534742676,8568534742687) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (69264963/67108864:ℚ) (10513986864138,10513986864145) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw0,pw645,![pw931,pw932,pw932,pw933]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_leaf box_1111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt240 pt242 pt241 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def pw934 := cornerPower qLo qHi (32708911/33554432:ℚ) (9603567259353,9603567259358) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (30205649/33554432:ℚ) (8465017997965,8465017997978) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (32302801/33554432:ℚ) (9415268929296,9415268929302) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw687,pw687,![pw934,pw935,pw936,pw936]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt234 pt237 pt242 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def pw937 := cornerPower qLo qHi (135285807/134217728:ℚ) (10126421525882,10126421525885) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (124761041/134217728:ℚ) (8906513373044,8906513373053) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (133149649/134217728:ℚ) (9874165605573,9874165605577) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw687,pw0,![pw937,pw938,pw939,pw938]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt237 pt238 pt244 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw940 := cornerPower qLo qHi (134355693/134217728:ℚ) (10016297033754,10016297033757) (by decide +kernel)

private def pw941 := cornerPower qLo qHi (125691155/134217728:ℚ) (9011983357419,9011983357428) (by decide +kernel)

private def pw942 := cornerPower qLo qHi (134079763/134217728:ℚ) (9983712762612,9983712762615) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw0,pw687,![pw940,pw941,pw941,pw942]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt242 pt244 pt243 pt246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def pw943 := cornerPower qLo qHi (4337683/4194304:ℚ) (10547198831848,10547198831854) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (4050925/4194304:ℚ) (9463636024243,9463636024250) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw943,pw944,pw944,pw944]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt244 pt245 pt246 pt247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 true check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 false check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 false check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaCompactBox101Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaCompactBox101Chart0.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox101Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

