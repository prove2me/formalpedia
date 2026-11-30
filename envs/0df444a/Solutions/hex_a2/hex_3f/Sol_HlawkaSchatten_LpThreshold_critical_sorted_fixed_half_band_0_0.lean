-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_0_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:23.363043+00:00
-- url     : https://prove2.me/submissions/0a949634-5710-48d8-a3be-506036d40d4b

import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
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
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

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

theorem taylor_lower_of_linear_curvature {f df ddf : ℝ → ℝ} {m c : ℝ}
    (h₁ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (df t) t)
    (h₂ : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt df (ddf t) t)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, m-c*t≤ddf t) :
    f 0+df 0+m/2-c/6≤f 1 := by
  let g := fun t : ℝ => f t+(c/6)*t^3
  let dg := fun t : ℝ => df t+(c/2)*t^2
  have step₁ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt g (dg t) t := by
    have H := (h₁ t ht).add (((hasDerivAt_id t).pow 3).const_mul (c/6))
    convert H using 1 <;> first | rfl | (norm_num [dg]; ring)
  have step₂ (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : HasDerivAt dg (ddf t+c*t) t := by
    have H := (h₂ t ht).add (((hasDerivAt_id t).pow 2).const_mul (c/2))
    convert H using 1 <;> first | rfl | (norm_num; ring)
  have bound (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : m≤ddf t+c*t := by
    linarith only [hm t ht]
  have H := taylor_lower_of_derivatives step₁ step₂ bound
  norm_num [g,dg] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators Topology

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 2100000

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

theorem hasDerivAt_momentRaySlope {ι : Type*} [Fintype ι] {q : ℝ}
    (w x y : ι → ℝ) {t : ℝ} (hne : ∀ i,x i+t*y i≠0) :
    HasDerivAt (momentRaySlope q w x y) (q*(q-1)*momentRayCurvature q w x y t) t := by
  have H (i : ι) :
      HasDerivAt (fun d : ℝ => w i*(q*signedMoment q (x i+d*y i)*y i))
        (q*(q-1)*(w i*|x i+t*y i|^(q-2)*(y i)^2)) t := by
    have ha : HasDerivAt (fun d : ℝ => x i+d*y i) (y i) t := by
      simpa only [id_eq,one_mul] using (((hasDerivAt_id t).mul_const (y i)).const_add (x i))
    have J := ((((hasDerivAt_signedMoment_away q (hne i)).comp t ha).const_mul q).mul_const (y i)).const_mul (w i)
    convert J using 1 <;> first | rfl | ring
  unfold momentRaySlope momentRayCurvature
  rw [Finset.mul_sum]
  exact HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => H i)

theorem momentRay_deficit_taylor {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*B/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  refine taylor_lower_of_derivatives
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (ddf:=fun t => q*(q-1)*momentRayCurvature q a x y t-q*(q-1)*momentRayCurvature q w v z t)
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) ?_
  intro t ht
  rw [←mul_sub]
  exact mul_le_mul_of_nonneg_left (hcurv t ht) (mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le))

theorem momentRay_deficit_taylor_linear {ι κ : Type*} [Fintype ι] [Fintype κ] {q : ℝ} (hq : 1<q)
    (a x y : ι → ℝ) (w v z : κ → ℝ) {B E : ℝ}
    (hpos : ∀ t ∈ Icc (0:ℝ) 1, (∀ i,x i+t*y i≠0) ∧ (∀ i,v i+t*z i≠0))
    (hcurv : ∀ t ∈ Icc (0:ℝ) 1, B-E*t≤momentRayCurvature q a x y t-momentRayCurvature q w v z t) :
    momentRayValue q a x y 0-momentRayValue q w v z 0+
      (momentRaySlope q a x y 0-momentRaySlope q w v z 0)+q*(q-1)*(B-E/3)/2≤
      momentRayValue q a x y 1-momentRayValue q w v z 1 := by
  let C := q*(q-1)
  have hC : 0≤C := mul_nonneg (zero_lt_one.trans hq).le (sub_nonneg.mpr hq.le)
  have lower (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      C*B-(C*E)*t≤C*momentRayCurvature q a x y t-C*momentRayCurvature q w v z t := by
    have H := mul_le_mul_of_nonneg_left (hcurv t ht) hC
    linarith only [H]
  have H := taylor_lower_of_linear_curvature
    (fun t _ => (hasDerivAt_momentRayValue hq a x y t).sub (hasDerivAt_momentRayValue hq w v z t))
    (fun t ht => (hasDerivAt_momentRaySlope a x y (hpos t ht).1).sub
      (hasDerivAt_momentRaySlope w v z (hpos t ht).2)) lower
  simp only [C,Pi.sub_apply] at H
  linarith only [H]


end HlawkaSchatten.Threshold
end

section
open Set
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 5000000

def CornerChart.diag (f : CornerChart) (i : Fin 4) : ℚ := f.offsets i+f.horizontal i+f.vertical i

def CornerChart.diagonalLower (f : CornerChart) (d : ℚ) (i : Fin 4) : ℚ :=
  1-d*(max 0 (f.diag i*f.horizontal i)+max 0 (f.diag i*f.vertical i))

def CornerChart.diagonalGram (f : CornerChart) (p : CornerProfile) (d : ℚ) (s t : Fin 4 → ℚ) : ℚ :=
  ∑ i, (p.weight i/f.diagonalLower d i)*s i*t i

def CornerChart.diagonalMatrix (f : CornerChart) (p : CornerProfile) (d : ℚ) : ℚ × ℚ × ℚ :=
  ⟨p.horizontal-f.diagonalGram p d f.horizontal f.horizontal,
   -f.diagonalGram p d f.horizontal f.vertical,
   p.vertical-f.diagonalGram p d f.vertical f.vertical⟩

def CornerChart.DiagonalValid (f : CornerChart) (p : CornerProfile) (d : ℚ) : Prop :=
  let M := f.diagonalMatrix p d
  p.Nonneg ∧ (∀ i,|f.diag i|=1) ∧ (∀ i,0<f.diagonalLower d i) ∧
    (∑ i,p.weight i)=p.constant+p.horizontal+p.vertical ∧
    (∑ i,p.weight i*f.diag i*f.horizontal i)=p.horizontal ∧
    (∑ i,p.weight i*f.diag i*f.vertical i)=p.vertical ∧ 0<M.1 ∧ M.2.1^2≤M.1*M.2.2

instance (f : CornerChart) (p : CornerProfile) (d : ℚ) : Decidable (f.DiagonalValid p d) := by
  unfold CornerChart.DiagonalValid
  infer_instance

private theorem quadratic_nonnegative {A B C : ℝ} (ha : 0<A) (hD : B^2≤A*C) (u v : ℝ) :
    0≤A*u^2+2*B*u*v+C*v^2 := by
  have h := add_nonneg (sq_nonneg (A*u+B*v)) (mul_nonneg (sub_nonneg.mpr hD) (sq_nonneg v))
  rw [show (A*u+B*v)^2+(A*C-B^2)*v^2=A*(A*u^2+2*B*u*v+C*v^2) by ring] at h
  exact (mul_nonneg_iff_of_pos_left ha).mp h

private theorem matrix_difference {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (H : f.DiagonalValid p d) (s t : ℝ) :
    (∑ i,(p.weight i:ℝ)/(f.diagonalLower d i:ℝ)*((f.horizontal i:ℝ)*s+(f.vertical i:ℝ)*t)^2)
      ≤ (p.horizontal:ℝ)*s^2+(p.vertical:ℝ)*t^2 := by
  have hA : (0:ℝ)<(f.diagonalMatrix p d).1 := by exact_mod_cast H.2.2.2.2.2.2.1
  have hD : (((f.diagonalMatrix p d).2.1:ℚ):ℝ)^2≤
      ((f.diagonalMatrix p d).1:ℝ)*((f.diagonalMatrix p d).2.2:ℝ) := by
    exact_mod_cast H.2.2.2.2.2.2.2
  have P := quadratic_nonnegative hA hD s t
  simp only [CornerChart.diagonalMatrix,CornerChart.diagonalGram,Rat.cast_sub,Rat.cast_neg,
    Rat.cast_sum,Rat.cast_mul,Rat.cast_div] at P
  rw [←sub_nonneg]
  convert P using 1
  simp only [Fin.sum_univ_four]
  ring

private theorem directional_loss {d u a : ℝ} (hl : -d≤u) (hh : u≤0) :
    -(d*max 0 a)≤a*u := by
  calc
    _ = (-d)*max 0 a := by ring
    _ ≤ u*max 0 a := mul_le_mul_of_nonneg_right hl (le_max_left _ _)
    _ ≤ u*a := mul_le_mul_of_nonpos_left (le_max_right _ _) hh
    _ = _ := mul_comm _ _

private theorem row_lower {f : CornerChart} {d : ℚ} {i : Fin 4}
    (habs : |(f.diag i:ℝ)|=1) (hd : 0≤d) {u v t : ℝ}
    (hu : -(d:ℝ)≤u ∧ u≤0) (hv : -(d:ℝ)≤v ∧ v≤0) (ht : t∈Icc (0:ℝ) 1) :
    (f.diagonalLower d i:ℝ)≤|(f.diag i:ℝ)+t*((f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v)| := by
  let x : ℝ := f.diag i
  let a : ℝ := f.horizontal i
  let b : ℝ := f.vertical i
  let m : ℝ := (d:ℝ)*(max 0 (x*a)+max 0 (x*b))
  have hm : 0≤m := mul_nonneg (by exact_mod_cast hd) (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have h₀ := directional_loss hu.1 hu.2 (a:=x*a)
  have h₁ := directional_loss hv.1 hv.2 (a:=x*b)
  have h₂ : -m≤x*(a*u+b*v) := by dsimp [m]; linarith only [h₀,h₁]
  have h₃ := (mul_le_mul_of_nonpos_right ht.2 (neg_nonpos.mpr hm)).trans
    (mul_le_mul_of_nonneg_left h₂ ht.1)
  change |x|=1 at habs
  have hx : x^2=1 := by rw [←sq_abs,habs]; norm_num
  have h₄ : 1-m≤x*(x+t*(a*u+b*v)) := by nlinarith only [hx,h₃]
  have h₅ : (f.diagonalLower d i:ℝ)=1-m := by
    unfold CornerChart.diagonalLower m
    push_cast
    rfl
  rw [h₅]
  calc
    _ ≤ x*(x+t*(a*u+b*v)) := h₄
    _ ≤ |x*(x+t*(a*u+b*v))| := le_abs_self _
    _ = _ := by rw [abs_mul,habs,one_mul]

private theorem inner_curvature_bound {q : ℝ} (hq : 1<q) (hq₂ : q≤2)
    {m a : ℝ} (hm : 0<m) (hm₁ : m≤1) (h : m≤|a|) : |a|^(q-2)≤1/m := by
  calc
    _ ≤ m^(q-2) := Real.rpow_le_rpow_of_nonpos hm h (sub_nonpos.mpr hq₂)
    _ ≤ m^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_ge hm hm₁ (by linarith only [hq])
    _ = _ := by rw [Real.rpow_neg_one,one_div]

private theorem outer_point_bounds {d u t : ℝ} (hd : d<1)
    (hu : -d≤u ∧ u≤0) (ht : t∈Icc (0:ℝ) 1) : 0<1+t*u ∧ 1+t*u≤1 := by
  have h₁ := mul_le_mul_of_nonpos_right ht.2 hu.2
  have h₂ := mul_nonpos_of_nonneg_of_nonpos ht.1 hu.2
  constructor <;> linarith only [hd,hu.1,h₁,h₂]

theorem cornerDiagonal_sound {q x y : ℝ} {f : CornerChart} {p : CornerProfile} {d : ℚ}
    (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1) (H : f.DiagonalValid p d)
    (hx : 1-(d:ℝ)≤x ∧ x≤1) (hy : 1-(d:ℝ)≤y ∧ y≤1) : f.residual p q x y≤0 := by
  let u := x-1
  let v := y-1
  let a : Fin 2 → ℝ := ![(p.horizontal:ℝ),(p.vertical:ℝ)]
  let ones : Fin 2 → ℝ := fun _ => 1
  let direction : Fin 2 → ℝ := ![u,v]
  let w : Fin 4 → ℝ := fun i => p.weight i
  let b : Fin 4 → ℝ := fun i => f.diag i
  let z : Fin 4 → ℝ := fun i => (f.horizontal i:ℝ)*u+(f.vertical i:ℝ)*v
  let m : Fin 4 → ℝ := fun i => f.diagonalLower d i
  have hu : -(d:ℝ)≤u ∧ u≤0 := by dsimp [u]; constructor <;> linarith only [hx.1,hx.2]
  have hv : -(d:ℝ)≤v ∧ v≤0 := by dsimp [v]; constructor <;> linarith only [hy.1,hy.2]
  have hd' : (d:ℝ)<1 := by exact_mod_cast hd₁
  have hb (i : Fin 4) : |b i|=1 := by dsimp [b]; exact_mod_cast H.2.1 i
  have hM (i : Fin 4) : 0<m i := by dsimp [m]; exact_mod_cast H.2.2.1 i
  have hM₁ (i : Fin 4) : m i≤1 := by
    have h := mul_nonneg hd (add_nonneg (le_max_left 0 (f.diag i*f.horizontal i))
      (le_max_left 0 (f.diag i*f.vertical i)))
    dsimp [m]
    exact_mod_cast (sub_le_self 1 h : f.diagonalLower d i≤1)
  have hA (i : Fin 2) : 0≤a i := by
    fin_cases i
    · change (0:ℝ)≤(p.horizontal:ℝ)
      exact_mod_cast H.1.2.1
    · change (0:ℝ)≤(p.vertical:ℝ)
      exact_mod_cast H.1.2.2
  have hw (i : Fin 4) : 0≤w i := by dsimp [w]; exact_mod_cast H.1.1 i
  have hSides (i : Fin 2) : -(d:ℝ)≤direction i ∧ direction i≤0 := by
    fin_cases i
    · exact hu
    · exact hv
  have hOuter (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 2) :
      0<ones i+t*direction i ∧ ones i+t*direction i≤1 :=
    outer_point_bounds hd' (hSides i) ht
  have hInner (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (i : Fin 4) : m i≤|b i+t*z i| :=
    row_lower (hb i) hd hu hv ht
  have hCurv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      0≤momentRayCurvature q a ones direction t-momentRayCurvature q w b z t := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ i,w i/m i*(z i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [div_eq_mul_inv]
        have h := inner_curvature_bound hq hq₂ (hM i) (hM₁ i) (hInner t ht i)
        rw [one_div] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw i)) (sq_nonneg _)
      _ ≤ (p.horizontal:ℝ)*u^2+(p.vertical:ℝ)*v^2 := matrix_difference H u v
      _ = ∑ i,a i*(direction i)^2 := by rw [Fin.sum_univ_two]; rfl
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hl,hh⟩ := hOuter t ht i
        have h : (1:ℝ)≤|ones i+t*direction i|^(q-2) := by
          rw [abs_of_pos hl,←Real.rpow_zero (ones i+t*direction i)]
          exact Real.rpow_le_rpow_of_exponent_ge hl hh (sub_nonpos.mpr hq₂)
        have hwq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hA i)) (sq_nonneg (direction i))
        simpa only [mul_one] using hwq
  have hz (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      (∀ i,ones i+t*direction i≠0) ∧ (∀ i,b i+t*z i≠0) :=
    ⟨fun i => (hOuter t ht i).1.ne',fun i => abs_pos.mp ((hM i).trans_le (hInner t ht i))⟩
  have hT := momentRay_deficit_taylor hq a ones direction w b z hz hCurv
  have hMoment (i : Fin 4) : moment q (b i)=1 := by unfold moment; rw [hb,Real.one_rpow]
  have hSigned (i : Fin 4) : signedMoment q (b i)=b i := by
    rcases le_total 0 (b i) with h | h
    · have hB : b i=1 := by simpa only [abs_of_nonneg h] using hb i
      rw [hB]
      norm_num [signedMoment]
    · have hB : b i= -1 := by have J := hb i; rw [abs_of_nonpos h] at J; linarith only [J]
      rw [hB]
      norm_num [signedMoment]
  have hMass : (∑ i,w i)=(p.constant:ℝ)+(p.horizontal:ℝ)+(p.vertical:ℝ) := by
    dsimp [w]
    exact_mod_cast H.2.2.2.1
  have gX : (∑ i,w i*b i*(f.horizontal i:ℝ))=(p.horizontal:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.1
  have gY : (∑ i,w i*b i*(f.vertical i:ℝ))=(p.vertical:ℝ) := by
    dsimp [w,b]
    exact_mod_cast H.2.2.2.2.2.1
  have hStart : momentRayValue q a ones direction 0-momentRayValue q w b z 0= -(p.constant:ℝ) := by
    simp only [momentRayValue,zero_mul,add_zero,hMoment,mul_one,hMass]
    rw [Fin.sum_univ_two]
    simp [a,ones,moment]
  have hSlope : momentRaySlope q a ones direction 0=momentRaySlope q w b z 0 := by
    simp only [momentRaySlope,zero_mul,add_zero,hSigned]
    have hOut : (∑ i,a i*(q*signedMoment q (ones i)*direction i))=q*((p.horizontal:ℝ)*u+(p.vertical:ℝ)*v) := by
      rw [Fin.sum_univ_two]
      simp [a,ones,direction,signedMoment]
      ring
    rw [hOut,←gX,←gY]
    simp only [Fin.sum_univ_four,z]
    ring
  have hIn (i : Fin 4) : b i+z i=(f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y := by
    dsimp [b,z,u,v,CornerChart.diag]
    push_cast
    ring
  have hEnd : momentRayValue q a ones direction 1=(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y := by
    simp only [momentRayValue,Fin.sum_univ_two,one_mul]
    dsimp [a,ones,direction,u,v]
    rw [show (1:ℝ)+(x-1)=x by ring,show (1:ℝ)+(y-1)=y by ring]
  rw [hStart,hSlope,sub_self,hEnd] at hT
  simp only [momentRayValue,one_mul,hIn,w,mul_zero,zero_div,add_zero] at hT
  unfold CornerChart.residual
  linarith only [hT]

def RayRectangle.Diagonal (D : RayRectangle) (d : ℚ) : Prop :=
  1-d≤D.horizontal.lo ∧ D.horizontal.hi≤1 ∧ 1-d≤D.vertical.lo ∧ D.vertical.hi≤1

instance (D : RayRectangle) (d : ℚ) : Decidable (D.Diagonal d) := by
  unfold RayRectangle.Diagonal
  infer_instance

theorem cornerCheck_diagonal {f : CornerChart} {ps : List CornerProfile} {q : ℝ} {d : ℚ}
    (rect : RayRectangle) (hq : 1<q) (hq₂ : q≤2) (hd : 0≤d) (hd₁ : d<1)
    (hr : rect.Diagonal d) (H : ps.Forall (fun p => f.DiagonalValid p d)) : CornerCheck f ps q rect := by
  intro x y hx hy
  apply List.forall_iff_forall_mem.mpr
  intro p hp
  have h₀ : 1-(d:ℝ)≤rect.horizontal.lo := by exact_mod_cast hr.1
  have h₁ : (rect.horizontal.hi:ℝ)≤1 := by exact_mod_cast hr.2.1
  have h₂ : 1-(d:ℝ)≤rect.vertical.lo := by exact_mod_cast hr.2.2.1
  have h₃ : (rect.vertical.hi:ℝ)≤1 := by exact_mod_cast hr.2.2.2
  exact cornerDiagonal_sound hq hq₂ hd hd₁ (List.forall_iff_forall_mem.mp H p hp)
    ⟨h₀.trans hx.1,hx.2.trans h₁⟩ ⟨h₂.trans hy.1,hy.2.trans h₃⟩


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfDirectBox0Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(557/1000:ℚ), (391/1000:ℚ), (13/250:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)] ![(33557/100000:ℚ), (33391/100000:ℚ), (8263/25000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)] ![(28557/100000:ℚ), (28391/100000:ℚ), (10763/25000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)] ![(23557/100000:ℚ), (38391/100000:ℚ), (9513/25000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)] ![(23557/100000:ℚ), (33391/100000:ℚ), (10763/25000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (1/6:ℚ), (1/6:ℚ), (1/6:ℚ)] ![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)] ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)] ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)] ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)]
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

private def diagRadius : ℚ := (1/32:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (557/1000:ℚ) (3955396406086,3955396406114) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1443/1000:ℚ) (17882620592184,17882620592257) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (8/25:ℚ) (1643165364849,1643165364872) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (59/50:ℚ) (12999608885876,12999608885902) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (41/50:ℚ) (7301266285538,7301266285556) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1619/4000:ℚ) (2384547067669,2384547067695) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4381/4000:ℚ) (11551198269142,11551198269157) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (3619/4000:ℚ) (8532954858648,8532954858660) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (671/4000:ℚ) (590363070428,590363070443) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (3329/4000:ℚ) (7474897977556,7474897977574) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2671/4000:ℚ) (5272536599727,5272536599753) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_leaf box_0000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw15 := cornerPower qLo qHi (403/2000:ℚ) (789408946812,789408946828) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (2097/2000:ℚ) (10779539241715,10779539241724) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (1903/2000:ℚ) (9242272006551,9242272006559) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw15,pw16,pw17,pw15]⟩

private def pw18 := cornerPower qLo qHi (197/4000:ℚ) (84627773694,84627773700) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (2803/4000:ℚ) (5691455112124,5691455112148) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (3197/4000:ℚ) (7010607313399,7010607313419) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (2197/4000:ℚ) (3868524150272,3868524150300) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw18,pw19,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw24 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (83/1000:ℚ) (193543820748,193543820756) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (917/1000:ℚ) (8716794512523,8716794512534) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (1083/1000:ℚ) (11347097987332,11347097987345) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw25,pw26,pw27,pw25]⟩

private def pw28 := cornerPower qLo qHi (277/4000:ℚ) (145247555210,145247555217) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (2277/4000:ℚ) (4094157005173,4094157005201) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (3723/4000:ℚ) (8924862725400,8924862725410) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (1723/4000:ℚ) (2631847947923,2631847947950) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw28,pw29,pw30,pw31]⟩

private def gap2Cap : ℚ := pw22.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw32 := cornerPower qLo qHi (101/400:ℚ) (1128773242532,1128773242552) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (299/400:ℚ) (6304904122558,6304904122581) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (501/400:ℚ) (14288085574874,14288085574911) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (31/2000:ℚ) (13543895767,13543895771) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (969/2000:ℚ) (3171045289517,3171045289544) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1031/2000:ℚ) (3498591466954,3498591466981) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (2031/2000:ℚ) (10246780543649,10246780543653) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw13.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw39 := cornerPower qLo qHi (733/8000:ℚ) (226376371316,226376371325) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (5267/8000:ℚ) (5155692861174,5155692861200) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (4733/8000:ℚ) (4352134197292,4352134197319) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (6733/8000:ℚ) (7608794111216,7608794111233) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (43/1600:ℚ) (32402329038,32402329042) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (843/1600:ℚ) (3621737492965,3621737492993) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (1157/1600:ℚ) (5982166284606,5982166284630) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def pw46 := cornerPower qLo qHi (1163/8000:ℚ) (470519497453,470519497466) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (3163/8000:ℚ) (2297601476587,2297601476612) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (6837/8000:ℚ) (7795911011882,7795911011898) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (4837/8000:ℚ) (4504677074039,4504677074066) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw50 := cornerPower qLo qHi (103/1000:ℚ) (272510988476,272510988486) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (353/1000:ℚ) (1919728737613,1919728737637) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (647/1000:ℚ) (5015224469903,5015224469929) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (897/1000:ℚ) (8417396644399,8417396644412) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw50,pw51,pw52,pw53]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw54 := cornerPower qLo qHi (689/8000:ℚ) (205220040614,205220040623) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3689/8000:ℚ) (2932008302209,2932008302236) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (6311/8000:ℚ) (6866917793392,6866917793413) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (5311/8000:ℚ) (5224124038283,5224124038309) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1039/16000:ℚ) (131174676228,131174676234) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (7039/16000:ℚ) (2721373051895,2721373051922) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (10961/16000:ℚ) (5490836591751,5490836591776) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (12961/16000:ℚ) (7161521454301,7161521454320) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (1987/16000:ℚ) (366561980482,366561980494) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (5987/16000:ℚ) (2105535220423,2105535220448) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (12013/16000:ℚ) (6349245007272,6349245007295) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw62,pw63,pw64,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw67 := cornerPower qLo qHi (587/3200:ℚ) (680230801802,680230801817) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (987/3200:ℚ) (1550062205598,1550062205620) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2613/3200:ℚ) (7252814151735,7252814151754) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (2213/3200:ℚ) (5573638939043,5573638939068) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := pw65.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt12 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw71 := cornerPower qLo qHi (649/4000:ℚ) (559979818793,559979818807) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (1149/4000:ℚ) (1384721623411,1384721623432) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2851/4000:ℚ) (5846702794846,5846702794870) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (3351/4000:ℚ) (7553344015790,7553344015807) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt13 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw75 := cornerPower qLo qHi (4583/32000:ℚ) (459506286658,459506286671) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (10583/32000:ℚ) (1731251832774,1731251832798) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (23417/32000:ℚ) (6096062495326,6096062495349) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (25417/32000:ℚ) (6941655123901,6941655123921) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (6479/32000:ℚ) (795432705342,795432705359) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (8479/32000:ℚ) (1218386732202,1218386732222) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (25521/32000:ℚ) (6986727475469,6986727475489) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (23521/32000:ℚ) (6139029384394,6139029384417) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw84.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw85 := cornerPower qLo qHi (5531/32000:ℚ) (619027111873,619027111887) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (9531/32000:ℚ) (1466531796851,1466531796873) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (24469/32000:ℚ) (6535794138122,6535794138144) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw85,pw86,pw87,pw87]⟩

private def pw88 := cornerPower qLo qHi (307/1600:ℚ) (730484556769,730484556785) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (407/1600:ℚ) (1142087190027,1142087190047) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1193/1600:ℚ) (6279856373358,6279856373381) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1293/1600:ℚ) (7134391850423,7134391850442) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw88,pw89,pw90,pw91]⟩

private def gap7Cap : ℚ := pw83.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def pw92 := cornerPower qLo qHi (443/2000:ℚ) (917153253366,917153253384) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1557/2000:ℚ) (6724329489016,6724329489037) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw24,pw24,![pw92,pw92,pw93,pw93]⟩

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_leaf box_0011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def pw94 := cornerPower qLo qHi (71/2000:ℚ) (50369345187,50369345192) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (1571/2000:ℚ) (6820412506746,6820412506767) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2429/2000:ℚ) (13607141561841,13607141561873) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw94,pw95,pw96,pw94]⟩

private def pw97 := cornerPower qLo qHi (751/4000:ℚ) (705750921899,705750921914) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1751/4000:ℚ) (2699957382247,2699957382274) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (4249/4000:ℚ) (11004451458221,11004451458231) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1249/4000:ℚ) (1580539428647,1580539428670) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw97,pw98,pw99,pw100]⟩

private def gap8Cap : ℚ := pw22.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw22 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_leaf box_01000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt24 pt7 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw101 := cornerPower qLo qHi (77/500:ℚ) (515526280811,515526280824) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (327/500:ℚ) (5101497131552,5101497131578) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (673/500:ℚ) (16015171024868,16015171024922) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw101,pw102,pw103,pw101]⟩

private def pw104 := cornerPower qLo qHi (49/160:ℚ) (1532674338576,1532674338598) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (191/160:ℚ) (13240513558893,13240513558921) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (31/160:ℚ) (741830764713,741830764729) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw104,pw104,pw105,pw106]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw23.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw107 := cornerPower qLo qHi (391/1000:ℚ) (2257436036193,2257436036219) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (1609/1000:ℚ) (21251206147581,21251206147692) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw107,pw107,pw108,pw107]⟩

private def pw109 := cornerPower qLo qHi (2173/4000:ℚ) (3801758427051,3801758427079) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (173/4000:ℚ) (68879365323,68879365328) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5827/4000:ℚ) (18153448629998,18153448630074) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw109,pw110,pw111,pw110]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt28 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw112 := cornerPower qLo qHi (2111/8000:ℚ) (1210425090788,1210425090809) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (7889/8000:ℚ) (9780980622761,9780980622766) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (3889/8000:ℚ) (3187918846631,3187918846658) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw112,pw112,pw113,pw114]⟩

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt25 pt12 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw115 := cornerPower qLo qHi (3059/8000:ℚ) (2179021412751,2179021412777) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (1059/8000:ℚ) (405597621014,405597621026) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (8941/8000:ℚ) (11927447672859,11927447672877) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2941/8000:ℚ) (2047308461916,2047308461941) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw115,pw116,pw117,pw118]⟩

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw119 := cornerPower qLo qHi (1637/8000:ℚ) (808900988314,808900988330) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2637/8000:ℚ) (1722185785053,1722185785077) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (7363/8000:ℚ) (8767697967213,8767697967224) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (4363/8000:ℚ) (3825355548327,3825355548355) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower qLo qHi (3883/16000:ℚ) (1060042314783,1060042314802) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (14117/16000:ℚ) (8199995120097,8199995120111) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10117/16000:ℚ) (4835977996216,4835977996243) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw123,pw123,pw124,pw125]⟩

private def gap11Cap : ℚ := pw65.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt32 pt17 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw126 := cornerPower qLo qHi (4831/16000:ℚ) (1498607958537,1498607958560) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (2831/16000:ℚ) (642425434089,642425434104) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (15169/16000:ℚ) (9189406514221,9189406514230) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (9169/16000:ℚ) (4137702116555,4137702116583) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw126,pw127,pw128,pw129]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt30 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def box_0110101000 : RayRectangle := box_011010100.half false false

private def pw130 := cornerPower qLo qHi (3409/16000:ℚ) (862400113380,862400113397) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (4409/16000:ℚ) (1296492102008,1296492102029) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (13591/16000:ℚ) (7721043047059,7721043047075) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (10591/16000:ℚ) (5199979614398,5199979614424) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw130,pw131,pw132,pw133]⟩

private def pw134 := cornerPower qLo qHi (7427/32000:ℚ) (987643815157,987643815175) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (26573/32000:ℚ) (7448668423393,7448668423411) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (22573/32000:ℚ) (5751511322462,5751511322486) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw134,pw134,pw135,pw136]⟩

private def gap13Cap : ℚ := pw83.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101000 : CornerCheck form profiles criticalQ box_0110101000 :=
  cornerCheck_leaf box_0110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt35 pt20 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_0110101001 : RayRectangle := box_011010100.half false true

private def box_01101010010 : RayRectangle := box_0110101001.half true false

private def box_011010100100 : RayRectangle := box_01101010010.half false false

private def pw137 := cornerPower qLo qHi (6953/32000:ℚ) (889621210994,889621211012) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (7953/32000:ℚ) (1100782620899,1100782620918) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (26047/32000:ℚ) (7216333685598,7216333685616) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (23047/32000:ℚ) (5944104778090,5944104778114) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (13567/64000:ℚ) (855493801071,855493801088) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (15567/64000:ℚ) (1063830828880,1063830828899) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (50433/64000:ℚ) (6855065102883,6855065102904) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (48433/64000:ℚ) (6429220969445,6429220969468) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw83,pw24,![pw141,pw142,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (2903/12800:ℚ) (952157763999,952157764017) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (10297/12800:ℚ) (7083081214776,7083081214796) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (9497/12800:ℚ) (6230911217127,6230911217150) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw145,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap14Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw149.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw149 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := pw148.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100100 : CornerCheck form profiles criticalQ box_011010100100 :=
  cornerCheck_leaf box_011010100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_011010100101 : RayRectangle := box_01101010010.half false true

private def pw150 := cornerPower qLo qHi (3781/16000:ℚ) (1016248470351,1016248470370) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3281/16000:ℚ) (811643857779,811643857796) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (12719/16000:ℚ) (6950747595531,6950747595551) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (12219/16000:ℚ) (6522675104525,6522675104547) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw24,pw83,![pw150,pw151,pw152,pw153]⟩

private def gap16Cap : ℚ := pw148.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw148 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100101 : CornerCheck form profiles criticalQ box_011010100101 :=
  cornerCheck_leaf box_011010100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt39 pt23 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_01101010010 : CornerCheck form profiles criticalQ box_01101010010 :=
  cornerCheck_split box_01101010010 false check_011010100100 check_011010100101

private def box_01101010011 : RayRectangle := box_0110101001.half true true

private def box_011010100110 : RayRectangle := box_01101010011.half false false

private def pw154 := cornerPower qLo qHi (15463/64000:ℚ) (1052588151611,1052588151630) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (13463/64000:ℚ) (845123066314,845123066331) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (52537/64000:ℚ) (7313839204877,7313839204896) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (46537/64000:ℚ) (6034904024212,6034904024236) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw83,pw65,![pw154,pw155,pw156,pw157]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw149.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw149 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100110 : CornerCheck form profiles criticalQ box_011010100110 :=
  cornerCheck_leaf box_011010100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt36 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_011010100111 : RayRectangle := box_01101010011.half false true

private def box_0110101001110 : RayRectangle := box_011010100111.half false false

private def pw158 := cornerPower qLo qHi (29639/128000:ℚ) (984010527397,984010527415) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (27639/128000:ℚ) (880866406041,880866406058) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (102361/128000:ℚ) (7016799266175,7016799266195) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (96361/128000:ℚ) (6376177227795,6376177227818) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw148,pw83,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (6307/25600:ℚ) (1085629553335,1085629553354) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (5107/25600:ℚ) (776978125152,776978125168) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (20893/25600:ℚ) (7246766009755,7246766009774) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (18893/25600:ℚ) (6178478902559,6178478902582) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw148,pw65,![pw162,pw163,pw164,pw165]⟩

private def pw166 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw167 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap18Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw167.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw167 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101001110 : CornerCheck form profiles criticalQ box_0110101001110 :=
  cornerCheck_leaf box_0110101001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_0110101001111 : RayRectangle := box_011010100111.half false true

private def pw168 := cornerPower qLo qHi (2009/8000:ℚ) (1119046347495,1119046347515) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1509/8000:ℚ) (710971153291,710971153307) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6491/8000:ℚ) (7179921156185,7179921156204) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (5991/8000:ℚ) (6323295849547,6323295849569) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw24,pw65,![pw168,pw169,pw170,pw171]⟩

private def gap19Cap : ℚ := pw166.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_uniform pw166 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101001111 : CornerCheck form profiles criticalQ box_0110101001111 :=
  cornerCheck_leaf box_0110101001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_011010100111 : CornerCheck form profiles criticalQ box_011010100111 :=
  cornerCheck_split box_011010100111 false check_0110101001110 check_0110101001111

private theorem check_01101010011 : CornerCheck form profiles criticalQ box_01101010011 :=
  cornerCheck_split box_01101010011 false check_011010100110 check_011010100111

private theorem check_0110101001 : CornerCheck form profiles criticalQ box_0110101001 :=
  cornerCheck_split box_0110101001 true check_01101010010 check_01101010011

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_split box_011010100 false check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw172 := cornerPower qLo qHi (67/256:ℚ) (1194785788035,1194785788056) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (51/256:ℚ) (775290850464,775290850481) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (221/256:ℚ) (7921433907345,7921433907360) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (173/256:ℚ) (5373399252710,5373399252736) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw172,pw173,pw174,pw175]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw84.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_leaf box_0110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt33 pt36 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def box_01101010110 : RayRectangle := box_0110101011.half false false

private def pw176 := cornerPower qLo qHi (17359/64000:ℚ) (1264365523033,1264365523054) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (11359/64000:ℚ) (645575373187,645575373202) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (54641/64000:ℚ) (7783489764203,7783489764219) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (44641/64000:ℚ) (5649875300845,5649875300870) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw83,pw22,![pw176,pw177,pw178,pw179]⟩

private theorem check_01101010110 : CornerCheck form profiles criticalQ box_01101010110 :=
  cornerCheck_leaf box_01101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt45 pt41 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_01101010111 : RayRectangle := box_0110101011.half false true

private def box_011010101110 : RayRectangle := box_01101010111.half true false

private def box_0110101011100 : RayRectangle := box_011010101110.half false false

private def pw180 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (16411/64000:ℚ) (1156687259689,1156687259709) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (12411/64000:ℚ) (742874060575,742874060591) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (53589/64000:ℚ) (7547316149161,7547316149178) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (45589/64000:ℚ) (5841218745217,5841218745241) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw83,pw180,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (33431/128000:ℚ) (1190887700923,1190887700943) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (23431/128000:ℚ) (677982223410,677982223426) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (106569/128000:ℚ) (7479458275595,7479458275612) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (92569/128000:ℚ) (5983088238041,5983088238064) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw148,pw180,![pw185,pw186,pw187,pw188]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw84.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011100 : CornerCheck form profiles criticalQ box_0110101011100 :=
  cornerCheck_leaf box_0110101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt47 pt43 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_0110101011101 : RayRectangle := box_011010101110.half false true

private def box_01101010111010 : RayRectangle := box_0110101011101.half true false

private def pw189 := cornerPower qLo qHi (5/64:ℚ) (175838397709,175838397717) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (32483/128000:ℚ) (1137809355452,1137809355472) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (24483/128000:ℚ) (726858005700,726858005716) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (105517/128000:ℚ) (7362772871355,7362772871374) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (93517/128000:ℚ) (6080493906912,6080493906935) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw148,pw189,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (8273/32000:ℚ) (1171804626254,1171804626274) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5773/32000:ℚ) (662501159990,662501160005) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (26227/32000:ℚ) (7295533921516,7295533921534) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (23727/32000:ℚ) (6224465179068,6224465179091) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw24,pw189,![pw194,pw195,pw196,pw197]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (5/64:ℚ) pw84.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((5/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010111010 : CornerCheck form profiles criticalQ box_01101010111010 :=
  cornerCheck_leaf box_01101010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt49 pt44 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_01101010111011 : RayRectangle := box_0110101011101.half true true

private def box_011010101110110 : RayRectangle := box_01101010111011.half false false

private def pw198 := cornerPower qLo qHi (2623/10240:ℚ) (1154760819895,1154760819915) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1903/10240:ℚ) (694404385451,694404385466) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (8417/10240:ℚ) (7329124938117,7329124938135) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (7537/10240:ℚ) (6152324113079,6152324113102) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw166,pw189,![pw198,pw199,pw200,pw201]⟩

private def pw202 := cornerPower qLo qHi (67471/256000:ℚ) (1208125495797,1208125495817) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (45471/256000:ℚ) (646363746158,646363746173) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (212529/256000:ℚ) (7445614227543,7445614227561) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (186529/256000:ℚ) (6054493183358,6054493183381) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw166,pw180,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw207 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw207.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw207 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw208 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def gap24Cap : ℚ := cornerSeparatedError qHi (5/64:ℚ) (3/32:ℚ) pw208.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((5/64:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw208 (B:=(5/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101110110 : CornerCheck form profiles criticalQ box_011010101110110 :=
  cornerCheck_leaf box_011010101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt48 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_011010101110111 : RayRectangle := box_01101010111011.half false true

private def pw209 := cornerPower qLo qHi (851/3200:ℚ) (1225454546600,1225454546620) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (551/3200:ℚ) (615306096213,615306096228) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2649/3200:ℚ) (7411826861589,7411826861607) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2349/3200:ℚ) (6126210296063,6126210296086) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw24,pw180,![pw209,pw210,pw211,pw212]⟩

private def gap25Cap : ℚ := pw206.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_uniform pw206 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101110111 : CornerCheck form profiles criticalQ box_011010101110111 :=
  cornerCheck_leaf box_011010101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_01101010111011 : CornerCheck form profiles criticalQ box_01101010111011 :=
  cornerCheck_split box_01101010111011 false check_011010101110110 check_011010101110111

private theorem check_0110101011101 : CornerCheck form profiles criticalQ box_0110101011101 :=
  cornerCheck_split box_0110101011101 true check_01101010111010 check_01101010111011

private theorem check_011010101110 : CornerCheck form profiles criticalQ box_011010101110 :=
  cornerCheck_split box_011010101110 false check_0110101011100 check_0110101011101

private def box_011010101111 : RayRectangle := box_01101010111.half true true

private def box_0110101011110 : RayRectangle := box_011010101111.half false false

private def pw213 := cornerPower qLo qHi (35327/128000:ℚ) (1299697776719,1299697776740) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (21327/128000:ℚ) (584056776030,584056776045) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (108673/128000:ℚ) (7714853598019,7714853598035) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (90673/128000:ℚ) (5790024736852,5790024736877) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw148,pw22,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw217.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw217 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011110 : CornerCheck form profiles criticalQ box_0110101011110 :=
  cornerCheck_leaf box_0110101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt46 pt48 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_0110101011111 : RayRectangle := box_011010101111.half false true

private def box_01101010111110 : RayRectangle := box_0110101011111.half false false

private def pw218 := cornerPower qLo qHi (71263/256000:ℚ) (1317498354572,1317498354593) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (41263/256000:ℚ) (554157541240,554157541254) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (216737/256000:ℚ) (7680619718276,7680619718292) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (182737/256000:ℚ) (5860573720191,5860573720215) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw166,pw22,![pw218,pw219,pw220,pw221]⟩

private theorem check_01101010111110 : CornerCheck form profiles criticalQ box_01101010111110 :=
  cornerCheck_leaf box_01101010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_01101010111111 : RayRectangle := box_0110101011111.half false true

private def box_011010101111110 : RayRectangle := box_01101010111111.half true false

private def pw222 := cornerPower qLo qHi (7/64:ℚ) (299723761657,299723761667) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (69367/256000:ℚ) (1262374713226,1262374713247) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (43367/256000:ℚ) (599606299917,599606299931) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (214633/256000:ℚ) (7562780074458,7562780074475) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (184633/256000:ℚ) (5957242230876,5957242230900) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw166,pw222,![pw223,pw224,pw225,pw226]⟩

private def pw227 := cornerPower qLo qHi (8747/32000:ℚ) (1279985715233,1279985715254) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (5247/32000:ℚ) (569410887671,569410887685) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (26753/32000:ℚ) (7528797165425,7528797165442) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (23253/32000:ℚ) (6028533604608,6028533604631) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw24,pw222,![pw227,pw228,pw229,pw230]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (7/64:ℚ) pw217.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((7/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw217 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101111110 : CornerCheck form profiles criticalQ box_011010101111110 :=
  cornerCheck_leaf box_011010101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt56 pt53 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_011010101111111 : RayRectangle := box_01101010111111.half true true

private def pw231 := cornerPower qLo qHi (1123/4000:ℚ) (1335388140678,1335388140699) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (623/4000:ℚ) (524842204583,524842204597) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (3377/4000:ℚ) (7646442061261,7646442061278) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (2877/4000:ℚ) (5931437543353,5931437543377) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw24,pw22,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (7/64:ℚ) (1/8:ℚ) pw235.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((7/64:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw235 (B:=(7/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101111111 : CornerCheck form profiles criticalQ box_011010101111111 :=
  cornerCheck_leaf box_011010101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_01101010111111 : CornerCheck form profiles criticalQ box_01101010111111 :=
  cornerCheck_split box_01101010111111 true check_011010101111110 check_011010101111111

private theorem check_0110101011111 : CornerCheck form profiles criticalQ box_0110101011111 :=
  cornerCheck_split box_0110101011111 false check_01101010111110 check_01101010111111

private theorem check_011010101111 : CornerCheck form profiles criticalQ box_011010101111 :=
  cornerCheck_split box_011010101111 false check_0110101011110 check_0110101011111

private theorem check_01101010111 : CornerCheck form profiles criticalQ box_01101010111 :=
  cornerCheck_split box_01101010111 true check_011010101110 check_011010101111

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_split box_0110101011 false check_01101010110 check_01101010111

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw236 := cornerPower qLo qHi (10271/32000:ℚ) (1651056622297,1651056622320) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4271/32000:ℚ) (410922056301,410922056313) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (29729/32000:ℚ) (8898755211676,8898755211685) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (19729/32000:ℚ) (4646080189708,4646080189735) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw236,pw237,pw238,pw239]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt45 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def box_0110101110 : RayRectangle := box_011010111.half true false

private def box_01101011100 : RayRectangle := box_0110101110.half false false

private def pw240 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (9323/32000:ℚ) (1416130016499,1416130016521) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5323/32000:ℚ) (582538314557,582538314571) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (28677/32000:ℚ) (8404850837104,8404850837116) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (20677/32000:ℚ) (5004862241497,5004862241523) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw65,pw240,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (3851/12800:ℚ) (1490135585550,1490135585572) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (1851/12800:ℚ) (466597990257,466597990270) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (11349/12800:ℚ) (8263840898053,8263840898066) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (8549/12800:ℚ) (5274296605054,5274296605079) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw83,pw240,![pw245,pw246,pw247,pw248]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw66.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101011100 : CornerCheck form profiles criticalQ box_01101011100 :=
  cornerCheck_leaf box_01101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt60 pt46 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_01101011101 : RayRectangle := box_0110101110.half false true

private def box_011010111010 : RayRectangle := box_01101011101.half true false

private def box_0110101110100 : RayRectangle := box_011010111010.half false false

private def pw249 := cornerPower qLo qHi (5/32:ℚ) (527515193131,527515193144) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (18307/64000:ℚ) (1375540421933,1375540421954) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (10307/64000:ℚ) (553412720580,553412720594) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (55693/64000:ℚ) (8022338377220,8022338377235) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (43693/64000:ℚ) (5460894206855,5460894206880) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw83,pw249,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (37223/128000:ℚ) (1411979325673,1411979325694) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (19223/128000:ℚ) (495404129767,495404129780) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (110777/128000:ℚ) (7952930130461,7952930130476) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (88777/128000:ℚ) (5599308475286,5599308475311) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw148,pw249,![pw254,pw255,pw256,pw257]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (5/32:ℚ) pw66.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((5/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101110100 : CornerCheck form profiles criticalQ box_0110101110100 :=
  cornerCheck_leaf box_0110101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt62 pt54 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_0110101110101 : RayRectangle := box_011010111010.half false true

private def pw258 := cornerPower qLo qHi (4729/16000:ℚ) (1448768652641,1448768652662) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (2229/16000:ℚ) (439801175476,439801175488) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (13771/16000:ℚ) (7883744732457,7883744732472) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (11271/16000:ℚ) (5738997244071,5738997244095) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw24,pw249,![pw258,pw259,pw260,pw261]⟩

private theorem check_0110101110101 : CornerCheck form profiles criticalQ box_0110101110101 :=
  cornerCheck_leaf box_0110101110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt63 pt58 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_011010111010 : CornerCheck form profiles criticalQ box_011010111010 :=
  cornerCheck_split box_011010111010 false check_0110101110100 check_0110101110101

private def box_011010111011 : RayRectangle := box_01101011101.half true true

private def pw262 := cornerPower qLo qHi (2483/8000:ℚ) (1565523261424,1565523261446) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (983/8000:ℚ) (360440713605,360440713616) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (7017/8000:ℚ) (8123713451044,8123713451058) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (5517/8000:ℚ) (5548909632183,5548909632208) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw24,pw240,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (5/32:ℚ) (3/16:ℚ) pw266.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((5/32:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw266 (B:=(5/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010111011 : CornerCheck form profiles criticalQ box_011010111011 :=
  cornerCheck_leaf box_011010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt61 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_01101011101 : CornerCheck form profiles criticalQ box_01101011101 :=
  cornerCheck_split box_01101011101 true check_011010111010 check_011010111011

private theorem check_0110101110 : CornerCheck form profiles criticalQ box_0110101110 :=
  cornerCheck_split box_0110101110 false check_01101011100 check_01101011101

private def box_0110101111 : RayRectangle := box_011010111.half true true

private def pw267 := cornerPower qLo qHi (17/50:ℚ) (1808887895926,1808887895949) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (9/100:ℚ) (220046057888,220046057897) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (91/100:ℚ) (8611566165170,8611566165182) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (33/50:ℚ) (5175876495101,5175876495127) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw24,pw13,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap32Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw271.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw271 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101111 : CornerCheck form profiles criticalQ box_0110101111 :=
  cornerCheck_leaf box_0110101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt59 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_split box_011010111 true check_0110101110 check_0110101111

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw272 := cornerPower qLo qHi (6727/16000:ℚ) (2532683384940,2532683384967) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (727/16000:ℚ) (74482151748,74482151754) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (17273/16000:ℚ) (11290066525380,11290066525392) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (7273/16000:ℚ) (2866148603005,2866148603032) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw272,pw273,pw274,pw275]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt34 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def box_01101110 : RayRectangle := box_0110111.half true false

private def pw276 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (5779/16000:ℚ) (1990778459283,1990778459308) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (1779/16000:ℚ) (307634102709,307634102719) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (16221/16000:ℚ) (10219805689771,10219805689775) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (8221/16000:ℚ) (3480456735212,3480456735240) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw22,pw276,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (1597/4000:ℚ) (2333394440829,2333394440854) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (97/4000:ℚ) (27531424622,27531424626) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (3903/4000:ℚ) (9618381910691,9618381910697) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (2403/4000:ℚ) (4459004794214,4459004794241) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw24,pw276,![pw281,pw282,pw283,pw284]⟩

private def gap33Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw23.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101110 : CornerCheck form profiles criticalQ box_01101110 :=
  cornerCheck_leaf box_01101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt68 pt66 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_01101111 : RayRectangle := box_0110111.half true true

private def pw285 := cornerPower qLo qHi (917/2000:ℚ) (2905598170839,2905598170866) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (83/2000:ℚ) (64514606915,64514606920) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (2083/2000:ℚ) (10665698124949,10665698124957) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (1083/2000:ℚ) (3782365995778,3782365995806) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw24,pw3,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap34Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw289.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw289 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101111 : CornerCheck form profiles criticalQ box_01101111 :=
  cornerCheck_leaf box_01101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_split box_0110111 true check_01101110 check_01101111

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw290 := cornerPower qLo qHi (991/1600:ℚ) (4680091795611,4680091795637) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (209/1600:ℚ) (397131960138,397131960150) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (2209/1600:ℚ) (16673039705356,16673039705416) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw290,pw291,pw292,pw291]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt29 pt31 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw293 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (4007/8000:ℚ) (3342583679069,3342583679096) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (7/8000:ℚ) (142297553,142297556) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (9993/8000:ℚ) (14227111315127,14227111315163) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1993/8000:ℚ) (1104953680837,1104953680856) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw13,pw293,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (577/1000:ℚ) (4182853167161,4182853167188) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (173/1000:ℚ) (619914287918,619914287932) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1173/1000:ℚ) (12877594648781,12877594648806) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (423/1000:ℚ) (2557192925337,2557192925364) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw24,pw293,![pw298,pw299,pw300,pw301]⟩

private def gap35Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt72 pt70 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half true true

private def pw302 := cornerPower qLo qHi (1391/2000:ℚ) (5624020196989,5624020197014) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (609/2000:ℚ) (1518816235091,1518816235113) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (2609/2000:ℚ) (15239634217697,15239634217743) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw24,pw0,![pw302,pw303,pw304,pw303]⟩

private def pw305 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw305.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt71 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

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

private def pw306 := cornerPower qLo qHi (401/4000:ℚ) (261069539405,261069539415) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (1599/4000:ℚ) (2338027749674,2338027749700) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (6401/4000:ℚ) (21068327609325,21068327609433) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw306,pw307,pw306,pw308]⟩

private def pw309 := cornerPower qLo qHi (547/4000:ℚ) (427048526874,427048526886) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1453/4000:ℚ) (2008826386761,2008826386786) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (5453/4000:ℚ) (16341696147268,16341696147325) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw309,pw309,pw310,pw311]⟩

private def gap37Cap : ℚ := pw13.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw312 := cornerPower qLo qHi (97/1600:ℚ) (117638282697,117638282703) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (497/1600:ℚ) (1567522359418,1567522359440) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (703/1600:ℚ) (2715860202272,2715860202299) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (1903/1600:ℚ) (13163685036782,13163685036809) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw312,pw313,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (1433/8000:ℚ) (655059257343,655059257358) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4567/8000:ℚ) (4112696424207,4112696424234) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (8567/8000:ℚ) (11146405822730,11146405822741) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw316,pw316,pw317,pw318]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw319 := cornerPower qLo qHi (2257/16000:ℚ) (448589645759,448589645771) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4257/16000:ℚ) (1226367621339,1226367621359) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (9743/16000:ℚ) (4555707573959,4555707573986) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (15743/16000:ℚ) (9746614104730,9746614104735) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower qLo qHi (641/3200:ℚ) (782048066429,782048066446) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (2159/3200:ℚ) (5359621628050,5359621628075) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (2959/3200:ℚ) (8832900317763,8832900317773) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw323,pw323,pw324,pw325]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt18 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw326 := cornerPower qLo qHi (5801/32000:ℚ) (667601244142,667601244158) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (7801/32000:ℚ) (1067624328904,1067624328923) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (22199/32000:ℚ) (5601207950826,5601207950850) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (28199/32000:ℚ) (8183889750304,8183889750318) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (6749/32000:ℚ) (848608004869,848608004886) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (23251/32000:ℚ) (6027711795867,6027711795890) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (27251/32000:ℚ) (7752130479612,7752130479628) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw330,pw330,pw331,pw332]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt22 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def pw333 := cornerPower qLo qHi (7697/32000:ℚ) (1045153420399,1045153420417) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (5697/32000:ℚ) (648730994925,648730994940) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (24303/32000:ℚ) (6465657358875,6465657358897) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (26303/32000:ℚ) (7329069733782,7329069733801) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw65,pw24,![pw333,pw334,pw335,pw336]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_leaf box_1001010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw337 := cornerPower qLo qHi (4153/16000:ℚ) (1179221676490,1179221676510) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (2153/16000:ℚ) (416272076554,416272076566) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (11847/16000:ℚ) (6210749560252,6210749560275) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (13847/16000:ℚ) (7952816342736,7952816342752) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw22,pw24,![pw337,pw338,pw339,pw340]⟩

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_leaf box_100101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw341 := cornerPower qLo qHi (1907/8000:ℚ) (1030342398489,1030342398508) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (907/8000:ℚ) (317281956942,317281956952) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (5093/8000:ℚ) (4888357972125,4888357972152) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (8093/8000:ℚ) (10184877361134,10184877361138) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw341,pw342,pw343,pw344]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt78 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw345 := cornerPower qLo qHi (2381/8000:ℚ) (1464825020037,1464825020059) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (381/8000:ℚ) (80245010329,80245010335) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (5619/8000:ℚ) (5712387893149,5712387893173) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (7619/8000:ℚ) (9255746541270,9255746541277) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw24,![pw345,pw346,pw347,pw348]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw349 := cornerPower qLo qHi (1021/4000:ℚ) (1148320064570,1148320064590) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (21/4000:ℚ) (2435218801,2435218804) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1979/4000:ℚ) (3278030256845,3278030256873) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (4979/4000:ℚ) (14148213942312,14148213942348) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw349,pw350,pw351,pw352]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt78 pt76 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def pw353 := cornerPower qLo qHi (299/800:ℚ) (2101634707518,2101634707543) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (101/800:ℚ) (376257747510,376257747521) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (501/800:ℚ) (4762695191633,4762695191660) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (901/800:ℚ) (12073667959332,12073667959350) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw24,![pw353,pw354,pw355,pw356]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt86 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw357 := cornerPower qLo qHi (13/250:ℚ) (92238758441,92238758447) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (487/250:ℚ) (28773164616795,28773164617002) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw357,pw357,pw357,pw358]⟩

private def pw359 := cornerPower qLo qHi (289/1000:ℚ) (1398116292684,1398116292706) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (211/1000:ℚ) (849205954219,849205954236) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (1711/1000:ℚ) (23425696828193,23425696828330) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw359,pw360,pw360,pw361]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw362 := cornerPower qLo qHi (163/400:ℚ) (2410276612160,2410276612186) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (137/400:ℚ) (1830014212336,1830014212360) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (637/400:ℚ) (20906837138752,20906837138859) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw362,pw363,pw363,pw364]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw365 := cornerPower qLo qHi (263/500:ℚ) (3612208974712,3612208974740) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (237/500:ℚ) (3062815453232,3062815453260) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (737/500:ℚ) (18495334612053,18495334612132) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw0,pw24,![pw365,pw366,pw366,pw367]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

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

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def pw368 := cornerPower qLo qHi (2957/12800:ℚ) (980382184086,980382184104) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (2557/12800:ℚ) (778666753221,778666753238) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (9843/12800:ℚ) (6594525318791,6594525318813) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (10243/12800:ℚ) (7024297486936,7024297486956) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw83,pw24,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (15733/64000:ℚ) (1081867033492,1081867033512) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (11733/64000:ℚ) (679588070461,679588070476) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (50267/64000:ℚ) (6819337377092,6819337377112) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw83,pw83,![pw372,pw373,pw374,pw374]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_leaf box_110000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt40 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw375 := cornerPower qLo qHi (8171/32000:ℚ) (1148988614919,1148988614939) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (5171/32000:ℚ) (556394220620,556394220634) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (24829/32000:ℚ) (6688855186411,6688855186433) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (25829/32000:ℚ) (7120841304220,7120841304239) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw375,pw376,pw377,pw378]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt94 pt83 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def box_1100000000100 : RayRectangle := box_110000000010.half false false

private def pw379 := cornerPower qLo qHi (30857/128000:ℚ) (1048868354759,1048868354778) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (24857/128000:ℚ) (744534964434,744534964450) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (101143/128000:ℚ) (6884926773874,6884926773894) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (99143/128000:ℚ) (6670397541131,6670397541152) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw148,pw83,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (32753/128000:ℚ) (1152835565491,1152835565510) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (22753/128000:ℚ) (647152474180,647152474195) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (103247/128000:ℚ) (7113305198942,7113305198961) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (97247/128000:ℚ) (6469347352127,6469347352149) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw148,pw65,![pw383,pw384,pw385,pw386]⟩

private def gap38Cap : ℚ := pw166.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_uniform pw166 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000000100 : CornerCheck form profiles criticalQ box_1100000000100 :=
  cornerCheck_leaf box_1100000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt44 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100000000101 : RayRectangle := box_110000000010.half false true

private def pw387 := cornerPower qLo qHi (16681/64000:ℚ) (1186994317269,1186994317289) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (10681/64000:ℚ) (585576695910,585576695925) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (51319/64000:ℚ) (7046918697426,7046918697446) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (49319/64000:ℚ) (6616626049974,6616626049995) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw83,pw65,![pw387,pw388,pw389,pw390]⟩

private def gap39Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw167.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw167 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000000101 : CornerCheck form profiles criticalQ box_1100000000101 :=
  cornerCheck_leaf box_1100000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt94 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_split box_110000000010 false check_1100000000100 check_1100000000101

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw391 := cornerPower qLo qHi (1729/6400:ℚ) (1256409234024,1256409234044) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (929/6400:ℚ) (469397830995,469397831008) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (5071/6400:ℚ) (6914836322686,6914836322706) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw391,pw392,pw393,pw393]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt98 pt95 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw394 := cornerPower qLo qHi (4627/16000:ℚ) (1399554257015,1399554257037) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1627/16000:ℚ) (267027706515,267027706524) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (12373/16000:ℚ) (6653450184372,6653450184393) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (13373/16000:ℚ) (7525675136658,7525675136675) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw22,pw65,![pw394,pw395,pw396,pw397]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt99 pt84 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def box_1100000010000 : RayRectangle := box_110000001000.half false false

private def box_11000000100000 : RayRectangle := box_1100000010000.half true false

private def pw398 := cornerPower qLo qHi (33701/128000:ℚ) (1206167854827,1206167854847) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (21701/128000:ℚ) (600373478262,600373478276) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (104299/128000:ℚ) (7228522912537,7228522912556) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (96299/128000:ℚ) (6369676110238,6369676110260) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw148,pw189,![pw398,pw399,pw400,pw401]⟩

private theorem check_11000000100000 : CornerCheck form profiles criticalQ box_11000000100000 :=
  cornerCheck_leaf box_11000000100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt50 pt97 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11000000100001 : RayRectangle := box_1100000010000.half true true

private def box_110000001000010 : RayRectangle := box_11000000100001.half false false

private def pw402 := cornerPower qLo qHi (66793/256000:ℚ) (1188940420911,1188940420931) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (44793/256000:ℚ) (631155151220,631155151234) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (209207/256000:ℚ) (7261999890059,7261999890078) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (191207/256000:ℚ) (6296916157367,6296916157390) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw166,pw189,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (68689/256000:ℚ) (1242874513633,1242874513654) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (42689/256000:ℚ) (584816553732,584816553746) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (211311/256000:ℚ) (7378096245280,7378096245298) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (189311/256000:ℚ) (6198238615036,6198238615059) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw166,pw180,![pw406,pw407,pw408,pw409]⟩

private def gap40Cap : ℚ := pw206.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_uniform pw206 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000001000010 : CornerCheck form profiles criticalQ box_110000001000010 :=
  cornerCheck_leaf box_110000001000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt53 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110000001000011 : RayRectangle := box_11000000100001.half false true

private def pw410 := cornerPower qLo qHi (34649/128000:ℚ) (1260385061470,1260385061490) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (20649/128000:ℚ) (554902731553,554902731567) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (105351/128000:ℚ) (7344422446441,7344422446459) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (95351/128000:ℚ) (6270577189172,6270577189195) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw148,pw180,![pw410,pw411,pw412,pw413]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw207.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw207 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000001000011 : CornerCheck form profiles criticalQ box_110000001000011 :=
  cornerCheck_leaf box_110000001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt101 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11000000100001 : CornerCheck form profiles criticalQ box_11000000100001 :=
  cornerCheck_split box_11000000100001 false check_110000001000010 check_110000001000011

private theorem check_1100000010000 : CornerCheck form profiles criticalQ box_1100000010000 :=
  cornerCheck_split box_1100000010000 true check_11000000100000 check_11000000100001

private def box_1100000010001 : RayRectangle := box_110000001000.half false true

private def pw414 := cornerPower qLo qHi (17629/64000:ℚ) (1295676578671,1295676578691) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (9629/64000:ℚ) (496834526957,496834526970) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (52371/64000:ℚ) (7277245573852,7277245573871) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (48371/64000:ℚ) (6416181347532,6416181347554) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw83,pw180,![pw414,pw415,pw416,pw417]⟩

private theorem check_1100000010001 : CornerCheck form profiles criticalQ box_1100000010001 :=
  cornerCheck_leaf box_1100000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt104 pt98 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_split box_110000001000 false check_1100000010000 check_1100000010001

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def box_1100000010010 : RayRectangle := box_110000001001.half false false

private def box_11000000100100 : RayRectangle := box_1100000010010.half false false

private def box_110000001001000 : RayRectangle := box_11000000100100.half true false

private def pw418 := cornerPower qLo qHi (14117/51200:ℚ) (1297686602837,1297686602858) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (8117/51200:ℚ) (539795235480,539795235494) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (42683/51200:ℚ) (7494870773824,7494870773842) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (37483/51200:ℚ) (6100137497173,6100137497196) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw166,pw222,![pw418,pw419,pw420,pw421]⟩

private theorem check_110000001001000 : CornerCheck form profiles criticalQ box_110000001001000 :=
  cornerCheck_leaf box_110000001001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt57 pt103 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_110000001001001 : RayRectangle := box_11000000100100.half true true

private def pw422 := cornerPower qLo qHi (72481/256000:ℚ) (1353366820525,1353366820546) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (38481/256000:ℚ) (496119138102,496119138115) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (215519/256000:ℚ) (7612320692673,7612320692690) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (185519/256000:ℚ) (6002615216983,6002615217007) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw166,pw22,![pw422,pw423,pw424,pw425]⟩

private theorem check_110000001001001 : CornerCheck form profiles criticalQ box_110000001001001 :=
  cornerCheck_leaf box_110000001001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11000000100100 : CornerCheck form profiles criticalQ box_11000000100100 :=
  cornerCheck_split box_11000000100100 true check_110000001001000 check_110000001001001

private def box_11000000100101 : RayRectangle := box_1100000010010.half false true

private def pw426 := cornerPower qLo qHi (7309/25600:ℚ) (1371434083349,1371434083371) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (3709/25600:ℚ) (467997137870,467997137882) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (21491/25600:ℚ) (7578255678470,7578255678487) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (18691/25600:ℚ) (6074105762246,6074105762270) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw148,pw22,![pw426,pw427,pw428,pw429]⟩

private theorem check_11000000100101 : CornerCheck form profiles criticalQ box_11000000100101 :=
  cornerCheck_leaf box_11000000100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt107 pt104 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100000010010 : CornerCheck form profiles criticalQ box_1100000010010 :=
  cornerCheck_split box_1100000010010 false check_11000000100100 check_11000000100101

private def box_1100000010011 : RayRectangle := box_110000001001.half false true

private def pw430 := cornerPower qLo qHi (18577/64000:ℚ) (1407833133171,1407833133193) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (8577/64000:ℚ) (413593873738,413593873750) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (53423/64000:ℚ) (7510294978386,7510294978403) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (47423/64000:ℚ) (6218021603797,6218021603819) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw83,pw22,![pw430,pw431,pw432,pw433]⟩

private theorem check_1100000010011 : CornerCheck form profiles criticalQ box_1100000010011 :=
  cornerCheck_leaf box_1100000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt108 pt105 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_split box_110000001001 false check_1100000010010 check_1100000010011

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw434 := cornerPower qLo qHi (9593/32000:ℚ) (1481680953813,1481680953835) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (3593/32000:ℚ) (312444285821,312444285831) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (26407/32000:ℚ) (7375052762647,7375052762665) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (24407/32000:ℚ) (6509565802094,6509565802116) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw65,pw22,![pw434,pw435,pw436,pw437]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt109 pt99 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw438 := cornerPower qLo qHi (5101/16000:ℚ) (1633511259566,1633511259589) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1101/16000:ℚ) (143795837537,143795837544) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (12899/16000:ℚ) (7107300268150,7107300268169) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw22,pw22,![pw438,pw439,pw440,pw440]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt110 pt100 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def box_1100000100 : RayRectangle := box_110000010.half true false

private def box_11000001000 : RayRectangle := box_1100000100.half false false

private def box_110000010000 : RayRectangle := box_11000001000.half true false

private def box_1100000100000 : RayRectangle := box_110000010000.half false false

private def pw441 := cornerPower qLo qHi (38441/128000:ℚ) (1485906050375,1485906050397) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (16441/128000:ℚ) (386680137215,386680137227) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (109559/128000:ℚ) (7814782693668,7814782693684) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (91559/128000:ℚ) (5879952315399,5879952315423) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw148,pw249,![pw441,pw442,pw443,pw444]⟩

private theorem check_1100000100000 : CornerCheck form profiles criticalQ box_1100000100000 :=
  cornerCheck_leaf box_1100000100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt64 pt108 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100000100001 : RayRectangle := box_110000010000.half false true

private def pw445 := cornerPower qLo qHi (781/2560:ℚ) (1523389219404,1523389219426) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (301/2560:ℚ) (336126236280,336126236291) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (2179/2560:ℚ) (7746044528564,7746044528580) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (1859/2560:ℚ) (6022165668503,6022165668527) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw83,pw249,![pw445,pw446,pw447,pw448]⟩

private theorem check_1100000100001 : CornerCheck form profiles criticalQ box_1100000100001 :=
  cornerCheck_leaf box_1100000100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt112 pt109 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_110000010000 : CornerCheck form profiles criticalQ box_110000010000 :=
  cornerCheck_split box_110000010000 false check_1100000100000 check_1100000100001

private def box_110000010001 : RayRectangle := box_11000001000.half true true

private def pw449 := cornerPower qLo qHi (20473/64000:ℚ) (1642275293275,1642275293298) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (6473/64000:ℚ) (264755165970,264755165980) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (55527/64000:ℚ) (7984472457157,7984472457172) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (45527/64000:ℚ) (5828632932354,5828632932378) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw83,pw240,![pw449,pw450,pw451,pw452]⟩

private theorem check_110000010001 : CornerCheck form profiles criticalQ box_110000010001 :=
  cornerCheck_leaf box_110000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt65 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11000001000 : CornerCheck form profiles criticalQ box_11000001000 :=
  cornerCheck_split box_11000001000 true check_110000010000 check_110000010001

private def box_11000001001 : RayRectangle := box_1100000100.half false true

private def pw453 := cornerPower qLo qHi (10541/32000:ℚ) (1720374684355,1720374684378) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (2541/32000:ℚ) (180430907356,180430907364) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (27459/32000:ℚ) (7846121938753,7846121938769) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (23459/32000:ℚ) (6113401100009,6113401100032) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw65,pw240,![pw453,pw454,pw455,pw456]⟩

private theorem check_11000001001 : CornerCheck form profiles criticalQ box_11000001001 :=
  cornerCheck_leaf box_11000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt114 pt110 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100000100 : CornerCheck form profiles criticalQ box_1100000100 :=
  cornerCheck_split box_1100000100 false check_11000001000 check_11000001001

private def box_1100000101 : RayRectangle := box_110000010.half true true

private def pw457 := cornerPower qLo qHi (11489/32000:ℚ) (1971974525200,1971974525225) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (1489/32000:ℚ) (77343770294,77343770300) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (28511/32000:ℚ) (8327869247856,8327869247869) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (22511/32000:ℚ) (5726493228543,5726493228568) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw457,pw458,pw459,pw460]⟩

private theorem check_1100000101 : CornerCheck form profiles criticalQ box_1100000101 :=
  cornerCheck_leaf box_1100000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_split box_110000010 true check_1100000100 check_1100000101

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw461 := cornerPower qLo qHi (6049/16000:ℚ) (2140198966464,2140198966489) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (49/16000:ℚ) (1036393986,1036393989) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (13951/16000:ℚ) (8047695230411,8047695230426) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (11951/16000:ℚ) (6297385934208,6297385934231) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw22,pw13,![pw461,pw462,pw463,pw464]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt116 pt111 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw465 := cornerPower qLo qHi (571/1600:ℚ) (1953236536260,1953236536284) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (29/1600:ℚ) (17355453545,17355453548) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (1229/1600:ℚ) (6582848467954,6582848467976) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (1429/1600:ℚ) (8359835868651,8359835868664) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw13,pw22,![pw465,pw466,pw467,pw468]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt111 pt86 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw469 := cornerPower qLo qHi (3329/8000:ℚ) (2491632659184,2491632659210) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (671/8000:ℚ) (196787690142,196787690150) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (6671/8000:ℚ) (7498043751225,7498043751243) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw469,pw470,pw471,pw471]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw472 := cornerPower qLo qHi (6997/16000:ℚ) (2695681745346,2695681745373) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1003/16000:ℚ) (124044328136,124044328143) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (15003/16000:ℚ) (9030528726629,9030528726638) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (11003/16000:ℚ) (5524220933385,5524220933410) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw22,pw276,![pw472,pw473,pw474,pw475]⟩

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt69 pt117 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw476 := cornerPower qLo qHi (1589/3200:ℚ) (3297084382364,3297084382392) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (411/3200:ℚ) (386642860735,386642860746) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3211/3200:ℚ) (10054537837471,10054537837474) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (2011/3200:ℚ) (4789089808050,4789089808077) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw22,pw3,![pw476,pw477,pw478,pw479]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw480 := cornerPower qLo qHi (4277/8000:ℚ) (3706536491902,3706536491930) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (1723/8000:ℚ) (877282649306,877282649324) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (7723/8000:ℚ) (9456791407526,9456791407533) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (5723/8000:ℚ) (5880868423556,5880868423580) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw480,pw481,pw482,pw483]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt121 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw484 := cornerPower qLo qHi (433/1000:ℚ) (2653670198186,2653670198213) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (24/125:ℚ) (731238961470,731238961486) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (173/250:ℚ) (5579228591274,5579228591299) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (1067/1000:ℚ) (11082546154476,11082546154487) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw3,pw22,![pw484,pw485,pw486,pw487]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt118 pt88 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw488 := cornerPower qLo qHi (1969/4000:ℚ) (3251815648366,3251815648394) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (1031/4000:ℚ) (1166197155650,1166197155670) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (3031/4000:ℚ) (6442480913415,6442480913437) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (4031/4000:ℚ) (10123112728910,10123112728913) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw488,pw489,pw490,pw491]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt119 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def pw492 := cornerPower qLo qHi (3803/8000:ℚ) (3076909390941,3076909390968) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (1197/8000:ℚ) (492507145447,492507145460) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (7197/8000:ℚ) (8456472191047,8456472191059) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (6197/8000:ℚ) (6671357301236,6671357301257) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw13,pw276,![pw492,pw493,pw494,pw495]⟩

private def pw496 := cornerPower qLo qHi (7267/16000:ℚ) (2862401889002,2862401889029) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (2733/16000:ℚ) (607536568241,607536568255) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (12733/16000:ℚ) (6962877722602,6962877722622) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (14733/16000:ℚ) (8774304569879,8774304569889) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw276,pw13,![pw496,pw497,pw498,pw499]⟩

private def pw500 := cornerPower qLo qHi (1643/3200:ℚ) (3476431519977,3476431520005) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (757/3200:ℚ) (1017953007812,1017953007831) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (2757/3200:ℚ) (7896451737453,7896451737468) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw276,pw276,![pw500,pw501,pw502,pw502]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_leaf box_11001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw503 := cornerPower qLo qHi (9163/16000:ℚ) (4133411454061,4133411454088) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (4837/16000:ℚ) (1501559024678,1501559024700) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (14837/16000:ℚ) (8872675936419,8872675936429) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (12837/16000:ℚ) (7053231320137,7053231320157) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw276,pw3,![pw503,pw504,pw505,pw506]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt122 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw507 := cornerPower qLo qHi (1103/2000:ℚ) (3893671747731,3893671747759) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (647/2000:ℚ) (1671741489966,1671741489989) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (1647/2000:ℚ) (7350721590624,7350721590642) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (1897/2000:ℚ) (9196128632556,9196128632564) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw3,pw276,![pw507,pw508,pw509,pw510]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt127 pt124 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def pw511 := cornerPower qLo qHi (2443/4000:ℚ) (4577218439709,4577218439736) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1557/4000:ℚ) (2241443163004,2241443163029) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (3557/4000:ℚ) (8302420995858,8302420995871) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw511,pw512,pw513,pw513]⟩

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_leaf box_11001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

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

private def pw514 := cornerPower qLo qHi (9841/16000:ℚ) (4628549634602,4628549634629) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (4159/16000:ℚ) (1181923065970,1181923065990) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (18159/16000:ℚ) (12221611463203,12221611463222) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (8159/16000:ℚ) (3438945826039,3438945826066) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw22,pw293,![pw514,pw515,pw516,pw517]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt73 pt121 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw518 := cornerPower qLo qHi (209/320:ℚ) (5090683366448,5090683366474) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (111/320:ℚ) (1867202623569,1867202623593) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (351/320:ℚ) (11578373579657,11578373579671) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (191/320:ℚ) (4413504519637,4413504519664) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw13,pw293,![pw518,pw519,pw520,pw521]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt131 pt122 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw522 := cornerPower qLo qHi (11737/16000:ℚ) (6119597862510,6119597862533) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (6263/16000:ℚ) (2261440808500,2261440808525) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (20263/16000:ℚ) (14540904280639,14540904280679) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw22,pw0,![pw522,pw523,pw524,pw523]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt131 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw525 := cornerPower qLo qHi (6173/8000:ℚ) (6630452860885,6630452860906) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (3827/8000:ℚ) (3107742604915,3107742604943) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (9827/8000:ℚ) (13854352589328,13854352589361) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw525,pw526,pw527,pw526]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt133 pt132 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw528 := cornerPower qLo qHi (11059/16000:ℚ) (5568849454606,5568849454631) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (6941/16000:ℚ) (2661566789036,2661566789062) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (16941/16000:ℚ) (10948062778638,10948062778648) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (10941/16000:ℚ) (5474965549946,5474965549972) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw276,pw293,![pw528,pw529,pw530,pw531]⟩

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_leaf box_1101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt132 pt128 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw532 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (10111/16000:ℚ) (4831433063451,4831433063477) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (5889/16000:ℚ) (2051171477037,2051171477062) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (15889/16000:ℚ) (9890266553219,9890266553223) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (11889/16000:ℚ) (6245683999710,6245683999733) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw276,pw532,![pw533,pw534,pw535,pw536]⟩

private def pw537 := cornerPower qLo qHi (67/100:ℚ) (5300722688362,5300722688387) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (91/200:ℚ) (2870522055055,2870522055082) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (191/200:ℚ) (9296213596405,9296213596412) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (83/100:ℚ) (7442893606107,7442893606125) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw3,pw532,![pw537,pw538,pw539,pw540]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt136 pt130 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def pw541 := cornerPower qLo qHi (2917/4000:ℚ) (6062675114089,6062675114113) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (2083/4000:ℚ) (3555232708316,3555232708343) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (4083/4000:ℚ) (10330869997157,10330869997163) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (3083/4000:ℚ) (6618539896058,6618539896079) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw3,pw293,![pw541,pw542,pw543,pw544]⟩

private def pw545 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw545.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw545 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt135 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw546 := cornerPower qLo qHi (2591/3200:ℚ) (7156267597658,7156267597677) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (1809/3200:ℚ) (4049362921159,4049362921187) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (3809/3200:ℚ) (13180134398304,13180134398331) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw276,pw0,![pw546,pw547,pw548,pw547]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt134 pt135 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw549 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (12007/16000:ℚ) (6344219529006,6344219529028) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (7993/16000:ℚ) (3328711709254,3328711709282) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (17993/16000:ℚ) (12045007919288,12045007919306) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (9993/16000:ℚ) (4742370438384,4742370438411) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw276,pw549,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (1577/2000:ℚ) (6861744780932,6861744780952) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (1173/2000:ℚ) (4292531549599,4292531549626) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (2173/2000:ℚ) (11405275281151,11405275281164) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (1423/2000:ℚ) (5830459283504,5830459283528) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw3,pw549,![pw554,pw555,pw556,pw557]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw305.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_leaf box_11011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt140 pt138 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw558 := cornerPower qLo qHi (3391/4000:ℚ) (7696745925347,7696745925363) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (2609/4000:ℚ) (5079878072577,5079878072603) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (4609/4000:ℚ) (12518411925609,12518411925631) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw558,pw559,pw560,pw559]⟩

private def pw561 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw561.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw561 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_leaf box_11011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt139 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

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

private def pw562 := cornerPower qLo qHi (3599/8000:ℚ) (2819444865681,2819444865708) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (2401/8000:ℚ) (1484374705357,1484374705379) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (4401/8000:ℚ) (3878296625037,3878296625065) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (10401/8000:ℚ) (15158705791490,15158705791536) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw293,pw24,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (4073/8000:ℚ) (3430265255642,3430265255670) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (2927/8000:ℚ) (2031883297649,2031883297674) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (4927/8000:ℚ) (4638244365802,4638244365829) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (9927/8000:ℚ) (14078468730278,14078468730313) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw293,pw22,![pw566,pw567,pw568,pw569]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt123 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw570 := cornerPower qLo qHi (4547/8000:ℚ) (4084187050940,4084187050968) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (3453/8000:ℚ) (2640326475384,2640326475411) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (5453/8000:ℚ) (5447232049105,5447232049130) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (9453/8000:ℚ) (13027994316872,13027994316898) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw293,pw13,![pw570,pw571,pw572,pw573]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt124 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw574 := cornerPower qLo qHi (1289/2000:ℚ) (4984544584048,4984544584074) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (1211/2000:ℚ) (4515013927429,4515013927456) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (2711/2000:ℚ) (16194695573761,16194695573817) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw574,pw575,pw575,pw576]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt145 pt92 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw577 := cornerPower qLo qHi (5021/8000:ℚ) (4779279809051,4779279809078) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (3979/8000:ℚ) (3305639111220,3305639111248) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (5979/8000:ℚ) (6303233127937,6303233127959) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (8979/8000:ℚ) (12007893444117,12007893444134) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw293,pw276,![pw577,pw578,pw579,pw580]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt129 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw581 := cornerPower qLo qHi (1099/1600:ℚ) (5513879704693,5513879704718) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (901/1600:ℚ) (4024555986447,4024555986474) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (1301/1600:ℚ) (7204481186164,7204481186183) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (1701/1600:ℚ) (11018822005607,11018822005617) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw293,pw3,![pw581,pw582,pw583,pw584]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt130 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw585 := cornerPower qLo qHi (763/1000:ℚ) (6513370725823,6513370725845) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (737/1000:ℚ) (6165111537373,6165111537396) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (1237/1000:ℚ) (14008850806984,14008850807019) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw585,pw586,pw586,pw587]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt148 pt146 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half false false

private def box_11110000 : RayRectangle := box_1111000.half true false

private def pw588 := cornerPower qLo qHi (10381/16000:ℚ) (5037510805172,5037510805198) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (7619/16000:ℚ) (3085248847088,3085248847115) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (13619/16000:ℚ) (7746269902699,7746269902716) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (15619/16000:ℚ) (9625218153077,9625218153083) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw532,pw3,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (11329/16000:ℚ) (5785875694782,5785875694806) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (8671/16000:ℚ) (3787210671824,3787210671851) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (14671/16000:ℚ) (8715852887863,8715852887874) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw532,pw532,![pw592,pw593,pw594,pw594]⟩

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_leaf box_11110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt137 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half true true

private def pw595 := cornerPower qLo qHi (12277/16000:ℚ) (6571815561970,6571815561992) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (9723/16000:ℚ) (4540894294216,4540894294243) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (15723/16000:ℚ) (9726996145209,9726996145214) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (13723/16000:ℚ) (7840235230195,7840235230211) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw532,pw293,![pw595,pw596,pw597,pw598]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt138 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def pw599 := cornerPower qLo qHi (5969/8000:ℚ) (6286532174763,6286532174785) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (5031/8000:ℚ) (4794375189670,4794375189697) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (7031/8000:ℚ) (8149417612085,8149417612099) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (8031/8000:ℚ) (10061486867841,10061486867844) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw293,pw532,![pw599,pw600,pw601,pw602]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_leaf box_11110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt148 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def pw603 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (23267/32000:ℚ) (6034287423471,6034287423495) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (18733/32000:ℚ) (4279850782418,4279850782445) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (28733/32000:ℚ) (8430879461914,8430879461926) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (30733/32000:ℚ) (9379761538932,9379761538939) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw603,pw532,![pw604,pw605,pw606,pw607]⟩

private def pw608 := cornerPower qLo qHi (25163/32000:ℚ) (6832027892324,6832027892345) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (20837/32000:ℚ) (5066383375094,5066383375120) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (30837/32000:ℚ) (9430119553928,9430119553935) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (28837/32000:ℚ) (8479297092099,8479297092112) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw603,pw293,![pw608,pw609,pw610,pw611]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw545.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw545 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_leaf box_111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt152 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half false true

private def pw612 := cornerPower qLo qHi (6443/8000:ℚ) (7095950606609,7095950606628) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (5557/8000:ℚ) (5612809905156,5612809905181) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (7557/8000:ℚ) (9136653029168,9136653029177) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw293,pw293,![pw612,pw613,pw614,pw614]⟩

private def pw615 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw615.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw615 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_leaf box_111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt155 pt153 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 false check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 true check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 false check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half false false

private def box_11110100 : RayRectangle := box_1111010.half true false

private def pw616 := cornerPower qLo qHi (529/640:ℚ) (7394095977014,7394095977032) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (431/640:ℚ) (5343891762497,5343891762523) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (671/640:ℚ) (10778520830438,10778520830446) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (511/640:ℚ) (6999314915004,6999314915023) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw532,pw549,![pw616,pw617,pw618,pw619]⟩

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_leaf box_11110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt141 pt152 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11110101 : RayRectangle := box_1111010.half true true

private def pw620 := cornerPower qLo qHi (14173/16000:ℚ) (8251610783170,8251610783183) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (11827/16000:ℚ) (6194139543371,6194139543394) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (17827/16000:ℚ) (11869354903413,11869354903430) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw532,pw0,![pw620,pw621,pw622,pw621]⟩

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_leaf box_11110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt142 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 true check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half false true

private def box_11110110 : RayRectangle := box_1111011.half true false

private def box_111101100 : RayRectangle := box_11110110.half true false

private def pw623 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (12751/16000:ℚ) (6978485067216,6978485067236) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (10249/16000:ℚ) (4936364812521,4936364812548) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (16249/16000:ℚ) (10247780116228,10247780116232) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (13249/16000:ℚ) (7415374919042,7415374919060) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw532,pw623,![pw624,pw625,pw626,pw627]⟩

private def pw628 := cornerPower qLo qHi (167/200:ℚ) (7514083214608,7514083214625) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (291/400:ℚ) (6039632069000,6039632069024) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (391/400:ℚ) (9645737633606,9645737633612) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (183/200:ℚ) (8686681150364,8686681150375) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw293,pw623,![pw628,pw629,pw630,pw631]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw305.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_leaf box_111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt159 pt156 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111101101 : RayRectangle := box_11110110.half true true

private def pw632 := cornerPower qLo qHi (6917/8000:ℚ) (7940985700541,7940985700556) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (6083/8000:ℚ) (6477890030270,6477890030292) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (8083/8000:ℚ) (10164938137439,10164938137443) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (7083/8000:ℚ) (8245152289562,8245152289576) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw293,pw549,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw636.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw636 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_leaf box_111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt157 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 true check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half true true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def pw637 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (13699/16000:ℚ) (7818513820695,7818513820711) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (11301/16000:ℚ) (5763227145853,5763227145878) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (17301/16000:ℚ) (11319087471279,11319087471291) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (12301/16000:ℚ) (6592189337637,6592189337659) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw532,pw637,![pw638,pw639,pw640,pw641]⟩

private def pw642 := cornerPower qLo qHi (3577/4000:ℚ) (8376532042661,8376532042673) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (3173/4000:ℚ) (6927375831225,6927375831245) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (4173/4000:ℚ) (10694116574773,10694116574781) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (3423/4000:ℚ) (7812182599925,7812182599941) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw293,pw637,![pw642,pw643,pw644,pw645]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw561.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw561 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt162 pt161 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw646 := cornerPower qLo qHi (7391/8000:ℚ) (8820602188209,8820602188220) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (6609/8000:ℚ) (7387893870922,7387893870941) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (8609/8000:ℚ) (11233141192304,11233141192316) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw293,pw0,![pw646,pw647,pw648,pw647]⟩

private def pw649 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw649.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw649 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt158 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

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

private def pw650 := cornerPower qLo qHi (11599/16000:ℚ) (6005948935742,6005948935765) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (10401/16000:ℚ) (5052901930508,5052901930534) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (12401/16000:ℚ) (6677330286873,6677330286894) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (18401/16000:ℚ) (12480765105727,12480765105749) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw549,pw3,![pw650,pw651,pw652,pw653]⟩

private def pw654 := cornerPower qLo qHi (12547/16000:ℚ) (6802358632573,6802358632593) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (11453/16000:ℚ) (5886569835515,5886569835539) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (13453/16000:ℚ) (7597155078063,7597155078080) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (17453/16000:ℚ) (11477108900314,11477108900327) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw549,pw532,![pw654,pw655,pw656,pw657]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt153 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw658 := cornerPower qLo qHi (3289/4000:ℚ) (7333044838086,7333044838104) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (3211/4000:ℚ) (7059328245414,7059328245434) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (4711/4000:ℚ) (12960343718597,12960343718623) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw0,pw532,![pw658,pw659,pw659,pw660]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt166 pt149 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw661 := cornerPower qLo qHi (3103/4000:ℚ) (6686720392380,6686720392401) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (2647/4000:ℚ) (5197645248469,5197645248495) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (3647/4000:ℚ) (8637829019938,8637829019949) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (3897/4000:ℚ) (9594956977945,9594956977951) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw293,pw603,![pw661,pw662,pw663,pw664]⟩

private def pw665 := cornerPower qLo qHi (13021/16000:ℚ) (7214138235814,7214138235833) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (11979/16000:ℚ) (6320786722644,6320786722666) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (13979/16000:ℚ) (8073310444974,8073310444988) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (16979/16000:ℚ) (10987010814898,10987010814908) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw549,pw603,![pw665,pw666,pw667,pw668]⟩

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt168 pt166 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw669 := cornerPower qLo qHi (2699/3200:ℚ) (7634781796426,7634781796443) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (2501/3200:ℚ) (6766303897829,6766303897850) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (2901/3200:ℚ) (8560064400949,8560064400961) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (3301/3200:ℚ) (10504851908682,10504851908688) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw549,pw293,![pw669,pw670,pw671,pw672]⟩

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_leaf box_111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt156 pt169 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw673 := cornerPower qLo qHi (1763/2000:ℚ) (8188030014934,8188030014948) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (1737/2000:ℚ) (7997467155991,7997467156006) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (2237/2000:ℚ) (11942251632146,11942251632163) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw0,pw293,![pw673,pw674,pw674,pw675]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt166 pt170 pt167 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def box_1111110000 : RayRectangle := box_111111000.half true false

private def pw676 := cornerPower qLo qHi (26381/32000:ℚ) (7363547055774,7363547055792) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (23619/32000:ℚ) (6179619249775,6179619249798) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (29619/32000:ℚ) (8846624921341,8846624921351) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (31619/32000:ℚ) (9811948643083,9811948643087) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw623,pw293,![pw676,pw677,pw678,pw679]⟩

private def pw680 := cornerPower qLo qHi (27329/32000:ℚ) (7787328278378,7787328278394) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (24671/32000:ℚ) (6621517395981,6621517396002) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (30671/32000:ℚ) (9349787786065,9349787786072) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw623,pw623,![pw680,pw681,pw682,pw682]⟩

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_leaf box_1111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt160 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111110001 : RayRectangle := box_111111000.half true true

private def pw683 := cornerPower qLo qHi (28277/32000:ℚ) (8219797710342,8219797710356) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (25723/32000:ℚ) (7074579062834,7074579062854) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (31723/32000:ℚ) (9863149458228,9863149458232) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (29723/32000:ℚ) (8895908827190,8895908827200) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw623,pw549,![pw683,pw684,pw685,pw686]⟩

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_leaf box_1111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt161 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 true check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half false true

private def box_1111110010 : RayRectangle := box_111111001.half true false

private def pw687 := cornerPower qLo qHi (13969/16000:ℚ) (8064158705382,8064158705397) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (13031/16000:ℚ) (7222921514113,7222921514132) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (15031/16000:ℚ) (9057255653690,9057255653699) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (16031/16000:ℚ) (10030726045840,10030726045843) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw549,pw623,![pw687,pw688,pw689,pw690]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_leaf box_1111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt173 pt170 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half true true

private def pw691 := cornerPower qLo qHi (14443/16000:ℚ) (8502144691745,8502144691757) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (13557/16000:ℚ) (7690451286201,7690451286218) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (15557/16000:ℚ) (9564730985802,9564730985808) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw549,pw549,![pw691,pw692,pw693,pw693]⟩

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_leaf box_1111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt174 pt175 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 true check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def box_1111110100 : RayRectangle := box_111111010.half true false

private def pw694 := cornerPower qLo qHi (1169/1280:ℚ) (8660833220903,8660833220914) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (1071/1280:ℚ) (7538612366727,7538612366744) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (1311/1280:ℚ) (10386568142891,10386568142897) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (1151/1280:ℚ) (8450420416968,8450420416981) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw623,pw637,![pw694,pw695,pw696,pw697]⟩

private theorem check_1111110100 : CornerCheck form profiles criticalQ box_1111110100 :=
  cornerCheck_leaf box_1111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt163 pt174 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_1111110101 : RayRectangle := box_111111010.half true true

private def pw698 := cornerPower qLo qHi (30173/32000:ℚ) (9110318342145,9110318342154) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (27827/32000:ℚ) (8013436225444,8013436225459) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (33827/32000:ℚ) (10919908550031,10919908550041) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw623,pw0,![pw698,pw699,pw700,pw699]⟩

private theorem check_1111110101 : CornerCheck form profiles criticalQ box_1111110101 :=
  cornerCheck_leaf box_1111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap51Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_split box_111111010 true check_1111110100 check_1111110101

private def box_111111011 : RayRectangle := box_11111101.half false true

private def box_1111110110 : RayRectangle := box_111111011.half true false

private def box_11111101100 : RayRectangle := box_1111110110.half true false

private def pw701 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (28751/32000:ℚ) (8439252112441,8439252112454) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (26249/32000:ℚ) (7305235818580,7305235818598) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (32249/32000:ℚ) (10123610276032,10123610276035) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (29249/32000:ℚ) (8672108821340,8672108821351) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw623,pw701,![pw702,pw703,pw704,pw705]⟩

private def pw706 := cornerPower qLo qHi (367/400:ℚ) (8724328861251,8724328861262) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (691/800:ℚ) (7928252279911,7928252279926) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (791/800:ℚ) (9822279343545,9822279343550) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (383/400:ℚ) (9334814191124,9334814191132) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw549,pw701,![pw706,pw707,pw708,pw709]⟩

private def gap52Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw561.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw561 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101100 : CornerCheck form profiles criticalQ box_11111101100 :=
  cornerCheck_leaf box_11111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt179 pt176 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111101101 : RayRectangle := box_1111110110.half true true

private def pw710 := cornerPower qLo qHi (14917/16000:ℚ) (8948621315019,8948621315029) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (14083/16000:ℚ) (8168715393374,8168715393389) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (16083/16000:ℚ) (10082344588259,10082344588262) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (15083/16000:ℚ) (9106968667539,9106968667548) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw549,pw637,![pw710,pw711,pw712,pw713]⟩

private def pw714 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw714.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw714 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101101 : CornerCheck form profiles criticalQ box_11111101101 :=
  cornerCheck_leaf box_11111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt177 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_split box_1111110110 true check_11111101100 check_11111101101

private def box_1111110111 : RayRectangle := box_111111011.half true true

private def box_11111101110 : RayRectangle := box_1111110111.half true false

private def pw715 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (29699/32000:ℚ) (8884526650423,8884526650433) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (27301/32000:ℚ) (7774686400651,7774686400667) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (33301/32000:ℚ) (10652006346540,10652006346548) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (28301/32000:ℚ) (8230857982542,8230857982556) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw623,pw715,![pw716,pw717,pw718,pw719]⟩

private def pw720 := cornerPower qLo qHi (7577/8000:ℚ) (9175008084862,9175008084870) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (7173/8000:ℚ) (8411819877409,8411819877421) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (8173/8000:ℚ) (10344909554389,10344909554395) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (7423/8000:ℚ) (8881207862061,8881207862071) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw549,pw715,![pw720,pw721,pw722,pw723]⟩

private def gap54Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw649.cert.values.hi

private theorem gap54 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentGapBound_rational_separated pw649 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101110 : CornerCheck form profiles criticalQ box_11111101110 :=
  cornerCheck_leaf box_11111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt177 pt182 pt181 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111101111 : RayRectangle := box_1111110111.half true true

private def pw724 := cornerPower qLo qHi (15391/16000:ℚ) (9403475513175,9403475513182) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (14609/16000:ℚ) (8657545524090,8657545524102) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (16609/16000:ℚ) (10609957469104,10609957469111) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw549,pw0,![pw724,pw725,pw726,pw725]⟩

private def pw727 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap55Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw727.cert.values.hi

private theorem gap55 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentGapBound_rational_separated pw727 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101111 : CornerCheck form profiles criticalQ box_11111101111 :=
  cornerCheck_leaf box_11111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt178 pt183 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_split box_1111110111 true check_11111101110 check_11111101111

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

private def pw728 := cornerPower qLo qHi (27599/32000:ℚ) (7909620524662,7909620524678) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (26401/32000:ℚ) (7372397011088,7372397011106) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (28401/32000:ℚ) (8277001499929,8277001499943) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (34401/32000:ℚ) (11215050865453,11215050865464) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw637,pw293,![pw728,pw729,pw730,pw731]⟩

private def pw732 := cornerPower qLo qHi (28547/32000:ℚ) (8344541845542,8344541845555) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (27453/32000:ℚ) (7843404793717,7843404793732) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (29453/32000:ℚ) (8768169806494,8768169806505) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (33453/32000:ℚ) (10729170528478,10729170528486) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw637,pw623,![pw732,pw733,pw734,pw735]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt175 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw736 := cornerPower qLo qHi (7289/8000:ℚ) (8628446040826,8628446040837) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (7211/8000:ℚ) (8482559645569,8482559645582) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (8711/8000:ℚ) (11444815233001,11444815233014) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw0,pw623,![pw736,pw737,pw737,pw738]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt186 pt171 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def pw739 := cornerPower qLo qHi (5899/6400:ℚ) (8787995516885,8787995516895) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (5701/6400:ℚ) (8325091678214,8325091678227) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (6101/6400:ℚ) (9269709945679,9269709945687) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (6501/6400:ℚ) (10251278903631,10251278903636) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw637,pw549,![pw739,pw740,pw741,pw742]⟩

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_leaf box_1111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt176 pt186 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def pw743 := cornerPower qLo qHi (3763/4000:ℚ) (9077319973099,9077319973108) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (3737/4000:ℚ) (8978114328180,8978114328190) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (4237/4000:ℚ) (10955233580915,10955233580925) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw0,pw549,![pw743,pw744,pw744,pw745]⟩

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_leaf box_1111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt188 pt187 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def box_11111111000 : RayRectangle := box_1111111100.half false false

private def box_111111110000 : RayRectangle := box_11111111000.half true false

private def pw746 := cornerPower qLo qHi (58381/64000:ℚ) (8644634033046,8644634033058) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (55619/64000:ℚ) (8005450221139,8005450221154) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (61619/64000:ℚ) (9416794055659,9416794055666) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (63619/64000:ℚ) (9905809625167,9905809625171) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw701,pw549,![pw746,pw747,pw748,pw749]⟩

private def pw750 := cornerPower qLo qHi (59329/64000:ℚ) (8868174195941,8868174195951) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (56671/64000:ℚ) (8246766737987,8246766738000) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (62671/64000:ℚ) (9672877389546,9672877389551) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw701,pw701,![pw750,pw751,pw752,pw752]⟩

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_leaf box_111111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt180 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111110001 : RayRectangle := box_11111111000.half true true

private def pw753 := cornerPower qLo qHi (60277/64000:ℚ) (9093813633567,9093813633576) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (57723/64000:ℚ) (8490718055598,8490718055610) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (63723/64000:ℚ) (9931487733201,9931487733205) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (61723/64000:ℚ) (9441997218343,9441997218350) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw701,pw637,![pw753,pw754,pw755,pw756]⟩

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_leaf box_111111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt181 pt191 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 true check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half false true

private def box_111111110010 : RayRectangle := box_11111111001.half true false

private def pw757 := cornerPower qLo qHi (29969/32000:ℚ) (9012885861922,9012885861931) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (29031/32000:ℚ) (8569887748757,8569887748769) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (31031/32000:ℚ) (9524322284673,9524322284679) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (32031/32000:ℚ) (10015358674154,10015358674157) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw637,pw701,![pw757,pw758,pw759,pw760]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_leaf box_111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt191 pt188 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half true true

private def pw761 := cornerPower qLo qHi (30443/32000:ℚ) (9239866602096,9239866602104) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (29557/32000:ℚ) (8817292233923,8817292233933) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (31557/32000:ℚ) (9781471896408,9781471896412) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw637,pw637,![pw761,pw762,pw763,pw763]⟩

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_leaf box_111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt192 pt193 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 true check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 false check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def box_11111111010 : RayRectangle := box_1111111101.half false false

private def box_111111110100 : RayRectangle := box_11111111010.half true false

private def pw764 := cornerPower qLo qHi (2449/2560:ℚ) (9321538578623,9321538578630) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (2351/2560:ℚ) (8737284135356,8737284135367) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (2591/2560:ℚ) (10192607686496,10192607686500) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (2431/2560:ℚ) (9213182134945,9213182134953) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw701,pw715,![pw764,pw765,pw766,pw767]⟩

private theorem check_111111110100 : CornerCheck form profiles criticalQ box_111111110100 :=
  cornerCheck_leaf box_111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt183 pt192 pt195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_111111110101 : RayRectangle := box_11111111010.half true true

private def pw768 := cornerPower qLo qHi (62173/64000:ℚ) (9551335566863,9551335566869) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (59827/64000:ℚ) (8986445448927,8986445448936) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (65827/64000:ℚ) (10456220251146,10456220251152) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw701,pw0,![pw768,pw769,pw770,pw769]⟩

private theorem check_111111110101 : CornerCheck form profiles criticalQ box_111111110101 :=
  cornerCheck_leaf box_111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt184 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_split box_11111111010 true check_111111110100 check_111111110101

private def box_11111111011 : RayRectangle := box_1111111101.half false true

private def box_111111110110 : RayRectangle := box_11111111011.half true false

private def box_1111111101100 : RayRectangle := box_111111110110.half true false

private def pw771 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (60751/64000:ℚ) (9207416266150,9207416266158) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (58249/64000:ℚ) (8613675482428,8613675482439) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (64249/64000:ℚ) (10061735080268,10061735080271) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (61249/64000:ℚ) (9327330715652,9327330715660) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw701,pw771,![pw772,pw773,pw774,pw775]⟩

private def pw776 := cornerPower qLo qHi (767/800:ℚ) (9354136617645,9354136617652) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (1491/1600:ℚ) (8941966560241,8941966560250) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (1591/1600:ℚ) (9910992650723,9910992650727) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (783/800:ℚ) (9665294985845,9665294985850) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw637,pw771,![pw776,pw777,pw778,pw779]⟩

private def gap56Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw649.cert.values.hi

private theorem gap56 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentGapBound_rational_separated pw649 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101100 : CornerCheck form profiles criticalQ box_1111111101100 :=
  cornerCheck_leaf box_1111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt197 pt194 pt198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_1111111101101 : RayRectangle := box_111111110110.half true true

private def pw780 := cornerPower qLo qHi (30917/32000:ℚ) (9468924166109,9468924166116) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (30083/32000:ℚ) (9067285765108,9067285765117) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (32083/32000:ℚ) (10041141140655,10041141140658) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (31083/32000:ℚ) (9549631192435,9549631192441) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw637,pw715,![pw780,pw781,pw782,pw783]⟩

private def pw784 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap57Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw784.cert.values.hi

private theorem gap57 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentGapBound_rational_separated pw784 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101101 : CornerCheck form profiles criticalQ box_1111111101101 :=
  cornerCheck_leaf box_1111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt195 pt198 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_111111110110 : CornerCheck form profiles criticalQ box_111111110110 :=
  cornerCheck_split box_111111110110 true check_1111111101100 check_1111111101101

private def box_111111110111 : RayRectangle := box_11111111011.half true true

private def box_1111111101110 : RayRectangle := box_111111110111.half true false

private def pw785 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (61699/64000:ℚ) (9436178897333,9436178897339) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (59301/64000:ℚ) (8861541589107,8861541589118) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (65301/64000:ℚ) (10324103439529,10324103439534) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (60301/64000:ℚ) (9099553148942,9099553148950) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw701,pw785,![pw786,pw787,pw788,pw789]⟩

private def pw790 := cornerPower qLo qHi (15577/16000:ℚ) (9584227597204,9584227597209) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (15173/16000:ℚ) (9193247502558,9193247502566) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (16173/16000:ℚ) (10171915225302,10171915225307) (by decide +kernel)

private def pw793 := cornerPower qLo qHi (15423/16000:ℚ) (9434482136383,9434482136389) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw637,pw785,![pw790,pw791,pw792,pw793]⟩

private def gap58Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw727.cert.values.hi

private theorem gap58 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentGapBound_rational_separated pw727 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101110 : CornerCheck form profiles criticalQ box_1111111101110 :=
  cornerCheck_leaf box_1111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt195 pt200 pt199 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1111111101111 : RayRectangle := box_111111110111.half true true

private def pw794 := cornerPower qLo qHi (31391/32000:ℚ) (9700045278448,9700045278453) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (30609/32000:ℚ) (9319849455467,9319849455474) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (32609/32000:ℚ) (10303312788458,10303312788463) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw637,pw0,![pw794,pw795,pw796,pw795]⟩

private def pw797 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap59Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw797.cert.values.hi

private theorem gap59 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentGapBound_rational_separated pw797 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101111 : CornerCheck form profiles criticalQ box_1111111101111 :=
  cornerCheck_leaf box_1111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt200 pt196 pt201 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_111111110111 : CornerCheck form profiles criticalQ box_111111110111 :=
  cornerCheck_split box_111111110111 true check_1111111101110 check_1111111101111

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_split box_11111111011 true check_111111110110 check_111111110111

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 false check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw798 := cornerPower qLo qHi (59599/64000:ℚ) (8932225394901,8932225394911) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (58401/64000:ℚ) (8649328297809,8649328297821) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (60401/64000:ℚ) (9123482178826,9123482178835) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (66401/64000:ℚ) (10601099579287,10601099579294) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw715,pw549,![pw798,pw799,pw800,pw801]⟩

private def pw802 := cornerPower qLo qHi (60547/64000:ℚ) (9158460194881,9158460194890) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (59453/64000:ℚ) (8897569177298,8897569177308) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (61453/64000:ℚ) (9376617468091,9376617468098) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (65453/64000:ℚ) (10362217969482,10362217969488) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw715,pw701,![pw802,pw803,pw804,pw805]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt188 pt193 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw806 := cornerPower qLo qHi (15289/16000:ℚ) (9304893582815,9304893582822) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (15211/16000:ℚ) (9229766427054,9229766427062) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (16711/16000:ℚ) (10713416413057,10713416413065) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw0,pw701,![pw806,pw807,pw807,pw808]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_leaf box_111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt203 pt204 pt189 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap55Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def pw809 := cornerPower qLo qHi (12299/12800:ℚ) (9386776637173,9386776637180) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (12101/12800:ℚ) (9148392965028,9148392965037) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (12501/12800:ℚ) (9632300436591,9632300436596) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (12901/12800:ℚ) (10125351762030,10125351762034) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw715,pw637,![pw809,pw810,pw811,pw812]⟩

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_leaf box_111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt193 pt194 pt204 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def pw813 := cornerPower qLo qHi (7763/8000:ℚ) (9534540205728,9534540205734) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (7737/8000:ℚ) (9483976758638,9483976758644) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (8237/8000:ℚ) (10473597132988,10473597132994) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw0,pw637,![pw813,pw814,pw814,pw815]⟩

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_leaf box_111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt204 pt206 pt205 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap55Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def box_111111111100 : RayRectangle := box_11111111110.half true false

private def box_1111111111000 : RayRectangle := box_111111111100.half false false

private def box_11111111110000 : RayRectangle := box_1111111111000.half true false

private def pw816 := cornerPower qLo qHi (122381/128000:ℚ) (9313214708299,9313214708307) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (119619/128000:ℚ) (8982279532070,8982279532080) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (125619/128000:ℚ) (9706780407667,9706780407672) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (127619/128000:ℚ) (9952863689606,9952863689609) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw771,pw637,![pw816,pw817,pw818,pw819]⟩

private def pw820 := cornerPower qLo qHi (123329/128000:ℚ) (9427817380102,9427817380108) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (120671/128000:ℚ) (9107806043569,9107806043577) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (126671/128000:ℚ) (9835936779218,9835936779222) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw771,pw771,![pw820,pw821,pw822,pw822]⟩

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_leaf box_11111111110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt198 pt208 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111110001 : RayRectangle := box_1111111111000.half true true

private def pw823 := cornerPower qLo qHi (124277/128000:ℚ) (9542936522605,9542936522611) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (121723/128000:ℚ) (9233974337852,9233974337859) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (127723/128000:ℚ) (9965722137226,9965722137229) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (125723/128000:ℚ) (9719520639809,9719520639814) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw771,pw715,![pw823,pw824,pw825,pw826]⟩

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_leaf box_11111111110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt199 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 true check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half false true

private def box_11111111110010 : RayRectangle := box_1111111111001.half true false

private def pw827 := cornerPower qLo qHi (61969/64000:ℚ) (9501711281528,9501711281534) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (61031/64000:ℚ) (9274767576489,9274767576497) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (63031/64000:ℚ) (9761091694520,9761091694525) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (64031/64000:ℚ) (10007678249667,10007678249670) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw715,pw771,![pw827,pw828,pw829,pw830]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_leaf box_11111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt208 pt209 pt206 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half true true

private def pw831 := cornerPower qLo qHi (62443/64000:ℚ) (9617161341767,9617161341772) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (61557/64000:ℚ) (9401780925058,9401780925065) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (63557/64000:ℚ) (9890513198284,9890513198288) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw715,pw715,![pw831,pw832,pw833,pw833]⟩

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_leaf box_11111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt210 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 true check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 false check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half true true

private def box_1111111111010 : RayRectangle := box_111111111101.half false false

private def box_11111111110100 : RayRectangle := box_1111111111010.half true false

private def pw834 := cornerPower qLo qHi (5009/5120:ℚ) (9658570497001,9658570497006) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (4911/5120:ℚ) (9360782106962,9360782106969) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (5151/5120:ℚ) (10096134326270,10096134326273) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (4991/5120:ℚ) (9603616866369,9603616866375) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw771,pw785,![pw834,pw835,pw836,pw837]⟩

private theorem check_11111111110100 : CornerCheck form profiles criticalQ box_11111111110100 :=
  cornerCheck_leaf box_11111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt201 pt210 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_11111111110101 : RayRectangle := box_1111111111010.half true true

private def pw838 := cornerPower qLo qHi (126173/128000:ℚ) (9774717682075,9774717682080) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (123827/128000:ℚ) (9488227070998,9488227071004) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (129827/128000:ℚ) (10227171215907,10227171215912) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw771,pw0,![pw838,pw839,pw840,pw839]⟩

private theorem check_11111111110101 : CornerCheck form profiles criticalQ box_11111111110101 :=
  cornerCheck_leaf box_11111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt201 pt202 pt213 pt214 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_split box_1111111111010 true check_11111111110100 check_11111111110101

private def box_1111111111011 : RayRectangle := box_111111111101.half false true

private def box_11111111110110 : RayRectangle := box_1111111111011.half true false

private def box_111111111101100 : RayRectangle := box_11111111110110.half true false

private def pw841 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (124751/128000:ℚ) (9600689257551,9600689257557) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (122249/128000:ℚ) (9297298431198,9297298431205) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (128249/128000:ℚ) (10030850011601,10030850011604) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (125249/128000:ℚ) (9661504606992,9661504606997) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw771,pw841,![pw842,pw843,pw844,pw845]⟩

private def pw846 := cornerPower qLo qHi (1567/1600:ℚ) (9675079143576,9675079143581) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (3091/3200:ℚ) (9465526415003,9465526415010) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (3191/3200:ℚ) (9955459613203,9955459613206) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (1583/1600:ℚ) (9832121835576,9832121835580) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw715,pw841,![pw846,pw847,pw848,pw849]⟩

private def gap60Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (125/128:ℚ) pw727.cert.values.hi

private theorem gap60 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentGapBound_rational_separated pw727 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101100 : CornerCheck form profiles criticalQ box_111111111101100 :=
  cornerCheck_leaf box_111111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt210 pt215 pt212 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_111111111101101 : RayRectangle := box_11111111110110.half true true

private def pw850 := cornerPower qLo qHi (62917/64000:ℚ) (9733125190421,9733125190426) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (62083/64000:ℚ) (9529430739751,9529430739758) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (64083/64000:ℚ) (10020562777775,10020562777778) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (63083/64000:ℚ) (9773858178321,9773858178326) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw715,pw785,![pw850,pw851,pw852,pw853]⟩

private def pw854 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap61Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (63/64:ℚ) pw854.cert.values.hi

private theorem gap61 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentGapBound_rational_separated pw854 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101101 : CornerCheck form profiles criticalQ box_111111111101101 :=
  cornerCheck_leaf box_111111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt215 pt213 pt216 pt217 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_11111111110110 : CornerCheck form profiles criticalQ box_11111111110110 :=
  cornerCheck_split box_11111111110110 true check_111111111101100 check_111111111101101

private def box_11111111110111 : RayRectangle := box_1111111111011.half true true

private def box_111111111101110 : RayRectangle := box_11111111110111.half true false

private def pw855 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (125699/128000:ℚ) (9716580038851,9716580038855) (by decide +kernel)

private def pw857 := cornerPower qLo qHi (123301/128000:ℚ) (9424425081028,9424425081035) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (129301/128000:ℚ) (10161574815705,10161574815709) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (124301/128000:ℚ) (9545857619992,9545857619998) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw771,pw855,![pw856,pw857,pw858,pw859]⟩

private def pw860 := cornerPower qLo qHi (31577/32000:ℚ) (9791299281583,9791299281588) (by decide +kernel)

private def pw861 := cornerPower qLo qHi (31173/32000:ℚ) (9593493619690,9593493619696) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (32173/32000:ℚ) (10085822424682,10085822424685) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (31423/32000:ℚ) (9715722425432,9715722425437) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw715,pw855,![pw860,pw861,pw862,pw863]⟩

private def gap62Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw797.cert.values.hi

private theorem gap62 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentGapBound_rational_separated pw797 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101110 : CornerCheck form profiles criticalQ box_111111111101110 :=
  cornerCheck_leaf box_111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt213 pt218 pt217 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_111111111101111 : RayRectangle := box_11111111110111.half true true

private def pw864 := cornerPower qLo qHi (63391/64000:ℚ) (9849601217411,9849601217415) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (62609/64000:ℚ) (9657714776879,9657714776884) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (64609/64000:ℚ) (10151238288151,10151238288155) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw715,pw0,![pw864,pw865,pw866,pw865]⟩

private def pw867 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap63Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw867.cert.values.hi

private theorem gap63 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentGapBound_rational_separated pw867 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101111 : CornerCheck form profiles criticalQ box_111111111101111 :=
  cornerCheck_leaf box_111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt218 pt214 pt219 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_11111111110111 : CornerCheck form profiles criticalQ box_11111111110111 :=
  cornerCheck_split box_11111111110111 true check_111111111101110 check_111111111101111

private theorem check_1111111111011 : CornerCheck form profiles criticalQ box_1111111111011 :=
  cornerCheck_split box_1111111111011 true check_11111111110110 check_11111111110111

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_split box_111111111101 false check_1111111111010 check_1111111111011

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 true check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw868 := cornerPower qLo qHi (123599/128000:ℚ) (9460551948648,9460551948655) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (122401/128000:ℚ) (9315627141866,9315627141873) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (124401/128000:ℚ) (9558032410242,9558032410248) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (130401/128000:ℚ) (10298931192157,10298931192162) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw785,pw637,![pw868,pw869,pw870,pw871]⟩

private def pw872 := cornerPower qLo qHi (124547/128000:ℚ) (9575817886622,9575817886628) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (123453/128000:ℚ) (9442845834078,9442845834085) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (125453/128000:ℚ) (9686457818669,9686457818674) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (129453/128000:ℚ) (10180514423747,10180514423752) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw785,pw771,![pw872,pw873,pw874,pw875]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt211 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw876 := cornerPower qLo qHi (31289/32000:ℚ) (9650136763098,9650136763103) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (31211/32000:ℚ) (9612035576599,9612035576605) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (32711/32000:ℚ) (10354440403884,10354440403889) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw0,pw771,![pw876,pw877,pw877,pw878]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_leaf box_11111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt221 pt222 pt207 pt223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def pw879 := cornerPower qLo qHi (25099/25600:ℚ) (9691598192972,9691598192977) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (24901/25600:ℚ) (9570700266446,9570700266452) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (25301/25600:ℚ) (9815514740948,9815514740952) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (25701/25600:ℚ) (10062603841557,10062603841561) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw785,pw715,![pw879,pw880,pw881,pw882]⟩

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_leaf box_11111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt211 pt212 pt222 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def pw883 := cornerPower qLo qHi (15763/16000:ℚ) (9766246648560,9766246648564) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (15737/16000:ℚ) (9740727185172,9740727185176) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (16237/16000:ℚ) (10235787620564,10235787620569) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw0,pw715,![pw883,pw884,pw884,pw885]⟩

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_leaf box_11111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt222 pt224 pt223 pt225 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 true check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 false check_11111111110 check_11111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (1/6:ℚ), (1/6:ℚ), (1/6:ℚ)], ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(33557/100000:ℚ), (33391/100000:ℚ), (8263/25000:ℚ)], ![(28557/100000:ℚ), (28391/100000:ℚ), (10763/25000:ℚ)], ![(23557/100000:ℚ), (38391/100000:ℚ), (9513/25000:ℚ)], ![(23557/100000:ℚ), (33391/100000:ℚ), (10763/25000:ℚ)], ![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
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

end HlawkaHalfDirectBox0Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (11/50:ℚ), (11/50:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (3/25:ℚ), (3/25:ℚ)], ![(49/100:ℚ), (27/100:ℚ), (17/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (1/6:ℚ), (1/6:ℚ), (1/6:ℚ)], ![(1/2:ℚ), (43/200:ℚ), (43/200:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (23/200:ℚ), (23/200:ℚ)], ![(1/2:ℚ), (27/100:ℚ), (4/25:ℚ), (7/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(33557/100000:ℚ), (33391/100000:ℚ), (8263/25000:ℚ)], ![(28557/100000:ℚ), (28391/100000:ℚ), (10763/25000:ℚ)], ![(23557/100000:ℚ), (38391/100000:ℚ), (9513/25000:ℚ)], ![(23557/100000:ℚ), (33391/100000:ℚ), (10763/25000:ℚ)], ![(1/3:ℚ), (1/3:ℚ), (1/3:ℚ)], ![(57/200:ℚ), (57/200:ℚ), (43/100:ℚ)], ![(23/100:ℚ), (77/200:ℚ), (77/200:ℚ)], ![(23/100:ℚ), (17/50:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfDirectBox0Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox0Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

