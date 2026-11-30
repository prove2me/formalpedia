-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_11_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:43.528955+00:00
-- url     : https://prove2.me/submissions/b40a894c-e6e2-4664-a788-005075e8cd31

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

namespace HlawkaHalfDirectBox11Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(431/500:ℚ), (18/125:ℚ), (-3/500:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)] ![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)] ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)] ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]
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

private def diagRadius : ℚ := (1/128:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (431/500:ℚ) (7902808071886,7902808071901) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (569/500:ℚ) (12273922594231,12273922594251) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1221/2000:ℚ) (4574249200665,4574249200692) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1779/2000:ℚ) (8306120773178,8306120773191) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (2221/2000:ℚ) (11807153660288,11807153660304) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (151/200:ℚ) (6405462532784,6405462532806) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (199/200:ℚ) (9920867848225,9920867848228) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (201/200:ℚ) (10079363937962,10079363937966) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (1007/2000:ℚ) (3370391435266,3370391435293) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (1493/2000:ℚ) (6291540743544,6291540743567) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (2007/2000:ℚ) (10055530447607,10055530447611) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1507/2000:ℚ) (6385303890060,6385303890083) (by decide +kernel)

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

private def pw19 := cornerPower qLo qHi (81/125:ℚ) (5027515869175,5027515869202) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (213/250:ℚ) (7757992692173,7757992692189) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (287/250:ℚ) (12445307876198,12445307876219) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw19,pw20,pw19,pw21]⟩

private def pw22 := cornerPower qLo qHi (793/2000:ℚ) (2307971939664,2307971939690) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (1207/2000:ℚ) (4491399687303,4491399687331) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1793/2000:ℚ) (8409961258222,8409961258235) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw22,pw23,pw24,pw24]⟩

private def gap2Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_leaf box_00001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw25 := cornerPower qLo qHi (1939/4000:ℚ) (3173639069876,3173639069903) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (3061/4000:ℚ) (6543839643819,6543839643840) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (4939/4000:ℚ) (13968485974342,13968485974376) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw25,pw26,pw27,pw25]⟩

private def pw28 := cornerPower qLo qHi (1083/4000:ℚ) (1260788665258,1260788665279) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (1917/4000:ℚ) (3116756984237,3116756984264) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (4083/4000:ℚ) (10330869997157,10330869997163) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3083/4000:ℚ) (6618539896058,6618539896079) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw28,pw29,pw30,pw31]⟩

private def pw32 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw32.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_leaf box_00010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw33 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (359/1000:ℚ) (1971702488809,1971702488833) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (641/1000:ℚ) (4941709588727,4941709588753) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1359/1000:ℚ) (16261022220977,16261022221033) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw34,pw35,pw36,pw34]⟩

private def pw37 := cornerPower qLo qHi (29/200:ℚ) (468597245748,468597245760) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (71/200:ℚ) (1936996364949,1936996364974) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (229/200:ℚ) (12393800216914,12393800216935) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (129/200:ℚ) (4990675001955,4990675001981) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw33,![pw37,pw38,pw39,pw40]⟩

private def gap4Cap : ℚ := pw15.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_leaf box_00011 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw41 := cornerPower qLo qHi (541/1000:ℚ) (3776832026211,3776832026239) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (709/1000:ℚ) (5798022327292,5798022327316) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1291/1000:ℚ) (14990424601130,14990424601174) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw41,pw42,pw41,pw43]⟩

private def pw44 := cornerPower qLo qHi (579/2000:ℚ) (1401952076343,1401952076365) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (921/2000:ℚ) (2925712177736,2925712177763) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1579/2000:ℚ) (6875542677685,6875542677705) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (2079/2000:ℚ) (10633254083778,10633254083785) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw44,pw45,pw46,pw47]⟩

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw48 := cornerPower qLo qHi (1661/4000:ℚ) (2483333769422,2483333769448) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (2339/4000:ℚ) (4272248970147,4272248970174) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (2661/4000:ℚ) (5241283821102,5241283821127) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (4661/4000:ℚ) (12743003465771,12743003465795) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (217/500:ℚ) (2663390308759,2663390308786) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (283/500:ℚ) (4057171000754,4057171000782) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (717/500:ℚ) (17706166116210,17706166116281) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw33,pw0,![pw52,pw53,pw52,pw54]⟩

private def pw55 := cornerPower qLo qHi (1233/4000:ℚ) (1548568981515,1548568981538) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (1767/4000:ℚ) (2739164725967,2739164725993) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (2233/4000:ℚ) (3969474657044,3969474657072) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (5233/4000:ℚ) (15309127939142,15309127939189) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw33,pw7,![pw55,pw56,pw57,pw58]⟩

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_leaf box_001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw59 := cornerPower qLo qHi (73/400:ℚ) (674728957301,674728957316) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (127/400:ℚ) (1622865380019,1622865380042) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (273/400:ℚ) (5458319211525,5458319211550) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (473/400:ℚ) (13043288242555,13043288242581) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw59,pw60,pw61,pw62]⟩

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_leaf box_001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw63 := cornerPower qLo qHi (131/800:ℚ) (568207343014,568207343028) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (269/800:ℚ) (1777368521570,1777368521593) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (731/800:ℚ) (8667879836691,8667879836702) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw63,pw64,pw65,pw65]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt11 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw66 := cornerPower qLo qHi (1663/8000:ℚ) (829358246971,829358246988) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (3337/8000:ℚ) (2501129611153,2501129611180) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8663/8000:ℚ) (11345022258147,11345022258159) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5663/8000:ℚ) (5783447496602,5783447496627) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (807/8000:ℚ) (263653948990,263653948999) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2193/8000:ℚ) (1285788918049,1285788918069) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (7807/8000:ℚ) (9620334939879,9620334939884) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (6807/8000:ℚ) (7741762879831,7741762879848) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw75.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw76 := cornerPower qLo qHi (19/500:ℚ) (56106122773,56106122778) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (53/250:ℚ) (855593746145,855593746163) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (519/500:ℚ) (10608945000648,10608945000655) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (197/250:ℚ) (6854849669375,6854849669396) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw33,![pw76,pw77,pw78,pw79]⟩

private def gap6Cap : ℚ := pw74.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt9 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw80 := cornerPower qLo qHi (59/250:ℚ) (1014119281494,1014119281512) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (389/1000:ℚ) (2239161893930,2239161893956) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (92/125:ℚ) (6151858359590,6151858359613) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (1111/1000:ℚ) (11815580657160,11815580657176) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (441/4000:ℚ) (303533051608,303533051618) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (1059/4000:ℚ) (1216792863046,1216792863066) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3441/4000:ℚ) (7877394062690,7877394062706) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (3941/4000:ℚ) (9767228658451,9767228658456) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw84,pw85,pw86,pw87]⟩

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt16 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw88 := cornerPower qLo qHi (227/4000:ℚ) (105945526309,105945526315) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (773/4000:ℚ) (738798800418,738798800434) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3227/4000:ℚ) (7115161647109,7115161647128) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4227/4000:ℚ) (10914280915511,10914280915521) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw33,pw17,![pw88,pw89,pw90,pw91]⟩

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt21 pt15 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw92 := cornerPower qLo qHi (379/8000:ℚ) (79578396586,79578396591) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1621/8000:ℚ) (796405861343,796405861359) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (7379/8000:ℚ) (8797914568099,8797914568109) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw92,pw93,pw94,pw94]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt21 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw95 := cornerPower qLo qHi (31/2000:ℚ) (13543895767,13543895771) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (281/2000:ℚ) (445757783699,445757783711) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1969/2000:ℚ) (9755446945105,9755446945110) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1719/2000:ℚ) (7866511595315,7866511595331) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw33,![pw95,pw96,pw97,pw98]⟩

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw99 := cornerPower qLo qHi (49/8000:ℚ) (3109181960,3109181963) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1049/8000:ℚ) (399543992972,399543992983) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (6951/8000:ℚ) (8002940941062,8002940941077) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (7951/8000:ℚ) (9903095106380,9903095106384) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw33,pw15,![pw99,pw100,pw101,pw102]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt23 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def pw103 := cornerPower qLo qHi (33/1600:ℚ) (21299903270,21299903274) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (267/1600:ℚ) (585489804075,585489804090) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1433/1600:ℚ) (8396955168830,8396955168842) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (1533/1600:ℚ) (9344473561121,9344473561128) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (169/4000:ℚ) (66372300541,66372300546) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (419/4000:ℚ) (279885811959,279885811969) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3831/4000:ℚ) (9338677496676,9338677496683) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (3581/4000:ℚ) (8391383405062,8391383405075) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw74,pw33,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw112 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw112.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw112 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw113 := cornerPower qLo qHi (173/16000:ℚ) (7653262812,7653262816) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2173/16000:ℚ) (422417603004,422417603016) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (14827/16000:ℚ) (8863199569110,8863199569120) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw113,pw114,pw115,pw115]⟩

private def pw116 := cornerPower qLo qHi (601/16000:ℚ) (55085755644,55085755649) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1601/16000:ℚ) (260296049973,260296049982) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (14399/16000:ℚ) (8461128489848,8461128489860) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (15399/16000:ℚ) (9411223637008,9411223637015) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw33,pw74,![pw116,pw117,pw118,pw119]⟩

private def gap8Cap : ℚ := pw111.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw120 := cornerPower qLo qHi (387/16000:ℚ) (27419044802,27419044806) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (1887/16000:ℚ) (337756022500,337756022511) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (14613/16000:ℚ) (8661302929483,8661302929494) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (15113/16000:ℚ) (9135694912707,9135694912716) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw111,pw74,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (89/1600:ℚ) (102636075958,102636075964) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (139/1600:ℚ) (208059752039,208059752047) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1511/1600:ℚ) (9132820785832,9132820785841) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (1461/1600:ℚ) (8658484819026,8658484819038) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw111,pw33,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw129 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw129.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def box_001111111110 : RayRectangle := box_00111111111.half true false

private def pw130 := cornerPower qLo qHi (1277/32000:ℚ) (60632058973,60632058978) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3277/32000:ℚ) (270025361393,270025361402) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (29723/32000:ℚ) (8895908827190,8895908827200) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw111,pw111,![pw130,pw131,pw132,pw132]⟩

private def pw133 := cornerPower qLo qHi (341/6400:ℚ) (95866789726,95866789732) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (541/6400:ℚ) (199233627572,199233627580) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (5859/6400:ℚ) (8693735518547,8693735518559) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (6059/6400:ℚ) (9168771353609,9168771353617) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw33,pw111,![pw133,pw134,pw135,pw136]⟩

private def gap10Cap : ℚ := pw128.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt29 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half true true

private def pw137 := cornerPower qLo qHi (69/1000:ℚ) (144417343194,144417343201) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (931/1000:ℚ) (8928662533079,8928662533089) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw33,pw33,![pw137,pw137,pw138,pw138]⟩

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_leaf box_001111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt31 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw139 := cornerPower qLo qHi (933/4000:ℚ) (995453608658,995453608677) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2067/4000:ℚ) (3512047014164,3512047014191) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (5933/4000:ℚ) (18679632831318,18679632831400) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw139,pw140,pw141,pw139]⟩

private def pw142 := cornerPower qLo qHi (77/4000:ℚ) (19093565955,19093565958) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (923/4000:ℚ) (978596124705,978596124723) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5077/4000:ℚ) (14592119742149,14592119742189) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (2077/4000:ℚ) (3539015248902,3539015248930) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw142,pw143,pw144,pw145]⟩

private def gap11Cap : ℚ := pw15.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_leaf box_01000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt35 pt9 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_01001 : RayRectangle := box_0100.half true true

private def pw146 := cornerPower qLo qHi (43/400:ℚ) (291620961355,291620961365) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (157/400:ℚ) (2271177585991,2271177586017) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (643/400:ℚ) (21219814121878,21219814121989) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw146,pw147,pw148,pw146]⟩

private def pw149 := cornerPower qLo qHi (213/2000:ℚ) (287333062671,287333062681) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2787/2000:ℚ) (16920147645244,16920147645307) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (787/2000:ℚ) (2280355707754,2280355707780) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw149,pw149,pw150,pw151]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw32.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw152 := cornerPower qLo qHi (18/125:ℚ) (463485456077,463485456090) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (232/125:ℚ) (26649312769387,26649312769566) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw152,pw152,pw153,pw152]⟩

private def pw154 := cornerPower qLo qHi (179/500:ℚ) (1963004640640,1963004640664) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (71/500:ℚ) (453324106698,453324106711) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (821/500:ℚ) (21946151393861,21946151393980) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw154,pw155,pw156,pw155]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt39 pt38 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def pw157 := cornerPower qLo qHi (351/4000:ℚ) (211390916081,211390916089) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4649/4000:ℚ) (12691043881415,12691043881438) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2649/4000:ℚ) (5203871083874,5203871083900) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw157,pw157,pw158,pw159]⟩

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt36 pt19 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half true true

private def pw160 := cornerPower qLo qHi (427/2000:ℚ) (865208516912,865208516929) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (73/2000:ℚ) (52636633253,52636633258) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2573/2000:ℚ) (14907692129837,14907692129880) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (1073/2000:ℚ) (3727161034363,3727161034391) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw160,pw161,pw162,pw163]⟩

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def pw164 := cornerPower qLo qHi (199/8000:ℚ) (28664518727,28664518731) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1199/8000:ℚ) (493812052286,493812052299) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (8801/8000:ℚ) (11632794868134,11632794868148) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5801/8000:ℚ) (6008411197298,6008411197321) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (627/8000:ℚ) (176731063294,176731063301) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (8373/8000:ℚ) (10749002354879,10749002354887) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6373/8000:ℚ) (6974148400078,6974148400098) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw168,pw168,pw169,pw170]⟩

private def gap14Cap : ℚ := pw74.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw74 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt43 pt24 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw171 := cornerPower qLo qHi (113/800:ℚ) (449535069942,449535069955) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (13/800:ℚ) (14597203941,14597203944) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (887/800:ℚ) (11777676650107,11777676650123) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (587/800:ℚ) (6122077216233,6122077216256) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw171,pw172,pw173,pw174]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw75.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw75 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw175 := cornerPower qLo qHi (841/8000:ℚ) (281475571298,281475571308) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (341/8000:ℚ) (67308428040,67308428045) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (8159/8000:ℚ) (10316837478120,10316837478125) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (6659/8000:ℚ) (7476677483929,7476677483946) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw175,pw176,pw177,pw178]⟩

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt44 pt27 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw179 := cornerPower qLo qHi (1179/16000:ℚ) (160273485041,160273485048) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (15821/16000:ℚ) (9823263429023,9823263429027) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (13821/16000:ℚ) (7929161559831,7929161559846) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw179,pw179,pw180,pw181]⟩

private def pw182 := cornerPower qLo qHi (1393/16000:ℚ) (208771928318,208771928327) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (893/16000:ℚ) (103184956754,103184956760) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (15607/16000:ℚ) (9613499978019,9613499978025) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (14107/16000:ℚ) (8190790620695,8190790620709) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw111,pw74,![pw182,pw183,pw184,pw185]⟩

private def gap16Cap : ℚ := pw111.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw111 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt47 pt31 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def box_011010101010 : RayRectangle := box_01101010101.half true false

private def pw186 := cornerPower qLo qHi (2283/32000:ℚ) (152269230283,152269230291) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (30717/32000:ℚ) (9372022987451,9372022987458) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (28717/32000:ℚ) (8423439681159,8423439681172) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw111,pw111,![pw186,pw186,pw187,pw188]⟩

private def pw189 := cornerPower qLo qHi (2711/32000:ℚ) (199934513255,199934513263) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (1711/32000:ℚ) (96402044559,96402044565) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (30289/32000:ℚ) (9165893390192,9165893390201) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (29289/32000:ℚ) (8690913517660,8690913517671) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw33,pw111,![pw189,pw190,pw191,pw192]⟩

private def gap17Cap : ℚ := pw128.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_leaf box_011010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt49 pt34 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_011010101011 : RayRectangle := box_01101010101.half true true

private def pw193 := cornerPower qLo qHi (1607/16000:ℚ) (261843875552,261843875561) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (607/16000:ℚ) (55959933114,55959933119) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (15393/16000:ℚ) (9405412323326,9405412323333) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (14393/16000:ℚ) (8455541044808,8455541044821) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw33,pw74,![pw193,pw194,pw195,pw196]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw129.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw129 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_leaf box_011010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt48 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 true check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw197 := cornerPower qLo qHi (211/1600:ℚ) (403172138654,403172138665) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (11/1600:ℚ) (3733862612,3733862615) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1589/1600:ℚ) (9891253147099,9891253147103) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1389/1600:ℚ) (7991994753283,7991994753298) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw33,pw15,![pw197,pw198,pw199,pw200]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw112.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw112 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt46 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def pw201 := cornerPower qLo qHi (779/4000:ℚ) (747908429768,747908429784) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (221/4000:ℚ) (101541559510,101541559516) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (4221/4000:ℚ) (10889736497061,10889736497071) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (3221/4000:ℚ) (7094205099072,7094205099092) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw33,pw17,![pw201,pw202,pw203,pw204]⟩

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw205 := cornerPower qLo qHi (267/1000:ℚ) (1233223678143,1233223678164) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (27/250:ℚ) (293773690017,293773690027) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (1233/1000:ℚ) (13937120833629,13937120833663) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (76/125:ℚ) (4544595944736,4544595944763) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw205,pw206,pw207,pw208]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt45 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def pw209 := cornerPower qLo qHi (641/2000:ℚ) (1647236529574,1647236529597) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (359/2000:ℚ) (657234162935,657234162950) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2359/2000:ℚ) (12990879504960,12990879504986) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1359/2000:ℚ) (5420340740341,5420340740366) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw33,pw3,![pw209,pw210,pw211,pw212]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt54 pt53 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw213 := cornerPower qLo qHi (93/200:ℚ) (2971155628176,2971155628203) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (57/200:ℚ) (1367569939555,1367569939576) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (307/200:ℚ) (19723083032724,19723083032817) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw213,pw214,pw215,pw214]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt40 pt42 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def pw216 := cornerPower qLo qHi (143/250:ℚ) (4125549507491,4125549507518) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (107/250:ℚ) (2605266736191,2605266736217) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (357/250:ℚ) (17588888936347,17588888936417) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw33,pw0,![pw216,pw217,pw218,pw217]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw219 := cornerPower qLo qHi (327/1000:ℚ) (1700499043849,1700499043872) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (423/1000:ℚ) (2557192925337,2557192925364) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (1577/1000:ℚ) (20585234342706,20585234342809) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw219,pw220,pw219,pw221]⟩

private def pw222 := cornerPower qLo qHi (151/2000:ℚ) (166566628231,166566628238) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (349/2000:ℚ) (628455007073,628455007087) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1151/2000:ℚ) (4165631444277,4165631444304) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (2651/2000:ℚ) (15630299008501,15630299008550) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw222,pw223,pw224,pw225]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt15 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw226 := cornerPower qLo qHi (11/50:ℚ) (907328615131,907328615149) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (7/25:ℚ) (1329738401284,1329738401305) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (43/25:ℚ) (23621297869805,23621297869944) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw226,pw227,pw226,pw228]⟩

private def pw229 := cornerPower qLo qHi (63/2000:ℚ) (41675281309,41675281314) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (937/2000:ℚ) (3006678946618,3006678946646) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (2937/2000:ℚ) (18386071914148,18386071914227) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw229,pw229,pw230,pw231]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw232 := cornerPower qLo qHi (201/4000:ℚ) (87367391881,87367391887) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2799/4000:ℚ) (5678587503023,5678587503048) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (4799/4000:ℚ) (13346146462217,13346146462246) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw232,pw232,pw233,pw234]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt22 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw235 := cornerPower qLo qHi (13/4000:ℚ) (1138750103,1138750106) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (487/4000:ℚ) (355224254529,355224254540) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (3013/4000:ℚ) (6381946396670,6381946396693) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4513/4000:ℚ) (12107667955286,12107667955304) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw235,pw236,pw237,pw238]⟩

private def pw239 := cornerPower qLo qHi (477/8000:ℚ) (114577652998,114577653005) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (6523/8000:ℚ) (7236103825616,7236103825635) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (8523/8000:ℚ) (11055806613294,11055806613305) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw239,pw239,pw240,pw241]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt25 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw242 := cornerPower qLo qHi (263/8000:ℚ) (44595172526,44595172530) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (763/8000:ℚ) (241235952807,241235952816) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (6737/8000:ℚ) (7615959861196,7615959861213) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (8237/8000:ℚ) (10473597132988,10473597132994) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw242,pw243,pw244,pw245]⟩

private def pw246 := cornerPower qLo qHi (1029/16000:ℚ) (129179287418,129179287424) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (13971/16000:ℚ) (8065988746812,8065988746827) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (15971/16000:ℚ) (9971287787553,9971287787556) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw246,pw246,pw247,pw248]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt29 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def box_100101010100 : RayRectangle := box_10010101010.half true false

private def pw249 := cornerPower qLo qHi (163/3200:ℚ) (89269504153,89269504158) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (263/3200:ℚ) (190549511491,190549511500) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (2837/3200:ℚ) (8262686828057,8262686828071) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (3137/3200:ℚ) (9689762229464,9689762229469) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw111,pw74,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower qLo qHi (2133/32000:ℚ) (136719951410,136719951416) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (28867/32000:ℚ) (8493282725098,8493282725111) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (30867/32000:ℚ) (9444664391150,9444664391157) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw111,pw111,![pw253,pw253,pw254,pw255]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt33 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half true true

private def pw256 := cornerPower qLo qHi (659/8000:ℚ) (191238976026,191238976034) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (409/8000:ℚ) (89790882319,89790882325) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (7341/8000:ℚ) (8726212823796,8726212823807) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (7591/8000:ℚ) (9201891892068,9201891892077) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw111,pw33,![pw256,pw257,pw258,pw259]⟩

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_leaf box_100101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 true check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw260 := cornerPower qLo qHi (383/4000:ℚ) (242741022529,242741022538) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (133/4000:ℚ) (45404113058,45404113062) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (3617/4000:ℚ) (8525481950515,8525481950528) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (3867/4000:ℚ) (9478148901834,9478148901840) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw74,pw33,![pw260,pw261,pw262,pw263]⟩

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def box_1001010110 : RayRectangle := box_100101011.half true false

private def pw264 := cornerPower qLo qHi (1457/16000:ℚ) (224177613252,224177613261) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (457/16000:ℚ) (35685756774,35685756779) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (13543/16000:ℚ) (7677867711128,7677867711145) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (16543/16000:ℚ) (10543211083103,10543211083110) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw15,pw74,![pw264,pw265,pw266,pw267]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt66 pt64 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half true true

private def pw268 := cornerPower qLo qHi (49/400:ℚ) (358698776088,358698776099) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (1/400:ℚ) (751333041,751333044) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (351/400:ℚ) (8129218962437,8129218962452) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (401/400:ℚ) (10039653025743,10039653025746) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw15,pw33,![pw268,pw269,pw270,pw271]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 true check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw272 := cornerPower qLo qHi (181/1600:ℚ) (316173785880,316173785891) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (19/1600:ℚ) (8879049656,8879049659) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1219/1600:ℚ) (6498155955278,6498155955300) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (1819/1600:ℚ) (12254696678931,12254696678951) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw272,pw273,pw274,pw275]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt62 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw276 := cornerPower qLo qHi (22/125:ℚ) (637038780320,637038780335) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (37/500:ℚ) (161352121043,161352121050) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (103/125:ℚ) (7357796688904,7357796688922) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (537/500:ℚ) (11198004129717,11198004129728) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw17,pw33,![pw276,pw277,pw278,pw279]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw280 := cornerPower qLo qHi (629/4000:ℚ) (532876188206,532876188220) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (371/4000:ℚ) (230797598440,230797598449) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (2371/4000:ℚ) (4365258271694,4365258271721) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (5371/4000:ℚ) (15953924428672,15953924428725) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw280,pw281,pw282,pw283]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt62 pt61 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def box_1001110 : RayRectangle := box_100111.half true false

private def pw284 := cornerPower qLo qHi (1761/8000:ℚ) (908145842856,908145842874) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (1239/8000:ℚ) (520176545689,520176545703) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (5239/8000:ℚ) (5112319363182,5112319363209) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (10239/8000:ℚ) (14786199364689,14786199364731) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw284,pw285,pw286,pw287]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half true true

private def pw288 := cornerPower qLo qHi (283/1000:ℚ) (1352390333583,1352390333604) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (217/1000:ℚ) (887796769585,887796769602) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (717/1000:ℚ) (5902055372090,5902055372114) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (1217/1000:ℚ) (13651562702142,13651562702173) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw33,![pw288,pw289,pw290,pw291]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt74 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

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

private def pw292 := cornerPower qLo qHi (3/500:ℚ) (3009213832,3009213835) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1003/500:ℚ) (30142771737347,30142771737574) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw292,pw292,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (491/2000:ℚ) (1079579165200,1079579165220) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (509/2000:ℚ) (1142976834017,1142976834036) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (3509/2000:ℚ) (24376645405525,24376645405674) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw294,pw295,pw295,pw296]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw297 := cornerPower qLo qHi (297/800:ℚ) (2079397320382,2079397320407) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (303/800:ℚ) (2146370784479,2146370784504) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (1303/800:ℚ) (21666129026284,21666129026400) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw297,pw298,pw298,pw299]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt75 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw300 := cornerPower qLo qHi (497/1000:ℚ) (3301689758208,3301689758236) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (503/1000:ℚ) (3365088165885,3365088165912) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1503/1000:ℚ) (19075386593476,19075386593562) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw33,![pw300,pw301,pw301,pw302]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def pw303 := cornerPower qLo qHi (3139/32000:ℚ) (252225697947,252225697956) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (1139/32000:ℚ) (50580335937,50580335942) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (29861/32000:ℚ) (8961460644021,8961460644031) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw111,pw111,![pw303,pw304,pw305,pw305]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_leaf box_110000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt50 pt69 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half true true

private def pw306 := cornerPower qLo qHi (1821/16000:ℚ) (319224697258,319224697268) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (321/16000:ℚ) (20386560631,20386560635) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (15179/16000:ℚ) (9199010095736,9199010095744) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (14679/16000:ℚ) (8723386936279,8723386936290) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw111,pw74,![pw306,pw307,pw308,pw309]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_leaf box_110000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 true check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pw310 := cornerPower qLo qHi (407/3200:ℚ) (380695730008,380695730019) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (7/3200:ℚ) (608019386,608019389) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (2993/3200:ℚ) (8994303117404,8994303117413) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw74,pw74,![pw310,pw311,pw312,pw312]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt83 pt70 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw313 := cornerPower qLo qHi (1269/8000:ℚ) (540280169104,540280169118) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (231/8000:ℚ) (36306558832,36306558836) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (7731/8000:ℚ) (9472322367253,9472322367260) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (7231/8000:ℚ) (8519878855368,8519878855380) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw74,pw15,![pw313,pw314,pw315,pw316]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw317 := cornerPower qLo qHi (2463/16000:ℚ) (515194709047,515194709060) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (537/16000:ℚ) (46082321520,46082321525) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (14537/16000:ℚ) (8590015193769,8590015193781) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (15537/16000:ℚ) (9545249030827,9545249030833) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw74,![pw317,pw318,pw319,pw320]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt84 pt72 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw321 := cornerPower qLo qHi (1483/8000:ℚ) (691653442018,691653442034) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (517/8000:ℚ) (130175570761,130175570768) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (7517/8000:ℚ) (9060120981722,9060120981731) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw321,pw322,pw323,pw323]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw324 := cornerPower qLo qHi (443/2000:ℚ) (917153253366,917153253384) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (91/1000:ℚ) (223933795972,223933795981) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (2057/2000:ℚ) (10455464976134,10455464976140) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (841/1000:ℚ) (7599840425104,7599840425121) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw74,pw17,![pw324,pw325,pw326,pw327]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt85 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw328 := cornerPower qLo qHi (993/4000:ℚ) (1098808888405,1098808888424) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (507/4000:ℚ) (378622281468,378622281480) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (4007/4000:ℚ) (10027751037213,10027751037216) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (3507/4000:ℚ) (8118209316357,8118209316371) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw328,pw329,pw330,pw331]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt88 pt87 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw332 := cornerPower qLo qHi (3319/16000:ℚ) (826593410450,826593410467) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1681/16000:ℚ) (281210380667,281210380677) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (13681/16000:ℚ) (7802237363777,7802237363793) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (16681/16000:ℚ) (10682948855434,10682948855442) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw17,pw74,![pw332,pw333,pw334,pw335]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt86 pt74 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw336 := cornerPower qLo qHi (1911/8000:ℚ) (1033769888025,1033769888044) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1089/8000:ℚ) (423959173401,423959173413) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (7089/8000:ℚ) (8256225135483,8256225135497) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (8089/8000:ℚ) (10176899941167,10176899941171) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw336,pw337,pw338,pw339]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw340 := cornerPower qLo qHi (1207/4000:ℚ) (1497133229100,1497133229122) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (793/4000:ℚ) (769323979887,769323979903) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (3793/4000:ℚ) (9192287199936,9192287199945) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw340,pw341,pw342,pw342]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt89 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw343 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2061/8000:ℚ) (1165300881856,1165300881876) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (939/8000:ℚ) (335206340339,335206340350) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (8939/8000:ℚ) (11923219215097,11923219215114) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (5939/8000:ℚ) (6236527514439,6236527514462) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw33,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (2489/8000:ℚ) (1571523379250,1571523379273) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1511/8000:ℚ) (712465254503,712465254519) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (8511/8000:ℚ) (11031145125795,11031145125806) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (6511/8000:ℚ) (7215016386141,7215016386160) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw15,pw343,![pw348,pw349,pw350,pw351]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw32.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt93 pt89 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw352 := cornerPower qLo qHi (187/500:ℚ) (2103863245189,2103863245215) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (251/1000:ℚ) (1118163625612,1118163625632) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (563/500:ℚ) (12069420441347,12069420441365) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (751/1000:ℚ) (6351758297106,6351758297128) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw356.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw356 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt55 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def box_11000110 : RayRectangle := box_1100011.half true false

private def pw357 := cornerPower qLo qHi (2917/8000:ℚ) (2020891704695,2020891704720) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2083/8000:ℚ) (1185077569437,1185077569457) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (8083/8000:ℚ) (10164938137439,10164938137443) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (7083/8000:ℚ) (8245152289562,8245152289576) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw17,pw343,![pw357,pw358,pw359,pw360]⟩

private theorem check_11000110 : CornerCheck form profiles criticalQ box_11000110 :=
  cornerCheck_leaf box_11000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt94 pt92 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000111 : RayRectangle := box_1100011.half true true

private def pw361 := cornerPower qLo qHi (171/400:ℚ) (2600444494420,2600444494447) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (129/400:ℚ) (1663558333983,1663558334006) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (429/400:ℚ) (11173225966146,11173225966158) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (329/400:ℚ) (7336578931915,7336578931934) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw361,pw362,pw363,pw364]⟩

private theorem check_11000111 : CornerCheck form profiles criticalQ box_11000111 :=
  cornerCheck_leaf box_11000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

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

private def pw365 := cornerPower qLo qHi (459/2000:ℚ) (970207290239,970207290257) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (291/2000:ℚ) (471160893228,471160893240) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (1541/2000:ℚ) (6615137644254,6615137644275) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (2291/2000:ℚ) (12402379351128,12402379351149) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw343,pw33,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (2339/8000:ℚ) (1424082990047,1424082990069) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1661/8000:ℚ) (827777923139,827777923156) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (6661/8000:ℚ) (7480236965650,7480236965667) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (8661/8000:ℚ) (11340871220255,11340871220268) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw343,pw15,![pw369,pw370,pw371,pw372]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_leaf box_11001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt91 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw373 := cornerPower qLo qHi (2767/8000:ℚ) (1858678083690,1858678083714) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (2233/8000:ℚ) (1323158219013,1323158219034) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (6233/8000:ℚ) (6732887864403,6732887864424) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (9233/8000:ℚ) (12550713923735,12550713923757) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw373,pw374,pw375,pw376]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt77 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half true true

private def box_11001010 : RayRectangle := box_1100101.half false false

private def pw377 := cornerPower qLo qHi (1421/4000:ℚ) (1939158828957,1939158828981) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1079/4000:ℚ) (1253416022752,1253416022773) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (3579/4000:ℚ) (8383956510185,8383956510198) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (4079/4000:ℚ) (10314833407236,10314833407241) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw343,pw17,![pw377,pw378,pw379,pw380]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt92 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half false true

private def pw381 := cornerPower qLo qHi (327/800:ℚ) (2422005520153,2422005520179) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (273/800:ℚ) (1819439737173,1819439737197) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (673/800:ℚ) (7603421432634,7603421432651) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (873/800:ℚ) (11484405665750,11484405665764) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw381,pw382,pw383,pw384]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 false check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def box_110011000 : RayRectangle := box_11001100.half false false

private def pw385 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (657/2000:ℚ) (1712879048421,1712879048444) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (117/500:ℚ) (1000531550104,1000531550122) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (1843/2000:ℚ) (8784690084258,8784690084269) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (123/125:ℚ) (9747595385608,9747595385613) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw385,pw17,![pw386,pw387,pw388,pw389]⟩

private def pw390 := cornerPower qLo qHi (3131/8000:ℚ) (2260868537785,2260868537810) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (2369/8000:ℚ) (1453141183070,1453141183092) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (7869/8000:ℚ) (9741708247271,9741708247276) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (7369/8000:ℚ) (8779024696146,8779024696157) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw385,pw343,![pw390,pw391,pw392,pw393]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw32.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw32 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011000 : CornerCheck form profiles criticalQ box_110011000 :=
  cornerCheck_leaf box_110011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt96 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_110011001 : RayRectangle := box_11001100.half false true

private def pw394 := cornerPower qLo qHi (669/1600:ℚ) (2510639890691,2510639890717) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (531/1600:ℚ) (1740855029348,1740855029371) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (1531/1600:ℚ) (9325158508655,9325158508662) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw343,pw343,![pw394,pw395,pw396,pw396]⟩

private def pw397 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw397.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw397 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011001 : CornerCheck form profiles criticalQ box_110011001 :=
  cornerCheck_leaf box_110011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_split box_11001100 false check_110011000 check_110011001

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw398 := cornerPower qLo qHi (481/1000:ℚ) (3134814633281,3134814633308) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (197/500:ℚ) (2284949889790,2284949889816) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (1019/1000:ℚ) (10302811999782,10302811999787) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (447/500:ℚ) (8372820719331,8372820719344) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw343,pw3,![pw398,pw399,pw400,pw401]⟩

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_leaf box_11001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw402 := cornerPower qLo qHi (3773/8000:ℚ) (3038527678334,3038527678362) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (3227/8000:ℚ) (2371720549034,2371720549060) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (7227/8000:ℚ) (8512410176885,8512410176897) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (8227/8000:ℚ) (10453451007874,10453451007881) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw3,pw343,![pw402,pw403,pw404,pw405]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_leaf box_11001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt105 pt102 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def box_110011110 : RayRectangle := box_11001111.half false false

private def pw406 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (3559/8000:ℚ) (2769940386271,2769940386298) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2941/8000:ℚ) (2047308461916,2047308461941) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (7441/8000:ℚ) (8915365818153,8915365818163) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (7941/8000:ℚ) (9883361413109,9883361413113) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw406,pw343,![pw407,pw408,pw409,pw410]⟩

private def pw411 := cornerPower qLo qHi (2031/4000:ℚ) (3415593514548,3415593514576) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (1719/4000:ℚ) (2622170531770,2622170531796) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (3969/4000:ℚ) (9877444138365,9877444138369) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (3719/4000:ℚ) (8909669465188,8909669465198) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw406,pw3,![pw411,pw412,pw413,pw414]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw356.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw356 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011110 : CornerCheck form profiles criticalQ box_110011110 :=
  cornerCheck_leaf box_110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt106 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110011111 : RayRectangle := box_11001111.half false true

private def pw415 := cornerPower qLo qHi (1069/2000:ℚ) (3705163024613,3705163024641) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (931/2000:ℚ) (2976220844358,2976220844385) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (1931/2000:ℚ) (9458732263074,9458732263080) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw415,pw416,pw417,pw417]⟩

private def pw418 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw418.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw418 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011111 : CornerCheck form profiles criticalQ box_110011111 :=
  cornerCheck_leaf box_110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt107 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_split box_11001111 false check_110011110 check_110011111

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

private def pw419 := cornerPower qLo qHi (357/800:ℚ) (2783521843281,2783521843308) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (243/800:ℚ) (1512891279429,1512891279452) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1043/800:ℚ) (15225749480214,15225749480260) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (443/800:ℚ) (3918879432217,3918879432244) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw33,pw7,![pw419,pw420,pw421,pw422]⟩

private def pw423 := cornerPower qLo qHi (1999/4000:ℚ) (3330692115499,3330692115527) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (1501/4000:ℚ) (2115019002240,2115019002265) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (5001/4000:ℚ) (14247425374363,14247425374400) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (2501/4000:ℚ) (4750647020790,4750647020817) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw423,pw424,pw425,pw426]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt111 pt95 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw427 := cornerPower qLo qHi (2213/4000:ℚ) (3913272537052,3913272537079) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (1787/4000:ℚ) (2788466631294,2788466631321) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (4787/4000:ℚ) (13293291286100,13293291286129) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (2787/4000:ℚ) (5640049215098,5640049215123) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw427,pw428,pw429,pw430]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt112 pt97 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def pw431 := cornerPower qLo qHi (679/1000:ℚ) (5414020513938,5414020513964) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (571/1000:ℚ) (4114123813533,4114123813561) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1321/1000:ℚ) (15546278093635,15546278093684) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw431,pw432,pw433,pw432]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt57 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw434 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (3923/8000:ℚ) (3232205716062,3232205716090) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (3077/8000:ℚ) (2199378690748,2199378690773) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (9077/8000:ℚ) (12216278230147,12216278230166) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (6077/8000:ℚ) (6467765831304,6467765831326) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw17,pw434,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (4351/8000:ℚ) (3808693162232,3808693162260) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (3649/8000:ℚ) (2881779370931,2881779370958) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (8649/8000:ℚ) (11315976769129,11315976769142) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (6649/8000:ℚ) (7458889456584,7458889456602) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw343,pw434,![pw439,pw440,pw441,pw442]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw18.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_leaf box_11011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt115 pt106 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def pw443 := cornerPower qLo qHi (2427/4000:ℚ) (4529796023650,4529796023677) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (2073/4000:ℚ) (3528218819276,3528218819304) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (4573/4000:ℚ) (12363790505416,12363790505437) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3073/4000:ℚ) (6584546444287,6584546444308) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw343,pw7,![pw443,pw444,pw445,pw446]⟩

private def pw447 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw447.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw447 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_leaf box_11011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt113 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def box_110110100 : RayRectangle := box_11011010.half false false

private def pw448 := cornerPower qLo qHi (913/1600:ℚ) (4109842194015,4109842194043) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (787/1600:ℚ) (3247890160286,3247890160314) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (1687/1600:ℚ) (10875428339825,10875428339834) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (1387/1600:ℚ) (7973763397848,7973763397863) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw406,pw434,![pw448,pw449,pw450,pw451]⟩

private theorem check_110110100 : CornerCheck form profiles criticalQ box_110110100 :=
  cornerCheck_leaf box_110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt116 pt109 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_110110101 : RayRectangle := box_11011010.half false true

private def pw452 := cornerPower qLo qHi (4779/8000:ℚ) (4419365841412,4419365841439) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (4221/8000:ℚ) (3629912165687,3629912165715) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (8221/8000:ℚ) (10441370205639,10441370205645) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (7221/8000:ℚ) (8501211692533,8501211692545) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw3,pw434,![pw452,pw453,pw454,pw455]⟩

private theorem check_110110101 : CornerCheck form profiles criticalQ box_110110101 :=
  cornerCheck_leaf box_110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt118 pt110 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_split box_11011010 false check_110110100 check_110110101

private def box_11011011 : RayRectangle := box_1101101.half true true

private def pw456 := cornerPower qLo qHi (2641/4000:ℚ) (5178984252285,5178984252311) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (2359/4000:ℚ) (4330293168325,4330293168353) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (4359/4000:ℚ) (11459395311209,11459395311223) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (3359/4000:ℚ) (7581944728648,7581944728666) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw456,pw457,pw458,pw459]⟩

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_leaf box_11011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw460 := cornerPower qLo qHi (293/400:ℚ) (6105555194286,6105555194309) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (257/400:ℚ) (4960050735592,4960050735619) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (507/400:ℚ) (14560244532561,14560244532600) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw343,pw0,![pw460,pw461,pw462,pw461]⟩

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_leaf box_1101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt114 pt117 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def pw463 := cornerPower qLo qHi (393/500:ℚ) (6827294817668,6827294817688) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (357/500:ℚ) (5862962978802,5862962978826) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (607/500:ℚ) (13598263747077,13598263747108) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw463,pw464,pw465,pw464]⟩

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_leaf box_1101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt121 pt120 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap27Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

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

private def pw466 := cornerPower qLo qHi (39/100:ℚ) (2248292112693,2248292112719) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (9/25:ℚ) (1980414521008,1980414521033) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (61/100:ℚ) (4568312856218,4568312856245) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (34/25:ℚ) (16279991063299,16279991063356) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw7,pw33,![pw466,pw467,pw468,pw469]⟩

private def pw470 := cornerPower qLo qHi (3623/8000:ℚ) (2849302640964,2849302640991) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (3377/8000:ℚ) (2548814020419,2548814020445) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (5377/8000:ℚ) (5327393775349,5327393775374) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (10377/8000:ℚ) (15103303979848,15103303979893) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw470,pw471,pw472,pw473]⟩

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_leaf box_1110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt100 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw474 := cornerPower qLo qHi (2063/4000:ℚ) (3501281051226,3501281051253) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (1937/4000:ℚ) (3168452291942,3168452291970) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (2937/4000:ℚ) (6128690638072,6128690638095) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (4937/4000:ℚ) (13959521850363,13959521850397) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw474,pw475,pw476,pw477]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt102 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw478 := cornerPower qLo qHi (2491/4000:ℚ) (4720575901388,4720575901415) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (2509/4000:ℚ) (4774754621595,4774754621622) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (5509/4000:ℚ) (16608486012698,16608486012758) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw478,pw479,pw479,pw480]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt125 pt81 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def box_11101000 : RayRectangle := box_1110100.half false false

private def pw481 := cornerPower qLo qHi (1849/4000:ℚ) (2943353908861,2943353908888) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (1651/4000:ℚ) (2459679017282,2459679017309) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (3151/4000:ℚ) (6851403073096,6851403073117) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (4651/4000:ℚ) (12699698370317,12699698370341) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw434,pw17,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (4201/8000:ℚ) (3602689724001,3602689724029) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (3799/8000:ℚ) (3071781559725,3071781559752) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (6799/8000:ℚ) (7727346913540,7727346913557) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (8799/8000:ℚ) (11628605271918,11628605271933) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw434,pw343,![pw485,pw486,pw487,pw488]⟩

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_leaf box_11101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt107 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11101001 : RayRectangle := box_1110100.half false true

private def pw489 := cornerPower qLo qHi (4629/8000:ℚ) (4201539608877,4201539608904) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (4371/8000:ℚ) (3836478712839,3836478712866) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (6371/8000:ℚ) (6970679782772,6970679782792) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (9371/8000:ℚ) (12849330685758,12849330685782) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw7,pw343,![pw489,pw490,pw491,pw492]⟩

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_leaf box_11101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt128 pt125 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 false check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def box_111010100 : RayRectangle := box_11101010.half true false

private def pw493 := cornerPower qLo qHi (8049/16000:ℚ) (3365750905992,3365750906020) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (6951/16000:ℚ) (2667646980352,2667646980379) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (14951/16000:ℚ) (8980970391160,8980970391170) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (15951/16000:ℚ) (9951504019821,9951504019824) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw3,pw406,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower qLo qHi (1781/3200:ℚ) (3950473380705,3950473380733) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (1619/3200:ℚ) (3396288978727,3396288978754) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (2819/3200:ℚ) (8179750258575,8179750258589) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (3419/3200:ℚ) (11106220230525,11106220230536) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw434,pw406,![pw497,pw498,pw499,pw500]⟩

private theorem check_111010100 : CornerCheck form profiles criticalQ box_111010100 :=
  cornerCheck_leaf box_111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt130 pt128 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111010101 : RayRectangle := box_11101010.half true true

private def pw501 := cornerPower qLo qHi (147/250:ℚ) (4309944820673,4309944820700) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (537/1000:ℚ) (3732668043239,3732668043267) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (114/125:ℚ) (8641583265345,8641583265356) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (1037/1000:ℚ) (10592750355753,10592750355760) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw434,pw3,![pw501,pw502,pw503,pw504]⟩

private theorem check_111010101 : CornerCheck form profiles criticalQ box_111010101 :=
  cornerCheck_leaf box_111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt110 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_split box_11101010 true check_111010100 check_111010101

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw505 := cornerPower qLo qHi (1283/2000:ℚ) (4947820517837,4947820517864) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (1217/2000:ℚ) (4550520900721,4550520900748) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (1717/2000:ℚ) (7852010277806,7852010277822) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (2217/2000:ℚ) (11773467868883,11773467868899) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw505,pw506,pw507,pw508]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt132 pt129 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw509 := cornerPower qLo qHi (1097/1600:ℚ) (5497984090956,5497984090982) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (1103/1600:ℚ) (5545721710800,5545721710825) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (2103/1600:ℚ) (15422885089005,15422885089053) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw0,pw343,![pw509,pw510,pw510,pw511]⟩

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_leaf box_1110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt129 pt126 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw512 := cornerPower qLo qHi (1497/2000:ℚ) (6318277963293,6318277963316) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1503/2000:ℚ) (6358462197850,6358462197872) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (2503/2000:ℚ) (14270009095040,14270009095077) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw512,pw513,pw513,pw514]⟩

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_leaf box_1110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt133 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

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

private def pw515 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (449/800:ℚ) (4003337710790,4003337710818) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (401/800:ℚ) (3346551008579,3346551008606) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (751/800:ℚ) (9046752313041,9046752313050) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (801/800:ℚ) (10019819273315,10019819273318) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw515,pw3,![pw516,pw517,pw518,pw519]⟩

private def pw520 := cornerPower qLo qHi (4993/8000:ℚ) (4737106296057,4737106296084) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (4507/8000:ℚ) (4027388216651,4027388216679) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (8007/8000:ℚ) (10013871970672,10013871970675) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (7507/8000:ℚ) (9041025114193,9041025114202) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw515,pw434,![pw520,pw521,pw522,pw523]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw18.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_leaf box_111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt119 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half false true

private def box_1111000010 : RayRectangle := box_111100001.half true false

private def pw524 := cornerPower qLo qHi (9483/16000:ℚ) (4364528773877,4364528773904) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (8517/16000:ℚ) (3681157776285,3681157776312) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (15517/16000:ℚ) (9525781740106,9525781740112) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw515,pw515,![pw524,pw525,pw526,pw526]⟩

private def pw527 := cornerPower qLo qHi (9911/16000:ℚ) (4680840331324,4680840331351) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (9089/16000:ℚ) (4080628527588,4080628527615) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (15089/16000:ℚ) (9112711245200,9112711245208) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (16089/16000:ℚ) (10088306864575,10088306864578) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw434,pw515,![pw527,pw528,pw529,pw530]⟩

private def pw531 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw531.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw531 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111000010 : CornerCheck form profiles criticalQ box_1111000010 :=
  cornerCheck_leaf box_1111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt138 pt132 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111000011 : RayRectangle := box_111100001.half true true

private def pw532 := cornerPower qLo qHi (5207/8000:ℚ) (5062915451758,5062915451784) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (4793/8000:ℚ) (4439903066032,4439903066060) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (7793/8000:ℚ) (9593005851911,9593005851917) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw434,pw434,![pw532,pw533,pw534,pw534]⟩

private theorem check_1111000011 : CornerCheck form profiles criticalQ box_1111000011 :=
  cornerCheck_leaf box_1111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt137 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_split box_111100001 true check_1111000010 check_1111000011

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 false check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half true true

private def box_111100010 : RayRectangle := box_11110001.half false false

private def pw535 := cornerPower qLo qHi (687/1000:ℚ) (5515470197453,5515470197478) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1251/2000:ℚ) (4753658007550,4753658007577) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (1063/1000:ℚ) (11016768646514,11016768646524) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1751/2000:ℚ) (8099872146747,8099872146761) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw515,pw7,![pw535,pw536,pw537,pw538]⟩

private theorem check_111100010 : CornerCheck form profiles criticalQ box_111100010 :=
  cornerCheck_leaf box_111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt120 pt137 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111100011 : RayRectangle := box_11110001.half false true

private def box_1111000110 : RayRectangle := box_111100011.half true false

private def pw539 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (10489/16000:ℚ) (5120828481646,5120828481672) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (9511/16000:ℚ) (4384971714784,4384971714811) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (16511/16000:ℚ) (10510905189462,10510905189468) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (14511/16000:ℚ) (8565677233394,8565677233406) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw515,pw539,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower qLo qHi (10917/16000:ℚ) (5455942690619,5455942690644) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (10083/16000:ℚ) (4810244240012,4810244240038) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (16083/16000:ℚ) (10082344588259,10082344588262) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (15083/16000:ℚ) (9106968667539,9106968667548) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw434,pw539,![pw544,pw545,pw546,pw547]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw447.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw447 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111000110 : CornerCheck form profiles criticalQ box_1111000110 :=
  cornerCheck_leaf box_1111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt142 pt140 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111000111 : RayRectangle := box_111100011.half true true

private def pw548 := cornerPower qLo qHi (571/800:ℚ) (5859709608784,5859709608808) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (529/800:ℚ) (5191422164160,5191422164186) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (829/800:ℚ) (10580610365203,10580610365210) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (729/800:ℚ) (8630322335539,8630322335550) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw434,pw7,![pw548,pw549,pw550,pw551]⟩

private def pw552 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw552.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw552 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111000111 : CornerCheck form profiles criticalQ box_1111000111 :=
  cornerCheck_leaf box_1111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt142 pt141 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111100011 : CornerCheck form profiles criticalQ box_111100011 :=
  cornerCheck_split box_111100011 true check_1111000110 check_1111000111

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_split box_11110001 false check_111100010 check_111100011

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw553 := cornerPower qLo qHi (10767/16000:ℚ) (5337604595103,5337604595128) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (10233/16000:ℚ) (4924156199117,4924156199143) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (14233/16000:ℚ) (8307045812561,8307045812574) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (17233/16000:ℚ) (11248655749950,11248655749962) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw7,pw515,![pw553,pw554,pw555,pw556]⟩

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_leaf box_111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt139 pt133 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def box_1111001010 : RayRectangle := box_111100101.half false false

private def pw557 := cornerPower qLo qHi (10339/16000:ℚ) (5005245886667,5005245886693) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (9661/16000:ℚ) (4495086399262,4495086399289) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (14661/16000:ℚ) (8706438706342,8706438706354) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (16661/16000:ℚ) (10662654946583,10662654946591) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw539,pw515,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (5421/8000:ℚ) (5396653928479,5396653928504) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (5079/8000:ℚ) (4867077223128,4867077223155) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (7579/8000:ℚ) (9178846851233,9178846851242) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (8079/8000:ℚ) (10156966486461,10156966486465) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw539,pw434,![pw561,pw562,pw563,pw564]⟩

private theorem check_1111001010 : CornerCheck form profiles criticalQ box_1111001010 :=
  cornerCheck_leaf box_1111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt140 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111001011 : RayRectangle := box_111100101.half false true

private def pw565 := cornerPower qLo qHi (1127/1600:ℚ) (5738190229664,5738190229689) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (1073/1600:ℚ) (5308561996774,5308561996799) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (1473/1600:ℚ) (8771472943847,8771472943857) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (1673/1600:ℚ) (10732729091706,10732729091715) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw7,pw434,![pw565,pw566,pw567,pw568]⟩

private theorem check_1111001011 : CornerCheck form profiles criticalQ box_1111001011 :=
  cornerCheck_leaf box_1111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt147 pt145 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_split box_111100101 false check_1111001010 check_1111001011

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def box_1111001100 : RayRectangle := box_111100110.half true false

private def pw569 := cornerPower qLo qHi (2269/3200:ℚ) (5798832437033,5798832437057) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (2131/3200:ℚ) (5249871498499,5249871498525) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (3131/3200:ℚ) (9660404277201,9660404277206) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw539,pw539,![pw569,pw570,pw571,pw571]⟩

private theorem check_1111001100 : CornerCheck form profiles criticalQ box_1111001100 :=
  cornerCheck_leaf box_1111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt143 pt147 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111001101 : RayRectangle := box_111100110.half true true

private def pw572 := cornerPower qLo qHi (1481/2000:ℚ) (6211580491979,6211580492002) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (697/1000:ℚ) (5643257038777,5643257038801) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (2019/2000:ℚ) (10150989263105,10150989263109) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (947/1000:ℚ) (9173088923927,9173088923935) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw539,pw7,![pw572,pw573,pw574,pw575]⟩

private theorem check_1111001101 : CornerCheck form profiles criticalQ box_1111001101 :=
  cornerCheck_leaf box_1111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_split box_111100110 true check_1111001100 check_1111001101

private def box_111100111 : RayRectangle := box_11110011.half false true

private def box_1111001110 : RayRectangle := box_111100111.half true false

private def pw576 := cornerPower qLo qHi (11773/16000:ℚ) (6149374560780,6149374560803) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (11227/16000:ℚ) (5703528255267,5703528255291) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (15227/16000:ℚ) (9245158796911,9245158796919) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (16227/16000:ℚ) (10225797833693,10225797833697) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw7,pw539,![pw576,pw577,pw578,pw579]⟩

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_leaf box_1111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt149 pt148 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half true true

private def box_11110011110 : RayRectangle := box_1111001111.half false false

private def pw580 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (11559/16000:ℚ) (5973154392144,5973154392168) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (10941/16000:ℚ) (5474965549946,5474965549972) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (15441/16000:ℚ) (9451939911803,9451939911810) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (15941/16000:ℚ) (9941617574885,9941617574889) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw580,pw539,![pw581,pw582,pw583,pw584]⟩

private def pw585 := cornerPower qLo qHi (6031/8000:ℚ) (6390341352039,6390341352061) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (5719/8000:ℚ) (5874355021284,5874355021308) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (7969/8000:ℚ) (9938652348668,9938652348672) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (7719/8000:ℚ) (9449029455422,9449029455428) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw580,pw7,![pw585,pw586,pw587,pw588]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (23/32:ℚ) pw552.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw552 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110011110 : CornerCheck form profiles criticalQ box_11110011110 :=
  cornerCheck_leaf box_11110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11110011111 : RayRectangle := box_1111001111.half false true

private def pw589 := cornerPower qLo qHi (3069/4000:ℚ) (6570967159830,6570967159852) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (2931/4000:ℚ) (6108858280285,6108858280308) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (3931/4000:ℚ) (9727976696689,9727976696694) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw589,pw590,pw591,pw591]⟩

private def pw592 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (23/32:ℚ) (3/4:ℚ) pw592.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((23/32:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw592 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110011111 : CornerCheck form profiles criticalQ box_11110011111 :=
  cornerCheck_leaf box_11110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt151 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_split box_1111001111 false check_11110011110 check_11110011111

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

private def pw593 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (1157/1600:ℚ) (5982166284606,5982166284630) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1043/1600:ℚ) (5075249826750,5075249826776) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (1843/1600:ℚ) (12511955213284,12511955213306) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (1243/1600:ℚ) (6702096521846,6702096521867) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw3,pw593,![pw594,pw595,pw596,pw597]⟩

private def pw598 := cornerPower qLo qHi (5999/8000:ℚ) (6336684065676,6336684065698) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (5501/8000:ℚ) (5523425200377,5523425200402) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (9001/8000:ℚ) (12054558472706,12054558472724) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (6501/8000:ℚ) (7197460876455,7197460876474) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw515,pw593,![pw598,pw599,pw600,pw601]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_leaf box_111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt155 pt141 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111101001 : RayRectangle := box_11110100.half false true

private def pw602 := cornerPower qLo qHi (6213/8000:ℚ) (6698678477820,6698678477841) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (5787/8000:ℚ) (5985444579483,5985444579507) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (8787/8000:ℚ) (11603479393810,11603479393825) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (6787/8000:ℚ) (7705741563720,7705741563736) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw434,pw593,![pw602,pw603,pw604,pw605]⟩

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_leaf box_111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt156 pt144 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 false check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half true true

private def pw606 := cornerPower qLo qHi (1679/2000:ℚ) (7578367458134,7578367458151) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (1571/2000:ℚ) (6820412506746,6820412506767) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (2321/2000:ℚ) (12660770321692,12660770321715) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw434,pw0,![pw606,pw607,pw608,pw607]⟩

private def pw609 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw609.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw609 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_leaf box_11110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt122 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 true check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half false true

private def box_11110110 : RayRectangle := box_1111011.half true false

private def box_111101100 : RayRectangle := box_11110110.half false false

private def box_1111011000 : RayRectangle := box_111101100.half true false

private def pw610 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (11923/16000:ℚ) (6274017194812,6274017194835) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (11077/16000:ℚ) (5583222465915,5583222465940) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (17077/16000:ℚ) (11087691106643,11087691106654) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (14077/16000:ℚ) (8163200022727,8163200022741) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw434,pw610,![pw611,pw612,pw613,pw614]⟩

private def pw615 := cornerPower qLo qHi (12351/16000:ℚ) (6634709407090,6634709407111) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (11649/16000:ℚ) (6047035230015,6047035230039) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (16649/16000:ℚ) (10650485438541,10650485438549) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (14649/16000:ℚ) (8695146645787,8695146645798) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw539,pw610,![pw615,pw616,pw617,pw618]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw16.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011000 : CornerCheck form profiles criticalQ box_1111011000 :=
  cornerCheck_leaf box_1111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt159 pt150 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111011001 : RayRectangle := box_111101100.half true true

private def pw619 := cornerPower qLo qHi (6427/8000:ℚ) (7068041510878,7068041510897) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (6073/8000:ℚ) (6461019612707,6461019612729) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (8573/8000:ℚ) (11158781394420,11158781394431) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (7073/8000:ℚ) (8226709737243,8226709737257) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw539,pw593,![pw619,pw620,pw621,pw622]⟩

private def pw623 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw623.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw623 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111011001 : CornerCheck form profiles criticalQ box_1111011001 :=
  cornerCheck_leaf box_1111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt157 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_split box_111101100 true check_1111011000 check_1111011001

private def box_111101101 : RayRectangle := box_11110110.half false true

private def box_1111011010 : RayRectangle := box_111101101.half true false

private def box_11110110100 : RayRectangle := box_1111011010.half false false

private def pw624 := cornerPower qLo qHi (2513/3200:ℚ) (6817832300670,6817832300690) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (2387/3200:ℚ) (6284028442467,6284028442490) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (3287/3200:ℚ) (10434325452217,10434325452223) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (2987/3200:ℚ) (8965741929978,8965741929988) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw580,pw610,![pw624,pw625,pw626,pw627]⟩

private theorem check_11110110100 : CornerCheck form profiles criticalQ box_11110110100 :=
  cornerCheck_leaf box_11110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt160 pt153 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11110110101 : RayRectangle := box_1111011010.half false true

private def pw628 := cornerPower qLo qHi (12779/16000:ℚ) (7002788783520,7002788783540) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (12221/16000:ℚ) (6524367336354,6524367336376) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (16221/16000:ℚ) (10219805689771,10219805689775) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (15221/16000:ℚ) (9239385548936,9239385548943) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw7,pw610,![pw628,pw629,pw630,pw631]⟩

private theorem check_11110110101 : CornerCheck form profiles criticalQ box_11110110101 :=
  cornerCheck_leaf box_11110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt162 pt154 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111011010 : CornerCheck form profiles criticalQ box_1111011010 :=
  cornerCheck_split box_1111011010 false check_11110110100 check_11110110101

private def box_1111011011 : RayRectangle := box_111101101.half true true

private def pw632 := cornerPower qLo qHi (6641/8000:ℚ) (7444670296902,7444670296919) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (6359/8000:ℚ) (6949881456608,6949881456628) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (8359/8000:ℚ) (10720530116883,10720530116891) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (7359/8000:ℚ) (8760149813316,8760149813327) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw7,pw593,![pw632,pw633,pw634,pw635]⟩

private theorem check_1111011011 : CornerCheck form profiles criticalQ box_1111011011 :=
  cornerCheck_leaf box_1111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt161 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_split box_111101101 true check_1111011010 check_1111011011

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 false check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half true true

private def box_111101110 : RayRectangle := box_11110111.half false false

private def pw636 := cornerPower qLo qHi (693/800:ℚ) (7964653483884,7964653483899) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (657/800:ℚ) (7318914748537,7318914748555) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (907/800:ℚ) (12201349748712,12201349748731) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw539,pw0,![pw636,pw637,pw638,pw637]⟩

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_leaf box_111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt158 pt161 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111101111 : RayRectangle := box_11110111.half false true

private def pw639 := cornerPower qLo qHi (893/1000:ℚ) (8357981497207,8357981497220) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (857/1000:ℚ) (7830276823359,7830276823375) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (1107/1000:ℚ) (11748226842845,11748226842861) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw639,pw640,pw641,pw640]⟩

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt161 pt165 pt164 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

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

private def pw642 := cornerPower qLo qHi (139/200:ℚ) (5617613305085,5617613305110) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (17/25:ℚ) (5426663687781,5426663687807) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (161/200:ℚ) (7090714559488,7090714559508) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (59/50:ℚ) (12999608885876,12999608885902) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw593,pw3,![pw642,pw643,pw644,pw645]⟩

private def pw646 := cornerPower qLo qHi (6063/8000:ℚ) (6444165437222,6444165437244) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (5937/8000:ℚ) (6233199112820,6233199112842) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (6937/8000:ℚ) (7977408439506,7977408439521) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (8937/8000:ℚ) (11918991310714,11918991310731) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw593,pw434,![pw646,pw647,pw648,pw649]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt148 pt167 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw650 := cornerPower qLo qHi (6491/8000:ℚ) (7179921156185,7179921156204) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (6509/8000:ℚ) (7211504021534,7211504021553) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (9509/8000:ℚ) (13150531007059,13150531007086) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw0,pw434,![pw650,pw651,pw651,pw652]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt168 pt135 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def box_1111101000 : RayRectangle := box_111110100.half false false

private def pw653 := cornerPower qLo qHi (5849/8000:ℚ) (6087400010245,6087400010269) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (5651/8000:ℚ) (5764035457978,5764035458002) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (7151/8000:ℚ) (8370965285305,8370965285318) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (8651/8000:ℚ) (11320124442117,11320124442129) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw610,pw434,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (12201/16000:ℚ) (6507452310169,6507452310191) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (11799/16000:ℚ) (6170913112095,6170913112118) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (14799/16000:ℚ) (8836685629768,8836685629778) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (16799/16000:ℚ) (10802972500536,10802972500545) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw610,pw539,![pw657,pw658,pw659,pw660]⟩

private theorem check_1111101000 : CornerCheck form profiles criticalQ box_1111101000 :=
  cornerCheck_leaf box_1111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt151 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111101001 : RayRectangle := box_111110100.half false true

private def pw661 := cornerPower qLo qHi (12629/16000:ℚ) (6872954792869,6872954792890) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (12371/16000:ℚ) (6651745671243,6651745671265) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (14371/16000:ℚ) (8435065403773,8435065403786) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (17371/16000:ℚ) (11391760052649,11391760052662) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw593,pw539,![pw661,pw662,pw663,pw664]⟩

private theorem check_1111101001 : CornerCheck form profiles criticalQ box_1111101001 :=
  cornerCheck_leaf box_1111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt171 pt168 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_split box_111110100 false check_1111101000 check_1111101001

private def box_111110101 : RayRectangle := box_11111010.half true true

private def box_1111101010 : RayRectangle := box_111110101.half false false

private def box_11111010100 : RayRectangle := box_1111101010.half true false

private def pw665 := cornerPower qLo qHi (24049/32000:ℚ) (6358881278302,6358881278324) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (22951/32000:ℚ) (5904909608404,5904909608428) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (30951/32000:ℚ) (9485433929411,9485433929417) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (31951/32000:ℚ) (9975741133502,9975741133505) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw7,pw580,![pw665,pw666,pw667,pw668]⟩

private def pw669 := cornerPower qLo qHi (4981/6400:ℚ) (6721335006878,6721335006899) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (4819/6400:ℚ) (6378169995693,6378169995716) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (6019/6400:ℚ) (9073019096701,9073019096710) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (6619/6400:ℚ) (10547757033441,10547757033448) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw610,pw580,![pw669,pw670,pw671,pw672]⟩

private theorem check_11111010100 : CornerCheck form profiles criticalQ box_11111010100 :=
  cornerCheck_leaf box_11111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt173 pt171 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_11111010101 : RayRectangle := box_1111101010.half true true

private def pw673 := cornerPower qLo qHi (397/500:ℚ) (6937759695174,6937759695194) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (1537/2000:ℚ) (6587942881792,6587942881813) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (239/250:ℚ) (9311646750145,9311646750152) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (2037/2000:ℚ) (10294800602828,10294800602833) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw610,pw7,![pw673,pw674,pw675,pw676]⟩

private theorem check_11111010101 : CornerCheck form profiles criticalQ box_11111010101 :=
  cornerCheck_leaf box_11111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt173 pt154 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1111101010 : CornerCheck form profiles criticalQ box_1111101010 :=
  cornerCheck_split box_1111101010 true check_11111010100 check_11111010101

private def box_1111101011 : RayRectangle := box_111110101.half false true

private def pw677 := cornerPower qLo qHi (3283/4000:ℚ) (7311853476336,7311853476354) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (3217/4000:ℚ) (7080246745378,7080246745398) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (3717/4000:ℚ) (8902076418317,8902076418327) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (4217/4000:ℚ) (10873384884177,10873384884186) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw593,pw7,![pw677,pw678,pw679,pw680]⟩

private theorem check_1111101011 : CornerCheck form profiles criticalQ box_1111101011 :=
  cornerCheck_leaf box_1111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt175 pt172 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_split box_111110101 false check_1111101010 check_1111101011

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw681 := cornerPower qLo qHi (2697/3200:ℚ) (7625816831678,7625816831695) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (2703/3200:ℚ) (7652723385279,7652723385296) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (3703/3200:ℚ) (12603539893122,12603539893145) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw0,pw539,![pw681,pw682,pw682,pw683]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt172 pt169 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw684 := cornerPower qLo qHi (3497/4000:ℚ) (8081550285648,8081550285662) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (3503/4000:ℚ) (8103538356278,8103538356293) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (4503/4000:ℚ) (12065173474977,12065173474995) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw684,pw685,pw685,pw686]⟩

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_leaf box_111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt172 pt176 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def box_1111110000 : RayRectangle := box_111111000.half true false

private def box_11111100000 : RayRectangle := box_1111110000.half false false

private def pw687 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (1249/1600:ℚ) (6753444351857,6753444351878) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (1201/1600:ℚ) (6346732084560,6346732084582) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (1551/1600:ℚ) (9518971654234,9518971654240) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (1601/1600:ℚ) (10009907826299,10009907826302) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw687,pw7,![pw688,pw689,pw690,pw691]⟩

private def pw692 := cornerPower qLo qHi (12993/16000:ℚ) (7189566047790,7189566047809) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (12507/16000:ℚ) (6768019186050,6768019186071) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (16007/16000:ℚ) (10006935098191,10006935098194) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (15507/16000:ℚ) (9516053596290,9516053596297) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw687,pw610,![pw692,pw693,pw694,pw695]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (25/32:ℚ) pw16.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100000 : CornerCheck form profiles criticalQ box_11111100000 :=
  cornerCheck_leaf box_11111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt163 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111100001 : RayRectangle := box_1111110000.half false true

private def box_111111000010 : RayRectangle := box_11111100001.half true false

private def pw696 := cornerPower qLo qHi (25483/32000:ℚ) (6970246250388,6970246250408) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (24517/32000:ℚ) (6556126667577,6556126667599) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (31517/32000:ℚ) (9761828055025,9761828055030) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw687,pw687,![pw696,pw697,pw698,pw698]⟩

private def pw699 := cornerPower qLo qHi (25911/32000:ℚ) (7156705364690,7156705364710) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (25089/32000:ℚ) (6800210538403,6800210538424) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (31089/32000:ℚ) (9552553045896,9552553045902) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (32089/32000:ℚ) (10044117614675,10044117614678) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw610,pw687,![pw699,pw700,pw701,pw702]⟩

private def pw703 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (25/32:ℚ) (13/16:ℚ) pw703.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw703 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000010 : CornerCheck form profiles criticalQ box_111111000010 :=
  cornerCheck_leaf box_111111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt181 pt175 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111000011 : RayRectangle := box_11111100001.half true true

private def pw704 := cornerPower qLo qHi (13207/16000:ℚ) (7378151585618,7378151585636) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (12793/16000:ℚ) (7014952332292,7014952332312) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (15793/16000:ℚ) (9795722793078,9795722793082) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw610,pw610,![pw704,pw705,pw706,pw706]⟩

private theorem check_111111000011 : CornerCheck form profiles criticalQ box_111111000011 :=
  cornerCheck_leaf box_111111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt180 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111100001 : CornerCheck form profiles criticalQ box_11111100001 :=
  cornerCheck_split box_11111100001 true check_111111000010 check_111111000011

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_split box_1111110000 false check_11111100000 check_11111100001

private def box_1111110001 : RayRectangle := box_111111000.half true true

private def box_11111100010 : RayRectangle := box_1111110001.half false false

private def pw707 := cornerPower qLo qHi (1687/2000:ℚ) (7635678506697,7635678506714) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (3251/4000:ℚ) (7199215717066,7199215717085) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (2063/2000:ℚ) (10503843153680,10503843153687) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (3751/4000:ℚ) (9031482757718,9031482757727) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw687,pw593,![pw707,pw708,pw709,pw710]⟩

private theorem check_11111100010 : CornerCheck form profiles criticalQ box_11111100010 :=
  cornerCheck_leaf box_11111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt180 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111100011 : RayRectangle := box_1111110001.half false true

private def box_111111000110 : RayRectangle := box_11111100011.half true false

private def pw711 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (26489/32000:ℚ) (7411383398473,7411383398491) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (25511/32000:ℚ) (6982388918245,6982388918265) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (32511/32000:ℚ) (10254278215088,10254278215093) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (30511/32000:ℚ) (9272599895755,9272599895762) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw687,pw711,![pw712,pw713,pw714,pw715]⟩

private def pw716 := cornerPower qLo qHi (26917/32000:ℚ) (7602078481849,7602078481866) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (26083/32000:ℚ) (7232148200717,7232148200736) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (32083/32000:ℚ) (10041141140655,10041141140658) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (31083/32000:ℚ) (9549631192435,9549631192441) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw610,pw711,![pw716,pw717,pw718,pw719]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (27/32:ℚ) pw623.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw623 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000110 : CornerCheck form profiles criticalQ box_111111000110 :=
  cornerCheck_leaf box_111111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt185 pt183 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111000111 : RayRectangle := box_11111100011.half true true

private def pw720 := cornerPower qLo qHi (1371/1600:ℚ) (7828466705845,7828466705861) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (1329/1600:ℚ) (7451778625023,7451778625041) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (1629/1600:ℚ) (10288793564653,10288793564658) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (1529/1600:ℚ) (9305858210294,9305858210301) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw610,pw593,![pw720,pw721,pw722,pw723]⟩

private def pw724 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (27/32:ℚ) (7/8:ℚ) pw724.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw724 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000111 : CornerCheck form profiles criticalQ box_111111000111 :=
  cornerCheck_leaf box_111111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt184 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111100011 : CornerCheck form profiles criticalQ box_11111100011 :=
  cornerCheck_split box_11111100011 true check_111111000110 check_111111000111

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_split box_1111110001 false check_11111100010 check_11111100011

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 true check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half false true

private def box_1111110010 : RayRectangle := box_111111001.half true false

private def box_11111100100 : RayRectangle := box_1111110010.half true false

private def pw725 := cornerPower qLo qHi (26767/32000:ℚ) (7535042656564,7535042656581) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (26233/32000:ℚ) (7298179421505,7298179421524) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (30233/32000:ℚ) (9139048482557,9139048482566) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (33233/32000:ℚ) (10617552119105,10617552119113) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw593,pw687,![pw725,pw726,pw727,pw728]⟩

private theorem check_11111100100 : CornerCheck form profiles criticalQ box_11111100100 :=
  cornerCheck_leaf box_11111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt182 pt176 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_11111100101 : RayRectangle := box_1111110010.half true true

private def box_111111001010 : RayRectangle := box_11111100101.half false false

private def pw729 := cornerPower qLo qHi (26339/32000:ℚ) (7344974923197,7344974923216) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (25661/32000:ℚ) (7047571630619,7047571630639) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (30661/32000:ℚ) (9344956626400,9344956626407) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (32661/32000:ℚ) (10329366176282,10329366176288) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw711,pw687,![pw729,pw730,pw731,pw732]⟩

private def pw733 := cornerPower qLo qHi (13421/16000:ℚ) (7568533177336,7568533177353) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (13079/16000:ℚ) (7265136124206,7265136124225) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (15579/16000:ℚ) (9586178064146,9586178064152) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (16079/16000:ℚ) (10078370460146,10078370460149) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw711,pw610,![pw733,pw734,pw735,pw736]⟩

private theorem check_111111001010 : CornerCheck form profiles criticalQ box_111111001010 :=
  cornerCheck_leaf box_111111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt183 pt189 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111111001011 : RayRectangle := box_11111100101.half false true

private def pw737 := cornerPower qLo qHi (2727/3200:ℚ) (7760698880318,7760698880334) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (2673/3200:ℚ) (7518540865690,7518540865708) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (3073/3200:ℚ) (9378310380973,9378310380980) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (3273/3200:ℚ) (10363974492246,10363974492251) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw593,pw610,![pw737,pw738,pw739,pw740]⟩

private theorem check_111111001011 : CornerCheck form profiles criticalQ box_111111001011 :=
  cornerCheck_leaf box_111111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt189 pt190 pt188 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111100101 : CornerCheck form profiles criticalQ box_11111100101 :=
  cornerCheck_split box_11111100101 false check_111111001010 check_111111001011

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_split box_1111110010 true check_11111100100 check_11111100101

private def box_1111110011 : RayRectangle := box_111111001.half true true

private def box_11111100110 : RayRectangle := box_1111110011.half false false

private def box_111111001100 : RayRectangle := box_11111100110.half true false

private def pw741 := cornerPower qLo qHi (5469/6400:ℚ) (7794555611469,7794555611485) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (5331/6400:ℚ) (7485132273892,7485132273909) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (6331/6400:ℚ) (9829660871492,9829660871496) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw711,pw711,![pw741,pw742,pw743,pw743]⟩

private theorem check_111111001100 : CornerCheck form profiles criticalQ box_111111001100 :=
  cornerCheck_leaf box_111111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt183 pt186 pt190 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111001101 : RayRectangle := box_11111100110.half true true

private def pw744 := cornerPower qLo qHi (3481/4000:ℚ) (8023023309213,8023023309228) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (1697/2000:ℚ) (7707541156726,7707541156742) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (4019/4000:ℚ) (10075390243555,10075390243559) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (1947/2000:ℚ) (9583252418664,9583252418670) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw711,pw593,![pw744,pw745,pw746,pw747]⟩

private theorem check_111111001101 : CornerCheck form profiles criticalQ box_111111001101 :=
  cornerCheck_leaf box_111111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt187 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_split box_11111100110 true check_111111001100 check_111111001101

private def box_11111100111 : RayRectangle := box_1111110011.half false true

private def box_111111001110 : RayRectangle := box_11111100111.half true false

private def pw748 := cornerPower qLo qHi (27773/32000:ℚ) (7988803156853,7988803156868) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (27227/32000:ℚ) (7741312230792,7741312230808) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (31227/32000:ℚ) (9619846668862,9619846668868) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (32227/32000:ℚ) (10112666324344,10112666324347) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw593,pw711,![pw748,pw749,pw750,pw751]⟩

private theorem check_111111001110 : CornerCheck form profiles criticalQ box_111111001110 :=
  cornerCheck_leaf box_111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt192 pt191 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111001111 : RayRectangle := box_11111100111.half true true

private def box_1111110011110 : RayRectangle := box_111111001111.half false false

private def pw752 := cornerPower qLo qHi (55/64:ℚ) (7864698390614,7864698390629) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (27559/32000:ℚ) (7891458799030,7891458799046) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (26941/32000:ℚ) (7612824539256,7612824539273) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (31441/32000:ℚ) (9724544926111,9724544926116) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (31941/32000:ℚ) (9970793016639,9970793016642) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw752,pw711,![pw753,pw754,pw755,pw756]⟩

private def pw757 := cornerPower qLo qHi (14031/16000:ℚ) (8120961211597,8120961211611) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (13719/16000:ℚ) (7836613450875,7836613450891) (by decide +kernel)

private def pw759 := cornerPower qLo qHi (15969/16000:ℚ) (9969308758266,9969308758269) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (15719/16000:ℚ) (9723074304099,9723074304104) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw752,pw593,![pw757,pw758,pw759,pw760]⟩

private def pw761 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap44Cap : ℚ := cornerSeparatedError qHi (27/32:ℚ) (55/64:ℚ) pw724.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((27/32:ℚ):ℝ) ((55/64:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw724 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110011110 : CornerCheck form profiles criticalQ box_1111110011110 :=
  cornerCheck_leaf box_1111110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt192 pt193 pt195 pt196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111110011111 : RayRectangle := box_111111001111.half false true

private def pw762 := cornerPower qLo qHi (7069/8000:ℚ) (8219336984792,8219336984806) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (6931/8000:ℚ) (7966475159190,7966475159206) (by decide +kernel)

private def pw764 := cornerPower qLo qHi (7931/8000:ℚ) (9863642251033,9863642251037) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw593,pw593,![pw762,pw763,pw764,pw764]⟩

private def pw765 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (55/64:ℚ) (7/8:ℚ) pw765.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((55/64:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw765 (B:=(55/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110011111 : CornerCheck form profiles criticalQ box_1111110011111 :=
  cornerCheck_leaf box_1111110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt195 pt196 pt194 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_111111001111 : CornerCheck form profiles criticalQ box_111111001111 :=
  cornerCheck_split box_111111001111 false check_1111110011110 check_1111110011111

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_split box_11111100111 true check_111111001110 check_111111001111

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 false check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 true check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def box_1111110100 : RayRectangle := box_111111010.half true false

private def box_11111101000 : RayRectangle := box_1111110100.half true false

private def pw766 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (27067/32000:ℚ) (7669333188724,7669333188741) (by decide +kernel)

private def pw768 := cornerPower qLo qHi (25933/32000:ℚ) (7166338739552,7166338739571) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (33933/32000:ℚ) (10974193327066,10974193327076) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (28933/32000:ℚ) (8524081049274,8524081049287) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw7,pw766,![pw767,pw768,pw769,pw770]⟩

private def pw771 := cornerPower qLo qHi (27923/32000:ℚ) (8057297415087,8057297415102) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (27077/32000:ℚ) (7673824605932,7673824605949) (by decide +kernel)

private def pw773 := cornerPower qLo qHi (33077/32000:ℚ) (10538665856062,10538665856069) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (30077/32000:ℚ) (9064419600919,9064419600928) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw610,pw766,![pw771,pw772,pw773,pw774]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw609.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw609 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101000 : CornerCheck form profiles criticalQ box_11111101000 :=
  cornerCheck_leaf box_11111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt198 pt187 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111101001 : RayRectangle := box_1111110100.half true true

private def pw775 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (2757/3200:ℚ) (7896451737453,7896451737468) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (2643/3200:ℚ) (7385236413498,7385236413516) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (3443/3200:ℚ) (11230039229203,11230039229215) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (2843/3200:ℚ) (8290400921647,8290400921661) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw7,pw775,![pw776,pw777,pw778,pw779]⟩

private def pw780 := cornerPower qLo qHi (14213/16000:ℚ) (8288552249985,8288552249998) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (13787/16000:ℚ) (7898267640387,7898267640403) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (16787/16000:ℚ) (10790744109346,10790744109355) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (14787/16000:ℚ) (8825331489634,8825331489645) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw610,pw775,![pw780,pw781,pw782,pw783]⟩

private def pw784 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw784.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw784 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101001 : CornerCheck form profiles criticalQ box_11111101001 :=
  cornerCheck_leaf box_11111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt198 pt200 pt199 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111110100 : CornerCheck form profiles criticalQ box_1111110100 :=
  cornerCheck_split box_1111110100 true check_11111101000 check_11111101001

private def box_1111110101 : RayRectangle := box_111111010.half true true

private def pw785 := cornerPower qLo qHi (3679/4000:ℚ) (8758263149760,8758263149771) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (3571/4000:ℚ) (8354273209828,8354273209841) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (4321/4000:ℚ) (11301464331947,11301464331959) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw610,pw0,![pw785,pw786,pw787,pw786]⟩

private def pw788 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap48Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw788.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw788 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110101 : CornerCheck form profiles criticalQ box_1111110101 :=
  cornerCheck_leaf box_1111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt200 pt166 pt201 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_split box_111111010 true check_1111110100 check_1111110101

private def box_111111011 : RayRectangle := box_11111101.half false true

private def box_1111110110 : RayRectangle := box_111111011.half true false

private def box_11111101100 : RayRectangle := box_1111110110.half false false

private def box_111111011000 : RayRectangle := box_11111101100.half true false

private def pw789 := cornerPower qLo qHi (28351/32000:ℚ) (8253917840317,8253917840331) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (27649/32000:ℚ) (7932344342616,7932344342632) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (32649/32000:ℚ) (10323351700799,10323351700805) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (30649/32000:ℚ) (9339160451351,9339160451358) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw711,pw766,![pw789,pw790,pw791,pw792]⟩

private theorem check_111111011000 : CornerCheck form profiles criticalQ box_111111011000 :=
  cornerCheck_leaf box_111111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt199 pt193 pt203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111011001 : RayRectangle := box_11111101100.half true true

private def pw793 := cornerPower qLo qHi (14427/16000:ℚ) (8487221239722,8487221239734) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (14073/16000:ℚ) (8159523872812,8159523872827) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (16573/16000:ℚ) (10573531077019,10573531077025) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (15073/16000:ℚ) (9097400674053,9097400674062) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw711,pw775,![pw793,pw794,pw795,pw796]⟩

private theorem check_111111011001 : CornerCheck form profiles criticalQ box_111111011001 :=
  cornerCheck_leaf box_111111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt199 pt201 pt203 pt204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111101100 : CornerCheck form profiles criticalQ box_11111101100 :=
  cornerCheck_split box_11111101100 true check_111111011000 check_111111011001

private def box_11111101101 : RayRectangle := box_1111110110.half false true

private def box_111111011010 : RayRectangle := box_11111101101.half true false

private def box_1111110110100 : RayRectangle := box_111111011010.half false false

private def pw797 := cornerPower qLo qHi (5713/6400:ℚ) (8352882758652,8352882758666) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (5587/6400:ℚ) (8062786274888,8062786274902) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (6487/6400:ℚ) (10216310871152,10216310871156) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (6187/6400:ℚ) (9477663306781,9477663306788) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw752,pw766,![pw797,pw798,pw799,pw800]⟩

private theorem check_1111110110100 : CornerCheck form profiles criticalQ box_1111110110100 :=
  cornerCheck_leaf box_1111110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt193 pt203 pt196 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111110110101 : RayRectangle := box_111111011010.half false true

private def pw801 := cornerPower qLo qHi (28779/32000:ℚ) (8452282330993,8452282331006) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (28221/32000:ℚ) (8194011761478,8194011761492) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (32221/32000:ℚ) (10109682368514,10109682368518) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (31221/32000:ℚ) (9616917234842,9616917234848) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw593,pw766,![pw801,pw802,pw803,pw804]⟩

private theorem check_1111110110101 : CornerCheck form profiles criticalQ box_1111110110101 :=
  cornerCheck_leaf box_1111110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt196 pt205 pt197 pt206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_111111011010 : CornerCheck form profiles criticalQ box_111111011010 :=
  cornerCheck_split box_111111011010 false check_1111110110100 check_1111110110101

private def box_111111011011 : RayRectangle := box_11111101101.half true true

private def pw805 := cornerPower qLo qHi (14641/16000:ℚ) (8687621610674,8687621610685) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (14359/16000:ℚ) (8423904596436,8423904596448) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (16359/16000:ℚ) (10357952585974,10357952585980) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (15359/16000:ℚ) (9372506577855,9372506577862) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw593,pw775,![pw805,pw806,pw807,pw808]⟩

private theorem check_111111011011 : CornerCheck form profiles criticalQ box_111111011011 :=
  cornerCheck_leaf box_111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt203 pt204 pt206 pt207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111101101 : CornerCheck form profiles criticalQ box_11111101101 :=
  cornerCheck_split box_11111101101 true check_111111011010 check_111111011011

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_split box_1111110110 false check_11111101100 check_11111101101

private def box_1111110111 : RayRectangle := box_111111011.half true true

private def box_11111101110 : RayRectangle := box_1111110111.half true false

private def pw809 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw810 := cornerPower qLo qHi (28929/32000:ℚ) (8522213313125,8522213313137) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (28071/32000:ℚ) (8125089699836,8125089699850) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (34071/32000:ℚ) (11045014711551,11045014711561) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (29071/32000:ℚ) (8588610387991,8588610388002) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw610,pw809,![pw810,pw811,pw812,pw813]⟩

private def pw814 := cornerPower qLo qHi (5957/6400:ℚ) (8925337668714,8925337668724) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (5843/6400:ℚ) (8656136652205,8656136652216) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (6643/6400:ℚ) (10608438779792,10608438779799) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (6043/6400:ℚ) (9130425935076,9130425935084) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw593,pw809,![pw814,pw815,pw816,pw817]⟩

private def gap49Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw788.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw788 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101110 : CornerCheck form profiles criticalQ box_11111101110 :=
  cornerCheck_leaf box_11111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt201 pt208 pt207 pt209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_11111101111 : RayRectangle := box_1111110111.half true true

private def pw818 := cornerPower qLo qHi (1893/2000:ℚ) (9165413762043,9165413762051) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (1857/2000:ℚ) (8890691328553,8890691328563) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (2107/2000:ℚ) (10861127126742,10861127126751) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw593,pw0,![pw818,pw819,pw820,pw819]⟩

private def pw821 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap50Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw821.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw821 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101111 : CornerCheck form profiles criticalQ box_11111101111 :=
  cornerCheck_leaf box_11111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt208 pt202 pt209 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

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

private def pw822 := cornerPower qLo qHi (339/400:ℚ) (7693148755948,7693148755965) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (21/25:ℚ) (7585522622191,7585522622208) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (361/400:ℚ) (8499345807479,8499345807491) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (109/100:ℚ) (11463562306046,11463562306060) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw775,pw7,![pw822,pw823,pw824,pw825]⟩

private def pw826 := cornerPower qLo qHi (14063/16000:ℚ) (8150336172032,8150336172046) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (13937/16000:ℚ) (8034898892378,8034898892393) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (14937/16000:ℚ) (8967644965977,8967644965986) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (16937/16000:ℚ) (10943965955406,10943965955416) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw775,pw610,![pw826,pw827,pw828,pw829]⟩

private def gap51Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw609.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw609 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt191 pt211 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw830 := cornerPower qLo qHi (14491/16000:ℚ) (8546973073320,8546973073332) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (14509/16000:ℚ) (8563806138374,8563806138386) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (17509/16000:ℚ) (11535530928352,11535530928366) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw0,pw610,![pw830,pw831,pw831,pw832]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_leaf box_1111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt211 pt212 pt178 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def box_11111110100 : RayRectangle := box_1111111010.half true false

private def box_111111101000 : RayRectangle := box_11111110100.half false false

private def pw833 := cornerPower qLo qHi (13849/16000:ℚ) (7954637018429,7954637018444) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (13651/16000:ℚ) (7775137765744,7775137765761) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (15151/16000:ℚ) (9172129399025,9172129399033) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (16651/16000:ℚ) (10652513333685,10652513333692) (by decide +kernel)

private def pt214 : CornerPoint qLo qHi := ⟨pw766,pw610,![pw833,pw834,pw835,pw836]⟩

private def pw837 := cornerPower qLo qHi (28201/32000:ℚ) (8184809742320,8184809742334) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (27799/32000:ℚ) (8000660029302,8000660029317) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (30799/32000:ℚ) (9411707972946,9411707972952) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (32799/32000:ℚ) (10398625513297,10398625513302) (by decide +kernel)

private def pt215 : CornerPoint qLo qHi := ⟨pw766,pw711,![pw837,pw838,pw839,pw840]⟩

private theorem check_111111101000 : CornerCheck form profiles criticalQ box_111111101000 :=
  cornerCheck_leaf box_111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt191 pt194 pt214 pt215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111101001 : RayRectangle := box_11111110100.half false true

private def pw841 := cornerPower qLo qHi (28629/32000:ℚ) (8382564237612,8382564237625) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (28371/32000:ℚ) (8263148448917,8263148448931) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (30371/32000:ℚ) (9205254408822,9205254408831) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (33371/32000:ℚ) (10687516947375,10687516947383) (by decide +kernel)

private def pt216 : CornerPoint qLo qHi := ⟨pw775,pw711,![pw841,pw842,pw843,pw844]⟩

private theorem check_111111101001 : CornerCheck form profiles criticalQ box_111111101001 :=
  cornerCheck_leaf box_111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt214 pt215 pt212 pt216 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11111110100 : CornerCheck form profiles criticalQ box_11111110100 :=
  cornerCheck_split box_11111110100 false check_111111101000 check_111111101001

private def box_11111110101 : RayRectangle := box_1111111010.half true true

private def box_111111101010 : RayRectangle := box_11111110101.half false false

private def box_1111111010100 : RayRectangle := box_111111101010.half true false

private def pw845 := cornerPower qLo qHi (56049/64000:ℚ) (8103767514704,8103767514718) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (54951/64000:ℚ) (7853595878400,7853595878416) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (62951/64000:ℚ) (9741462978327,9741462978332) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (63951/64000:ℚ) (9987867848513,9987867848516) (by decide +kernel)

private def pt217 : CornerPoint qLo qHi := ⟨pw593,pw752,![pw845,pw846,pw847,pw848]⟩

private def pw849 := cornerPower qLo qHi (11381/12800:ℚ) (8300802534587,8300802534600) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (11219/12800:ℚ) (8114311387375,8114311387389) (by decide +kernel)

private def pw851 := cornerPower qLo qHi (12419/12800:ℚ) (9532350310821,9532350310827) (by decide +kernel)

private def pw852 := cornerPower qLo qHi (13019/12800:ℚ) (10272531002139,10272531002143) (by decide +kernel)

private def pt218 : CornerPoint qLo qHi := ⟨pw766,pw752,![pw849,pw850,pw851,pw852]⟩

private theorem check_1111111010100 : CornerCheck form profiles criticalQ box_1111111010100 :=
  cornerCheck_leaf box_1111111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt194 pt217 pt215 pt218 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111010101 : RayRectangle := box_111111101010.half true true

private def pw853 := cornerPower qLo qHi (897/1000:ℚ) (8417396644399,8417396644412) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (3537/4000:ℚ) (8228553306536,8228553306550) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (489/500:ℚ) (9653558820045,9653558820050) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (4037/4000:ℚ) (10147005169017,10147005169021) (by decide +kernel)

private def pt219 : CornerPoint qLo qHi := ⟨pw766,pw593,![pw853,pw854,pw855,pw856]⟩

private theorem check_1111111010101 : CornerCheck form profiles criticalQ box_1111111010101 :=
  cornerCheck_leaf box_1111111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt217 pt197 pt218 pt219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111101010 : CornerCheck form profiles criticalQ box_111111101010 :=
  cornerCheck_split box_111111101010 true check_1111111010100 check_1111111010101

private def box_111111101011 : RayRectangle := box_11111110101.half false true

private def pw857 := cornerPower qLo qHi (7283/8000:ℚ) (8617191434857,8617191434868) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (7217/8000:ℚ) (8493749059356,8493749059368) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (7717/8000:ℚ) (9445149361531,9445149361537) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (8217/8000:ℚ) (10433319202126,10433319202132) (by decide +kernel)

private def pt220 : CornerPoint qLo qHi := ⟨pw775,pw593,![pw857,pw858,pw859,pw860]⟩

private theorem check_111111101011 : CornerCheck form profiles criticalQ box_111111101011 :=
  cornerCheck_leaf box_111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt215 pt219 pt216 pt220 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111110101 : CornerCheck form profiles criticalQ box_11111110101 :=
  cornerCheck_split box_11111110101 false check_111111101010 check_111111101011

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_split box_1111111010 true check_11111110100 check_11111110101

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def box_11111110110 : RayRectangle := box_1111111011.half true false

private def pw861 := cornerPower qLo qHi (5897/6400:ℚ) (8783273610772,8783273610782) (by decide +kernel)

private def pw862 := cornerPower qLo qHi (5903/6400:ℚ) (8797442138688,8797442138698) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (6903/6400:ℚ) (11274013185379,11274013185391) (by decide +kernel)

private def pt221 : CornerPoint qLo qHi := ⟨pw0,pw711,![pw861,pw862,pw862,pw863]⟩

private theorem check_11111110110 : CornerCheck form profiles criticalQ box_11111110110 :=
  cornerCheck_leaf box_11111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt212 pt216 pt213 pt221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111110111 : RayRectangle := box_1111111011.half true true

private def pw864 := cornerPower qLo qHi (7497/8000:ℚ) (9021944120805,9021944120815) (by decide +kernel)

private def pw865 := cornerPower qLo qHi (7503/8000:ℚ) (9033390931481,9033390931490) (by decide +kernel)

private def pw866 := cornerPower qLo qHi (8503/8000:ℚ) (11014715428661,11014715428671) (by decide +kernel)

private def pt222 : CornerPoint qLo qHi := ⟨pw0,pw593,![pw864,pw865,pw865,pw866]⟩

private theorem check_11111110111 : CornerCheck form profiles criticalQ box_11111110111 :=
  cornerCheck_leaf box_11111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt216 pt220 pt221 pt222 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap48Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_split box_1111111011 true check_11111110110 check_11111110111

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def box_11111111000 : RayRectangle := box_1111111100.half false false

private def box_111111110000 : RayRectangle := box_11111111000.half true false

private def box_1111111100000 : RayRectangle := box_111111110000.half false false

private def pw867 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (2849/3200:ℚ) (8318149250324,8318149250337) (by decide +kernel)

private def pw869 := cornerPower qLo qHi (2801/3200:ℚ) (8097122891443,8097122891457) (by decide +kernel)

private def pw870 := cornerPower qLo qHi (3151/3200:ℚ) (9758391881403,9758391881408) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (3201/3200:ℚ) (10004953460501,10004953460504) (by decide +kernel)

private def pt223 : CornerPoint qLo qHi := ⟨pw867,pw593,![pw868,pw869,pw870,pw871]⟩

private def pw872 := cornerPower qLo qHi (28993/32000:ℚ) (8552115212960,8552115212972) (by decide +kernel)

private def pw873 := cornerPower qLo qHi (28507/32000:ℚ) (8326017496765,8326017496779) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (32007/32000:ℚ) (10003467327288,10003467327291) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (31507/32000:ℚ) (9756919372247,9756919372252) (by decide +kernel)

private def pt224 : CornerPoint qLo qHi := ⟨pw867,pw766,![pw872,pw873,pw874,pw875]⟩

private def gap52Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (57/64:ℚ) pw609.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw609 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100000 : CornerCheck form profiles criticalQ box_1111111100000 :=
  cornerCheck_leaf box_1111111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt197 pt206 pt223 pt224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111100001 : RayRectangle := box_111111110000.half false true

private def box_11111111000010 : RayRectangle := box_1111111100001.half true false

private def pw876 := cornerPower qLo qHi (57483/64000:ℚ) (8434832831330,8434832831343) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (56517/64000:ℚ) (8211275830655,8211275830669) (by decide +kernel)

private def pw878 := cornerPower qLo qHi (63517/64000:ℚ) (9880649166498,9880649166502) (by decide +kernel)

private def pt225 : CornerPoint qLo qHi := ⟨pw867,pw867,![pw876,pw877,pw878,pw878]⟩

private def pw879 := cornerPower qLo qHi (57911/64000:ℚ) (8534589879399,8534589879412) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (57089/64000:ℚ) (8343383628642,8343383628655) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (63089/64000:ℚ) (9775331630406,9775331630410) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (64089/64000:ℚ) (10022049847778,10022049847781) (by decide +kernel)

private def pt226 : CornerPoint qLo qHi := ⟨pw766,pw867,![pw879,pw880,pw881,pw882]⟩

private def pw883 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (57/64:ℚ) (29/32:ℚ) pw883.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw883 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000010 : CornerCheck form profiles criticalQ box_11111111000010 :=
  cornerCheck_leaf box_11111111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt223 pt225 pt219 pt226 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111000011 : RayRectangle := box_1111111100001.half true true

private def pw884 := cornerPower qLo qHi (29207/32000:ℚ) (8652380074245,8652380074256) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (28793/32000:ℚ) (8458800222200,8458800222212) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (31793/32000:ℚ) (9897666892587,9897666892591) (by decide +kernel)

private def pt227 : CornerPoint qLo qHi := ⟨pw766,pw766,![pw884,pw885,pw886,pw886]⟩

private theorem check_11111111000011 : CornerCheck form profiles criticalQ box_11111111000011 :=
  cornerCheck_leaf box_11111111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt225 pt224 pt226 pt227 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111111100001 : CornerCheck form profiles criticalQ box_1111111100001 :=
  cornerCheck_split box_1111111100001 true check_11111111000010 check_11111111000011

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_split box_111111110000 false check_1111111100000 check_1111111100001

private def box_111111110001 : RayRectangle := box_11111111000.half true true

private def box_1111111100010 : RayRectangle := box_111111110001.half false false

private def pw887 := cornerPower qLo qHi (3687/4000:ℚ) (8788467759010,8788467759020) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (7251/8000:ℚ) (8557258493952,8557258493964) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (4063/4000:ℚ) (10250779049872,10250779049877) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (7751/8000:ℚ) (9511190900198,9511190900204) (by decide +kernel)

private def pt228 : CornerPoint qLo qHi := ⟨pw867,pw775,![pw887,pw888,pw889,pw890]⟩

private theorem check_1111111100010 : CornerCheck form profiles criticalQ box_1111111100010 :=
  cornerCheck_leaf box_1111111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt206 pt207 pt224 pt228 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap52Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1111111100011 : RayRectangle := box_111111110001.half false true

private def box_11111111000110 : RayRectangle := box_1111111100011.half true false

private def pw891 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (58489/64000:ℚ) (8669994233851,8669994233863) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (57511/64000:ℚ) (8441345754297,8441345754309) (by decide +kernel)

private def pw894 := cornerPower qLo qHi (64511/64000:ℚ) (10126844552304,10126844552308) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (62511/64000:ℚ) (9633765976654,9633765976660) (by decide +kernel)

private def pt229 : CornerPoint qLo qHi := ⟨pw867,pw891,![pw892,pw893,pw894,pw895]⟩

private def pw896 := cornerPower qLo qHi (58917/64000:ℚ) (8770765090046,8770765090056) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (58083/64000:ℚ) (8574800981818,8574800981829) (by decide +kernel)

private def pw898 := cornerPower qLo qHi (64083/64000:ℚ) (10020562777775,10020562777778) (by decide +kernel)

private def pw899 := cornerPower qLo qHi (63083/64000:ℚ) (9773858178321,9773858178326) (by decide +kernel)

private def pt230 : CornerPoint qLo qHi := ⟨pw766,pw891,![pw896,pw897,pw898,pw899]⟩

private def gap54Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (59/64:ℚ) pw784.cert.values.hi

private theorem gap54 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentGapBound_rational_separated pw784 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000110 : CornerCheck form profiles criticalQ box_11111111000110 :=
  cornerCheck_leaf box_11111111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt224 pt229 pt227 pt230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111000111 : RayRectangle := box_1111111100011.half true true

private def pw900 := cornerPower qLo qHi (2971/3200:ℚ) (8889742813816,8889742813826) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (2929/3200:ℚ) (8691383827659,8691383827671) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (3229/3200:ℚ) (10144017477270,10144017477274) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (3129/3200:ℚ) (9650625600960,9650625600966) (by decide +kernel)

private def pt231 : CornerPoint qLo qHi := ⟨pw766,pw775,![pw900,pw901,pw902,pw903]⟩

private def pw904 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap55Cap : ℚ := cornerSeparatedError qHi (59/64:ℚ) (15/16:ℚ) pw904.cert.values.hi

private theorem gap55 : MomentGapBound criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentGapBound_rational_separated pw904 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111000111 : CornerCheck form profiles criticalQ box_11111111000111 :=
  cornerCheck_leaf box_11111111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt229 pt228 pt230 pt231 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap53Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111111100011 : CornerCheck form profiles criticalQ box_1111111100011 :=
  cornerCheck_split box_1111111100011 true check_11111111000110 check_11111111000111

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_split box_111111110001 false check_1111111100010 check_1111111100011

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 true check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half false true

private def box_111111110010 : RayRectangle := box_11111111001.half true false

private def box_1111111100100 : RayRectangle := box_111111110010.half true false

private def pw905 := cornerPower qLo qHi (58767/64000:ℚ) (8735399290929,8735399290940) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (58233/64000:ℚ) (8609925716899,8609925716911) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (62233/64000:ℚ) (9565949094708,9565949094714) (by decide +kernel)

private def pw908 := cornerPower qLo qHi (65233/64000:ℚ) (10307068989870,10307068989875) (by decide +kernel)

private def pt232 : CornerPoint qLo qHi := ⟨pw775,pw867,![pw905,pw906,pw907,pw908]⟩

private theorem check_1111111100100 : CornerCheck form profiles criticalQ box_1111111100100 :=
  cornerCheck_leaf box_1111111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt219 pt226 pt220 pt232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_1111111100101 : RayRectangle := box_111111110010.half true true

private def box_11111111001010 : RayRectangle := box_1111111100101.half false false

private def pw909 := cornerPower qLo qHi (58339/64000:ℚ) (8634779138896,8634779138907) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (57661/64000:ℚ) (8476267992948,8476267992960) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (62661/64000:ℚ) (9670431213096,9670431213101) (by decide +kernel)

private def pw912 := cornerPower qLo qHi (64661/64000:ℚ) (10164190697110,10164190697114) (by decide +kernel)

private def pt233 : CornerPoint qLo qHi := ⟨pw891,pw867,![pw909,pw910,pw911,pw912]⟩

private def pw913 := cornerPower qLo qHi (29421/32000:ℚ) (8753075598363,8753075598374) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (29079/32000:ℚ) (8592356725166,8592356725177) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (31579/32000:ℚ) (9792282220411,9792282220415) (by decide +kernel)

private def pw916 := cornerPower qLo qHi (32079/32000:ℚ) (10039157005528,10039157005531) (by decide +kernel)

private def pt234 : CornerPoint qLo qHi := ⟨pw891,pw766,![pw913,pw914,pw915,pw916]⟩

private theorem check_11111111001010 : CornerCheck form profiles criticalQ box_11111111001010 :=
  cornerCheck_leaf box_11111111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt226 pt227 pt233 pt234 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private def box_11111111001011 : RayRectangle := box_1111111100101.half false true

private def pw917 := cornerPower qLo qHi (5927/6400:ℚ) (8854200482407,8854200482418) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (5873/6400:ℚ) (8726683837890,8726683837901) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (6273/6400:ℚ) (9687314477822,9687314477827) (by decide +kernel)

private def pw920 := cornerPower qLo qHi (6473/6400:ℚ) (10181386956030,10181386956034) (by decide +kernel)

private def pt235 : CornerPoint qLo qHi := ⟨pw775,pw766,![pw917,pw918,pw919,pw920]⟩

private theorem check_11111111001011 : CornerCheck form profiles criticalQ box_11111111001011 :=
  cornerCheck_leaf box_11111111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt233 pt234 pt232 pt235 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap55Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_1111111100101 : CornerCheck form profiles criticalQ box_1111111100101 :=
  cornerCheck_split box_1111111100101 false check_11111111001010 check_11111111001011

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_split box_111111110010 true check_1111111100100 check_1111111100101

private def box_111111110011 : RayRectangle := box_11111111001.half true true

private def box_1111111100110 : RayRectangle := box_111111110011.half false false

private def box_11111111001100 : RayRectangle := box_1111111100110.half true false

private def pw921 := cornerPower qLo qHi (11869/12800:ℚ) (8871965079234,8871965079245) (by decide +kernel)

private def pw922 := cornerPower qLo qHi (11731/12800:ℚ) (8709027231936,8709027231947) (by decide +kernel)

private def pw923 := cornerPower qLo qHi (12731/12800:ℚ) (9914695424430,9914695424433) (by decide +kernel)

private def pt236 : CornerPoint qLo qHi := ⟨pw891,pw891,![pw921,pw922,pw923,pw923]⟩

private theorem check_11111111001100 : CornerCheck form profiles criticalQ box_11111111001100 :=
  cornerCheck_leaf box_11111111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt227 pt230 pt234 pt236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111001101 : RayRectangle := box_1111111100110.half true true

private def pw924 := cornerPower qLo qHi (7481/8000:ℚ) (8991445490149,8991445490159) (by decide +kernel)

private def pw925 := cornerPower qLo qHi (3697/4000:ℚ) (8826277462187,8826277462197) (by decide +kernel)

private def pw926 := cornerPower qLo qHi (8019/8000:ℚ) (10037668999154,10037668999157) (by decide +kernel)

private def pw927 := cornerPower qLo qHi (3947/4000:ℚ) (9790807825826,9790807825830) (by decide +kernel)

private def pt237 : CornerPoint qLo qHi := ⟨pw891,pw775,![pw924,pw925,pw926,pw927]⟩

private theorem check_11111111001101 : CornerCheck form profiles criticalQ box_11111111001101 :=
  cornerCheck_leaf box_11111111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt230 pt231 pt236 pt237 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_split box_1111111100110 true check_11111111001100 check_11111111001101

private def box_1111111100111 : RayRectangle := box_111111110011.half false true

private def box_11111111001110 : RayRectangle := box_1111111100111.half true false

private def pw928 := cornerPower qLo qHi (59773/64000:ℚ) (8973592914168,8973592914177) (by decide +kernel)

private def pw929 := cornerPower qLo qHi (59227/64000:ℚ) (8844021374980,8844021374990) (by decide +kernel)

private def pw930 := cornerPower qLo qHi (63227/64000:ℚ) (9809243646501,9809243646505) (by decide +kernel)

private def pw931 := cornerPower qLo qHi (64227/64000:ℚ) (10056274928943,10056274928946) (by decide +kernel)

private def pt238 : CornerPoint qLo qHi := ⟨pw775,pw891,![pw928,pw929,pw930,pw931]⟩

private theorem check_11111111001110 : CornerCheck form profiles criticalQ box_11111111001110 :=
  cornerCheck_leaf box_11111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt234 pt236 pt235 pt238 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap55Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111001111 : RayRectangle := box_1111111100111.half true true

private def box_111111110011110 : RayRectangle := box_11111111001111.half false false

private def pw932 := cornerPower qLo qHi (119/128:ℚ) (8908720203670,8908720203680) (by decide +kernel)

private def pw933 := cornerPower qLo qHi (59559/64000:ℚ) (8922725595923,8922725595933) (by decide +kernel)

private def pw934 := cornerPower qLo qHi (58941/64000:ℚ) (8776428510759,8776428510770) (by decide +kernel)

private def pw935 := cornerPower qLo qHi (63441/64000:ℚ) (9861917515970,9861917515974) (by decide +kernel)

private def pw936 := cornerPower qLo qHi (63941/64000:ℚ) (9985392567129,9985392567132) (by decide +kernel)

private def pt239 : CornerPoint qLo qHi := ⟨pw932,pw891,![pw933,pw934,pw935,pw936]⟩

private def pw937 := cornerPower qLo qHi (30031/32000:ℚ) (9042456788413,9042456788423) (by decide +kernel)

private def pw938 := cornerPower qLo qHi (29719/32000:ℚ) (8894011424248,8894011424258) (by decide +kernel)

private def pw939 := cornerPower qLo qHi (31969/32000:ℚ) (9984650026869,9984650026872) (by decide +kernel)

private def pw940 := cornerPower qLo qHi (31719/32000:ℚ) (9861178377876,9861178377880) (by decide +kernel)

private def pt240 : CornerPoint qLo qHi := ⟨pw932,pw775,![pw937,pw938,pw939,pw940]⟩

private def pw941 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap56Cap : ℚ := cornerSeparatedError qHi (59/64:ℚ) (119/128:ℚ) pw904.cert.values.hi

private theorem gap56 : MomentGapBound criticalQ ((59/64:ℚ):ℝ) ((119/128:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentGapBound_rational_separated pw904 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011110 : CornerCheck form profiles criticalQ box_111111110011110 :=
  cornerCheck_leaf box_111111110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt236 pt237 pt239 pt240 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private def box_111111110011111 : RayRectangle := box_11111111001111.half false true

private def pw942 := cornerPower qLo qHi (15069/16000:ℚ) (9093574516098,9093574516107) (by decide +kernel)

private def pw943 := cornerPower qLo qHi (14931/16000:ℚ) (8961936305191,8961936305201) (by decide +kernel)

private def pw944 := cornerPower qLo qHi (15931/16000:ℚ) (9931734757162,9931734757166) (by decide +kernel)

private def pt241 : CornerPoint qLo qHi := ⟨pw775,pw775,![pw942,pw943,pw944,pw944]⟩

private def pw945 := cornerPower (2-qHi) (2-qLo) (128/119:ℚ) (10307215014260,10307215014271) (by decide +kernel)

private def gap57Cap : ℚ := cornerSeparatedError qHi (119/128:ℚ) (15/16:ℚ) pw945.cert.values.hi

private theorem gap57 : MomentGapBound criticalQ ((119/128:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentGapBound_rational_separated pw945 (B:=(119/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110011111 : CornerCheck form profiles criticalQ box_111111110011111 :=
  cornerCheck_leaf box_111111110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt239 pt240 pt238 pt241 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_11111111001111 : CornerCheck form profiles criticalQ box_11111111001111 :=
  cornerCheck_split box_11111111001111 false check_111111110011110 check_111111110011111

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_split box_1111111100111 true check_11111111001110 check_11111111001111

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 false check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 true check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 false check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def box_11111111010 : RayRectangle := box_1111111101.half false false

private def box_111111110100 : RayRectangle := box_11111111010.half true false

private def box_1111111101000 : RayRectangle := box_111111110100.half true false

private def pw946 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw947 := cornerPower qLo qHi (59067/64000:ℚ) (8806183598299,8806183598309) (by decide +kernel)

private def pw948 := cornerPower qLo qHi (57933/64000:ℚ) (8539729268680,8539729268692) (by decide +kernel)

private def pw949 := cornerPower qLo qHi (65933/64000:ℚ) (10482919556702,10482919556708) (by decide +kernel)

private def pw950 := cornerPower qLo qHi (60933/64000:ℚ) (9251174012085,9251174012093) (by decide +kernel)

private def pt242 : CornerPoint qLo qHi := ⟨pw593,pw946,![pw947,pw948,pw949,pw950]⟩

private def pw951 := cornerPower qLo qHi (59923/64000:ℚ) (9009311157944,9009311157954) (by decide +kernel)

private def pw952 := cornerPower qLo qHi (59077/64000:ℚ) (8808546704922,8808546704933) (by decide +kernel)

private def pw953 := cornerPower qLo qHi (65077/64000:ℚ) (10268029202117,10268029202122) (by decide +kernel)

private def pw954 := cornerPower qLo qHi (62077/64000:ℚ) (9527971077999,9527971078005) (by decide +kernel)

private def pt243 : CornerPoint qLo qHi := ⟨pw766,pw946,![pw951,pw952,pw953,pw954]⟩

private def gap58Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw788.cert.values.hi

private theorem gap58 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentGapBound_rational_separated pw788 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101000 : CornerCheck form profiles criticalQ box_1111111101000 :=
  cornerCheck_leaf box_1111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt207 pt242 pt231 pt243 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_1111111101001 : RayRectangle := box_111111110100.half true true

private def pw955 := cornerPower qLo qHi (30213/32000:ℚ) (9129468059679,9129468059688) (by decide +kernel)

private def pw956 := cornerPower qLo qHi (29787/32000:ℚ) (8926287583324,8926287583334) (by decide +kernel)

private def pw957 := cornerPower qLo qHi (32787/32000:ℚ) (10392596182737,10392596182742) (by decide +kernel)

private def pw958 := cornerPower qLo qHi (30787/32000:ℚ) (9405896548866,9405896548872) (by decide +kernel)

private def pt244 : CornerPoint qLo qHi := ⟨pw766,pw809,![pw955,pw956,pw957,pw958]⟩

private def pw959 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap59Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw959.cert.values.hi

private theorem gap59 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentGapBound_rational_separated pw959 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101001 : CornerCheck form profiles criticalQ box_1111111101001 :=
  cornerCheck_leaf box_1111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt242 pt209 pt243 pt244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_111111110100 : CornerCheck form profiles criticalQ box_111111110100 :=
  cornerCheck_split box_111111110100 true check_1111111101000 check_1111111101001

private def box_111111110101 : RayRectangle := box_11111111010.half true true

private def pw960 := cornerPower qLo qHi (7679/8000:ℚ) (9371539406257,9371539406264) (by decide +kernel)

private def pw961 := cornerPower qLo qHi (7571/8000:ℚ) (9163495342077,9163495342085) (by decide +kernel)

private def pw962 := cornerPower qLo qHi (8321/8000:ℚ) (10643388927734,10643388927741) (by decide +kernel)

private def pt245 : CornerPoint qLo qHi := ⟨pw766,pw0,![pw960,pw961,pw962,pw961]⟩

private theorem check_111111110101 : CornerCheck form profiles criticalQ box_111111110101 :=
  cornerCheck_leaf box_111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt209 pt210 pt244 pt245 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap50Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_split box_11111111010 true check_111111110100 check_111111110101

private def box_11111111011 : RayRectangle := box_1111111101.half false true

private def box_111111110110 : RayRectangle := box_11111111011.half true false

private def box_1111111101100 : RayRectangle := box_111111110110.half false false

private def box_11111111011000 : RayRectangle := box_1111111101100.half true false

private def pw963 := cornerPower qLo qHi (60351/64000:ℚ) (9111514764681,9111514764689) (by decide +kernel)

private def pw964 := cornerPower qLo qHi (59649/64000:ℚ) (8944105389296,8944105389306) (by decide +kernel)

private def pw965 := cornerPower qLo qHi (64649/64000:ℚ) (10161201138647,10161201138651) (by decide +kernel)

private def pw966 := cornerPower qLo qHi (62649/64000:ℚ) (9667496102778,9667496102783) (by decide +kernel)

private def pt246 : CornerPoint qLo qHi := ⟨pw891,pw946,![pw963,pw964,pw965,pw966]⟩

private theorem check_11111111011000 : CornerCheck form profiles criticalQ box_11111111011000 :=
  cornerCheck_leaf box_11111111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt231 pt243 pt237 pt246 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_11111111011001 : RayRectangle := box_1111111101100.half true true

private def pw967 := cornerPower qLo qHi (30427/32000:ℚ) (9232170860832,9232170860840) (by decide +kernel)

private def pw968 := cornerPower qLo qHi (30073/32000:ℚ) (9062509010592,9062509010601) (by decide +kernel)

private def pw969 := cornerPower qLo qHi (32573/32000:ℚ) (10285290056667,10285290056671) (by decide +kernel)

private def pw970 := cornerPower qLo qHi (31073/32000:ℚ) (9544762169805,9544762169811) (by decide +kernel)

private def pt247 : CornerPoint qLo qHi := ⟨pw891,pw809,![pw967,pw968,pw969,pw970]⟩

private theorem check_11111111011001 : CornerCheck form profiles criticalQ box_11111111011001 :=
  cornerCheck_leaf box_11111111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt243 pt244 pt246 pt247 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap54Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_1111111101100 : CornerCheck form profiles criticalQ box_1111111101100 :=
  cornerCheck_split box_1111111101100 true check_11111111011000 check_11111111011001

private def box_1111111101101 : RayRectangle := box_111111110110.half false true

private def box_11111111011010 : RayRectangle := box_1111111101101.half true false

private def box_111111110110100 : RayRectangle := box_11111111011010.half false false

private def pw971 := cornerPower qLo qHi (12113/12800:ℚ) (9162775972801,9162775972810) (by decide +kernel)

private def pw972 := cornerPower qLo qHi (11987/12800:ℚ) (9012170879257,9012170879266) (by decide +kernel)

private def pw973 := cornerPower qLo qHi (12887/12800:ℚ) (10107941877708,10107941877712) (by decide +kernel)

private def pw974 := cornerPower qLo qHi (12587/12800:ℚ) (9737538985202,9737538985207) (by decide +kernel)

private def pt248 : CornerPoint qLo qHi := ⟨pw932,pw946,![pw971,pw972,pw973,pw974]⟩

private theorem check_111111110110100 : CornerCheck form profiles criticalQ box_111111110110100 :=
  cornerCheck_leaf box_111111110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt237 pt246 pt240 pt248 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111111110110101 : RayRectangle := box_11111111011010.half false true

private def pw975 := cornerPower qLo qHi (60779/64000:ℚ) (9214143242591,9214143242599) (by decide +kernel)

private def pw976 := cornerPower qLo qHi (60221/64000:ℚ) (9080426629426,9080426629435) (by decide +kernel)

private def pw977 := cornerPower qLo qHi (64221/64000:ℚ) (10054785986614,10054785986618) (by decide +kernel)

private def pw978 := cornerPower qLo qHi (63221/64000:ℚ) (9807768309843,9807768309847) (by decide +kernel)

private def pt249 : CornerPoint qLo qHi := ⟨pw775,pw946,![pw975,pw976,pw977,pw978]⟩

private theorem check_111111110110101 : CornerCheck form profiles criticalQ box_111111110110101 :=
  cornerCheck_leaf box_111111110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt240 pt248 pt241 pt249 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private theorem check_11111111011010 : CornerCheck form profiles criticalQ box_11111111011010 :=
  cornerCheck_split box_11111111011010 false check_111111110110100 check_111111110110101

private def box_11111111011011 : RayRectangle := box_1111111101101.half true true

private def pw979 := cornerPower qLo qHi (30641/32000:ℚ) (9335297072054,9335297072061) (by decide +kernel)

private def pw980 := cornerPower qLo qHi (30359/32000:ℚ) (9199490371989,9199490371998) (by decide +kernel)

private def pw981 := cornerPower qLo qHi (32359/32000:ℚ) (10178395531678,10178395531682) (by decide +kernel)

private def pw982 := cornerPower qLo qHi (31359/32000:ℚ) (9684377477135,9684377477140) (by decide +kernel)

private def pt250 : CornerPoint qLo qHi := ⟨pw775,pw809,![pw979,pw980,pw981,pw982]⟩

private theorem check_11111111011011 : CornerCheck form profiles criticalQ box_11111111011011 :=
  cornerCheck_leaf box_11111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt246 pt247 pt249 pt250 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap55Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_1111111101101 : CornerCheck form profiles criticalQ box_1111111101101 :=
  cornerCheck_split box_1111111101101 true check_11111111011010 check_11111111011011

private theorem check_111111110110 : CornerCheck form profiles criticalQ box_111111110110 :=
  cornerCheck_split box_111111110110 false check_1111111101100 check_1111111101101

private def box_111111110111 : RayRectangle := box_11111111011.half true true

private def box_1111111101110 : RayRectangle := box_111111110111.half true false

private def pw983 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw984 := cornerPower qLo qHi (60929/64000:ℚ) (9250211480624,9250211480632) (by decide +kernel)

private def pw985 := cornerPower qLo qHi (60071/64000:ℚ) (9044604456612,9044604456621) (by decide +kernel)

private def pw986 := cornerPower qLo qHi (66071/64000:ℚ) (10517716668570,10517716668576) (by decide +kernel)

private def pw987 := cornerPower qLo qHi (61071/64000:ℚ) (9284403975356,9284403975364) (by decide +kernel)

private def pt251 : CornerPoint qLo qHi := ⟨pw766,pw983,![pw984,pw985,pw986,pw987]⟩

private def pw988 := cornerPower qLo qHi (12357/12800:ℚ) (9457034006431,9457034006437) (by decide +kernel)

private def pw989 := cornerPower qLo qHi (12243/12800:ℚ) (9319125580127,9319125580135) (by decide +kernel)

private def pw990 := cornerPower qLo qHi (13043/12800:ℚ) (10302561608813,10302561608818) (by decide +kernel)

private def pw991 := cornerPower qLo qHi (12443/12800:ℚ) (9561564170588,9561564170594) (by decide +kernel)

private def pt252 : CornerPoint qLo qHi := ⟨pw775,pw983,![pw988,pw989,pw990,pw991]⟩

private def gap60Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw821.cert.values.hi

private theorem gap60 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentGapBound_rational_separated pw821 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101110 : CornerCheck form profiles criticalQ box_1111111101110 :=
  cornerCheck_leaf box_1111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt244 pt251 pt250 pt252 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap60Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111101111 : RayRectangle := box_111111110111.half true true

private def pw992 := cornerPower qLo qHi (3893/4000:ℚ) (9579352070741,9579352070747) (by decide +kernel)

private def pw993 := cornerPower qLo qHi (3857/4000:ℚ) (9439330323573,9439330323579) (by decide +kernel)

private def pw994 := cornerPower qLo qHi (4107/4000:ℚ) (10427282453758,10427282453764) (by decide +kernel)

private def pt253 : CornerPoint qLo qHi := ⟨pw775,pw0,![pw992,pw993,pw994,pw993]⟩

private def pw995 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap61Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw995.cert.values.hi

private theorem gap61 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentGapBound_rational_separated pw995 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101111 : CornerCheck form profiles criticalQ box_1111111101111 :=
  cornerCheck_leaf box_1111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt251 pt245 pt252 pt253 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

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

private def pw996 := cornerPower qLo qHi (739/800:ℚ) (8818710729617,8818710729628) (by decide +kernel)

private def pw997 := cornerPower qLo qHi (23/25:ℚ) (8762036626848,8762036626859) (by decide +kernel)

private def pw998 := cornerPower qLo qHi (761/800:ℚ) (9238423470345,9238423470353) (by decide +kernel)

private def pw999 := cornerPower qLo qHi (209/200:ℚ) (10722562923768,10722562923776) (by decide +kernel)

private def pt254 : CornerPoint qLo qHi := ⟨pw809,pw593,![pw996,pw997,pw998,pw999]⟩

private def pw1000 := cornerPower qLo qHi (30063/32000:ℚ) (9057733185133,9057733185142) (by decide +kernel)

private def pw1001 := cornerPower qLo qHi (29937/32000:ℚ) (8997637439423,8997637439432) (by decide +kernel)

private def pw1002 := cornerPower qLo qHi (30937/32000:ℚ) (9478634506069,9478634506075) (by decide +kernel)

private def pw1003 := cornerPower qLo qHi (32937/32000:ℚ) (10468055521534,10468055521540) (by decide +kernel)

private def pt255 : CornerPoint qLo qHi := ⟨pw809,pw766,![pw1000,pw1001,pw1002,pw1003]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt220 pt235 pt254 pt255 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap49Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw1004 := cornerPower qLo qHi (30491/32000:ℚ) (9262968021886,9262968021894) (by decide +kernel)

private def pw1005 := cornerPower qLo qHi (30509/32000:ℚ) (9271636542122,9271636542129) (by decide +kernel)

private def pw1006 := cornerPower qLo qHi (33509/32000:ℚ) (10757651226563,10757651226572) (by decide +kernel)

private def pt256 : CornerPoint qLo qHi := ⟨pw0,pw766,![pw1004,pw1005,pw1005,pw1006]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_leaf box_111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt254 pt255 pt222 pt256 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def box_1111111110100 : RayRectangle := box_111111111010.half true false

private def box_11111111101000 : RayRectangle := box_1111111110100.half false false

private def pw1007 := cornerPower qLo qHi (29849/32000:ℚ) (8955753436815,8955753436825) (by decide +kernel)

private def pw1008 := cornerPower qLo qHi (29651/32000:ℚ) (8861778436385,8861778436395) (by decide +kernel)

private def pw1009 := cornerPower qLo qHi (31151/32000:ℚ) (9582764843128,9582764843133) (by decide +kernel)

private def pw1010 := cornerPower qLo qHi (32651/32000:ℚ) (10324354023595,10324354023600) (by decide +kernel)

private def pt257 : CornerPoint qLo qHi := ⟨pw946,pw766,![pw1007,pw1008,pw1009,pw1010]⟩

private def pw1011 := cornerPower qLo qHi (60201/64000:ℚ) (9075647320666,9075647320675) (by decide +kernel)

private def pw1012 := cornerPower qLo qHi (59799/64000:ℚ) (8979780324175,8979780324184) (by decide +kernel)

private def pw1013 := cornerPower qLo qHi (62799/64000:ℚ) (9704208609256,9704208609261) (by decide +kernel)

private def pw1014 := cornerPower qLo qHi (64799/64000:ℚ) (10198593941028,10198593941032) (by decide +kernel)

private def pt258 : CornerPoint qLo qHi := ⟨pw946,pw891,![pw1011,pw1012,pw1013,pw1014]⟩

private theorem check_11111111101000 : CornerCheck form profiles criticalQ box_11111111101000 :=
  cornerCheck_leaf box_11111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt235 pt238 pt257 pt258 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111101001 : RayRectangle := box_1111111110100.half false true

private def pw1015 := cornerPower qLo qHi (60629/64000:ℚ) (9178127037396,9178127037405) (by decide +kernel)

private def pw1016 := cornerPower qLo qHi (60371/64000:ℚ) (9116301034642,9116301034650) (by decide +kernel)

private def pw1017 := cornerPower qLo qHi (62371/64000:ℚ) (9599591489178,9599591489184) (by decide +kernel)

private def pw1018 := cornerPower qLo qHi (65371/64000:ℚ) (10341649744304,10341649744309) (by decide +kernel)

private def pt259 : CornerPoint qLo qHi := ⟨pw809,pw891,![pw1015,pw1016,pw1017,pw1018]⟩

private theorem check_11111111101001 : CornerCheck form profiles criticalQ box_11111111101001 :=
  cornerCheck_leaf box_11111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt257 pt258 pt255 pt259 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_1111111110100 : CornerCheck form profiles criticalQ box_1111111110100 :=
  cornerCheck_split box_1111111110100 false check_11111111101000 check_11111111101001

private def box_1111111110101 : RayRectangle := box_111111111010.half true true

private def box_11111111101010 : RayRectangle := box_1111111110101.half false false

private def box_111111111010100 : RayRectangle := box_11111111101010.half true false

private def pw1019 := cornerPower qLo qHi (120049/128000:ℚ) (9033510197281,9033510197290) (by decide +kernel)

private def pw1020 := cornerPower qLo qHi (118951/128000:ℚ) (8902906791443,8902906791453) (by decide +kernel)

private def pw1021 := cornerPower qLo qHi (126951/128000:ℚ) (9870419073507,9870419073511) (by decide +kernel)

private def pw1022 := cornerPower qLo qHi (127951/128000:ℚ) (9993933244805,9993933244808) (by decide +kernel)

private def pt260 : CornerPoint qLo qHi := ⟨pw775,pw932,![pw1019,pw1020,pw1021,pw1022]⟩

private def pw1023 := cornerPower qLo qHi (24181/25600:ℚ) (9135814675237,9135814675245) (by decide +kernel)

private def pw1024 := cornerPower qLo qHi (24019/25600:ℚ) (9038997052271,9038997052280) (by decide +kernel)

private def pw1025 := cornerPower qLo qHi (25219/25600:ℚ) (9765141930991,9765141930995) (by decide +kernel)

private def pw1026 := cornerPower qLo qHi (25819/25600:ℚ) (10135927442896,10135927442900) (by decide +kernel)

private def pt261 : CornerPoint qLo qHi := ⟨pw946,pw932,![pw1023,pw1024,pw1025,pw1026]⟩

private theorem check_111111111010100 : CornerCheck form profiles criticalQ box_111111111010100 :=
  cornerCheck_leaf box_111111111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt238 pt260 pt258 pt261 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap56Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_111111111010101 : RayRectangle := box_11111111101010.half true true

private def pw1027 := cornerPower qLo qHi (1897/2000:ℚ) (9196128632556,9196128632564) (by decide +kernel)

private def pw1028 := cornerPower qLo qHi (7537/8000:ℚ) (9098357306357,9098357306366) (by decide +kernel)

private def pw1029 := cornerPower qLo qHi (989/1000:ℚ) (9826215903767,9826215903771) (by decide +kernel)

private def pw1030 := cornerPower qLo qHi (8037/8000:ℚ) (10073403613220,10073403613224) (by decide +kernel)

private def pt262 : CornerPoint qLo qHi := ⟨pw946,pw775,![pw1027,pw1028,pw1029,pw1030]⟩

private theorem check_111111111010101 : CornerCheck form profiles criticalQ box_111111111010101 :=
  cornerCheck_leaf box_111111111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt260 pt241 pt261 pt262 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap57Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_11111111101010 : CornerCheck form profiles criticalQ box_11111111101010 :=
  cornerCheck_split box_11111111101010 true check_111111111010100 check_111111111010101

private def box_11111111101011 : RayRectangle := box_1111111110101.half false true

private def pw1031 := cornerPower qLo qHi (15283/16000:ℚ) (9299106593007,9299106593014) (by decide +kernel)

private def pw1032 := cornerPower qLo qHi (15217/16000:ℚ) (9235537456431,9235537456439) (by decide +kernel)

private def pw1033 := cornerPower qLo qHi (15717/16000:ℚ) (9721113602443,9721113602448) (by decide +kernel)

private def pw1034 := cornerPower qLo qHi (16217/16000:ℚ) (10215811647362,10215811647367) (by decide +kernel)

private def pt263 : CornerPoint qLo qHi := ⟨pw809,pw775,![pw1031,pw1032,pw1033,pw1034]⟩

private theorem check_11111111101011 : CornerCheck form profiles criticalQ box_11111111101011 :=
  cornerCheck_leaf box_11111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt258 pt262 pt259 pt263 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111111110101 : CornerCheck form profiles criticalQ box_1111111110101 :=
  cornerCheck_split box_1111111110101 false check_11111111101010 check_11111111101011

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_split box_111111111010 true check_1111111110100 check_1111111110101

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def box_1111111110110 : RayRectangle := box_111111111011.half true false

private def pw1035 := cornerPower qLo qHi (12297/12800:ℚ) (9384357419132,9384357419139) (by decide +kernel)

private def pw1036 := cornerPower qLo qHi (12303/12800:ℚ) (9391615763648,9391615763655) (by decide +kernel)

private def pw1037 := cornerPower qLo qHi (13303/12800:ℚ) (10629961026799,10629961026806) (by decide +kernel)

private def pt264 : CornerPoint qLo qHi := ⟨pw0,pw891,![pw1035,pw1036,pw1036,pw1037]⟩

private theorem check_1111111110110 : CornerCheck form profiles criticalQ box_1111111110110 :=
  cornerCheck_leaf box_1111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt255 pt259 pt256 pt264 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_1111111110111 : RayRectangle := box_111111111011.half true true

private def pw1038 := cornerPower qLo qHi (15497/16000:ℚ) (9506329121480,9506329121487) (by decide +kernel)

private def pw1039 := cornerPower qLo qHi (15503/16000:ℚ) (9512163366031,9512163366037) (by decide +kernel)

private def pw1040 := cornerPower qLo qHi (16503/16000:ℚ) (10502834434432,10502834434439) (by decide +kernel)

private def pt265 : CornerPoint qLo qHi := ⟨pw0,pw775,![pw1038,pw1039,pw1039,pw1040]⟩

private theorem check_1111111110111 : CornerCheck form profiles criticalQ box_1111111110111 :=
  cornerCheck_leaf box_1111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt259 pt263 pt264 pt265 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_split box_111111111011 true check_1111111110110 check_1111111110111

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def box_111111111100 : RayRectangle := box_11111111110.half true false

private def box_1111111111000 : RayRectangle := box_111111111100.half false false

private def box_11111111110000 : RayRectangle := box_1111111111000.half true false

private def box_111111111100000 : RayRectangle := box_11111111110000.half false false

private def pw1041 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw1042 := cornerPower qLo qHi (6049/6400:ℚ) (9144798516213,9144798516222) (by decide +kernel)

private def pw1043 := cornerPower qLo qHi (6001/6400:ℚ) (9030051725034,9030051725043) (by decide +kernel)

private def pw1044 := cornerPower qLo qHi (6351/6400:ℚ) (9878923334433,9878923334437) (by decide +kernel)

private def pw1045 := cornerPower qLo qHi (6401/6400:ℚ) (10002476617080,10002476617083) (by decide +kernel)

private def pt266 : CornerPoint qLo qHi := ⟨pw1041,pw775,![pw1042,pw1043,pw1044,pw1045]⟩

private def pw1046 := cornerPower qLo qHi (60993/64000:ℚ) (9265616418898,9265616418905) (by decide +kernel)

private def pw1047 := cornerPower qLo qHi (60507/64000:ℚ) (9148872264259,9148872264267) (by decide +kernel)

private def pw1048 := cornerPower qLo qHi (64007/64000:ℚ) (10001733608189,10001733608192) (by decide +kernel)

private def pw1049 := cornerPower qLo qHi (63507/64000:ℚ) (9878183726180,9878183726184) (by decide +kernel)

private def pt267 : CornerPoint qLo qHi := ⟨pw1041,pw946,![pw1046,pw1047,pw1048,pw1049]⟩

private def gap62Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (121/128:ℚ) pw788.cert.values.hi

private theorem gap62 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((121/128:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentGapBound_rational_separated pw788 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100000 : CornerCheck form profiles criticalQ box_111111111100000 :=
  cornerCheck_leaf box_111111111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt241 pt249 pt266 pt267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap62Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111111111100001 : RayRectangle := box_11111111110000.half false true

private def box_1111111111000010 : RayRectangle := box_111111111100001.half true false

private def pw1050 := cornerPower qLo qHi (121483/128000:ℚ) (9205134311131,9205134311139) (by decide +kernel)

private def pw1051 := cornerPower qLo qHi (120517/128000:ℚ) (9089390336051,9089390336060) (by decide +kernel)

private def pw1052 := cornerPower qLo qHi (127517/128000:ℚ) (9940258472345,9940258472348) (by decide +kernel)

private def pt268 : CornerPoint qLo qHi := ⟨pw1041,pw1041,![pw1050,pw1051,pw1052,pw1052]⟩

private def pw1053 := cornerPower qLo qHi (121911/128000:ℚ) (9256588940231,9256588940239) (by decide +kernel)

private def pw1054 := cornerPower qLo qHi (121089/128000:ℚ) (9157860840633,9157860840641) (by decide +kernel)

private def pw1055 := cornerPower qLo qHi (127089/128000:ℚ) (9887430298138,9887430298142) (by decide +kernel)

private def pw1056 := cornerPower qLo qHi (128089/128000:ℚ) (10011022683353,10011022683356) (by decide +kernel)

private def pt269 : CornerPoint qLo qHi := ⟨pw946,pw1041,![pw1053,pw1054,pw1055,pw1056]⟩

private def pw1057 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap63Cap : ℚ := cornerSeparatedError qHi (121/128:ℚ) (61/64:ℚ) pw1057.cert.values.hi

private theorem gap63 : MomentGapBound criticalQ ((121/128:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentGapBound_rational_separated pw1057 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000010 : CornerCheck form profiles criticalQ box_1111111111000010 :=
  cornerCheck_leaf box_1111111111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt266 pt268 pt262 pt269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_1111111111000011 : RayRectangle := box_111111111100001.half true true

private def pw1058 := cornerPower qLo qHi (61207/64000:ℚ) (9317195347342,9317195347349) (by decide +kernel)

private def pw1059 := cornerPower qLo qHi (60793/64000:ℚ) (9217507410729,9217507410737) (by decide +kernel)

private def pw1060 := cornerPower qLo qHi (63793/64000:ℚ) (9948784885930,9948784885933) (by decide +kernel)

private def pt270 : CornerPoint qLo qHi := ⟨pw946,pw946,![pw1058,pw1059,pw1060,pw1060]⟩

private theorem check_1111111111000011 : CornerCheck form profiles criticalQ box_1111111111000011 :=
  cornerCheck_leaf box_1111111111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt268 pt267 pt269 pt270 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111111111100001 : CornerCheck form profiles criticalQ box_111111111100001 :=
  cornerCheck_split box_111111111100001 true check_1111111111000010 check_1111111111000011

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_split box_11111111110000 false check_111111111100000 check_111111111100001

private def box_11111111110001 : RayRectangle := box_1111111111000.half true true

private def box_111111111100010 : RayRectangle := box_11111111110001.half false false

private def pw1061 := cornerPower qLo qHi (7687/8000:ℚ) (9387018571635,9387018571642) (by decide +kernel)

private def pw1062 := cornerPower qLo qHi (15251/16000:ℚ) (9268265095322,9268265095330) (by decide +kernel)

private def pw1063 := cornerPower qLo qHi (8063/8000:ℚ) (10125102971547,10125102971551) (by decide +kernel)

private def pw1064 := cornerPower qLo qHi (15751/16000:ℚ) (9754465372576,9754465372580) (by decide +kernel)

private def pt271 : CornerPoint qLo qHi := ⟨pw1041,pw809,![pw1061,pw1062,pw1063,pw1064]⟩

private theorem check_111111111100010 : CornerCheck form profiles criticalQ box_111111111100010 :=
  cornerCheck_leaf box_111111111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt249 pt250 pt267 pt271 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap62Cap) (ey:=gap59Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private def box_111111111100011 : RayRectangle := box_11111111110001.half false true

private def box_1111111111000110 : RayRectangle := box_111111111100011.half true false

private def pw1065 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw1066 := cornerPower qLo qHi (122489/128000:ℚ) (9326244588813,9326244588820) (by decide +kernel)

private def pw1067 := cornerPower qLo qHi (121511/128000:ℚ) (9208497265072,9208497265080) (by decide +kernel)

private def pw1068 := cornerPower qLo qHi (128511/128000:ℚ) (10063348516125,10063348516128) (by decide +kernel)

private def pw1069 := cornerPower qLo qHi (126511/128000:ℚ) (9816252614009,9816252614013) (by decide +kernel)

private def pt272 : CornerPoint qLo qHi := ⟨pw1041,pw1065,![pw1066,pw1067,pw1068,pw1069]⟩

private def pw1070 := cornerPower qLo qHi (122917/128000:ℚ) (9377947604431,9377947604438) (by decide +kernel)

private def pw1071 := cornerPower qLo qHi (122083/128000:ℚ) (9277296773688,9277296773696) (by decide +kernel)

private def pw1072 := cornerPower qLo qHi (128083/128000:ℚ) (10010279440225,10010279440228) (by decide +kernel)

private def pw1073 := cornerPower qLo qHi (127083/128000:ℚ) (9886690454886,9886690454889) (by decide +kernel)

private def pt273 : CornerPoint qLo qHi := ⟨pw946,pw1065,![pw1070,pw1071,pw1072,pw1073]⟩

private def gap64Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (123/128:ℚ) pw959.cert.values.hi

private theorem gap64 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentGapBound_rational_separated pw959 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000110 : CornerCheck form profiles criticalQ box_1111111111000110 :=
  cornerCheck_leaf box_1111111111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt267 pt272 pt270 pt273 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111000111 : RayRectangle := box_111111111100011.half true true

private def pw1074 := cornerPower qLo qHi (6171/6400:ℚ) (9438845463488,9438845463494) (by decide +kernel)

private def pw1075 := cornerPower qLo qHi (6129/6400:ℚ) (9337228687957,9337228687964) (by decide +kernel)

private def pw1076 := cornerPower qLo qHi (6429/6400:ℚ) (10071913735355,10071913735359) (by decide +kernel)

private def pw1077 := cornerPower qLo qHi (6329/6400:ℚ) (9824739625462,9824739625466) (by decide +kernel)

private def pt274 : CornerPoint qLo qHi := ⟨pw946,pw809,![pw1074,pw1075,pw1076,pw1077]⟩

private def pw1078 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap65Cap : ℚ := cornerSeparatedError qHi (123/128:ℚ) (31/32:ℚ) pw1078.cert.values.hi

private theorem gap65 : MomentGapBound criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentGapBound_rational_separated pw1078 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111000111 : CornerCheck form profiles criticalQ box_1111111111000111 :=
  cornerCheck_leaf box_1111111111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt272 pt271 pt273 pt274 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap63Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_111111111100011 : CornerCheck form profiles criticalQ box_111111111100011 :=
  cornerCheck_split box_111111111100011 true check_1111111111000110 check_1111111111000111

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_split box_11111111110001 false check_111111111100010 check_111111111100011

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 true check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half false true

private def box_11111111110010 : RayRectangle := box_1111111111001.half true false

private def box_111111111100100 : RayRectangle := box_11111111110010.half true false

private def pw1079 := cornerPower qLo qHi (122767/128000:ℚ) (9359815382084,9359815382091) (by decide +kernel)

private def pw1080 := cornerPower qLo qHi (122233/128000:ℚ) (9295369868311,9295369868319) (by decide +kernel)

private def pw1081 := cornerPower qLo qHi (126233/128000:ℚ) (9782086001272,9782086001277) (by decide +kernel)

private def pw1082 := cornerPower qLo qHi (129233/128000:ℚ) (10153106047861,10153106047865) (by decide +kernel)

private def pt275 : CornerPoint qLo qHi := ⟨pw809,pw1041,![pw1079,pw1080,pw1081,pw1082]⟩

private theorem check_111111111100100 : CornerCheck form profiles criticalQ box_111111111100100 :=
  cornerCheck_leaf box_111111111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt262 pt269 pt263 pt275 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap62Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_111111111100101 : RayRectangle := box_11111111110010.half true true

private def box_1111111111001010 : RayRectangle := box_111111111100101.half false false

private def pw1083 := cornerPower qLo qHi (122339/128000:ℚ) (9308149348465,9308149348472) (by decide +kernel)

private def pw1084 := cornerPower qLo qHi (121661/128000:ℚ) (9226520808126,9226520808134) (by decide +kernel)

private def pw1085 := cornerPower qLo qHi (126661/128000:ℚ) (9834706092558,9834706092562) (by decide +kernel)

private def pw1086 := cornerPower qLo qHi (128661/128000:ℚ) (10081971989184,10081971989187) (by decide +kernel)

private def pt276 : CornerPoint qLo qHi := ⟨pw1065,pw1041,![pw1083,pw1084,pw1085,pw1086]⟩

private def pw1087 := cornerPower qLo qHi (61421/64000:ℚ) (9368879874307,9368879874315) (by decide +kernel)

private def pw1088 := cornerPower qLo qHi (61079/64000:ℚ) (9286331698293,9286331698301) (by decide +kernel)

private def pw1089 := cornerPower qLo qHi (63579/64000:ℚ) (9895939964014,9895939964018) (by decide +kernel)

private def pw1090 := cornerPower qLo qHi (64079/64000:ℚ) (10019571443020,10019571443023) (by decide +kernel)

private def pt277 : CornerPoint qLo qHi := ⟨pw1065,pw946,![pw1087,pw1088,pw1089,pw1090]⟩

private theorem check_1111111111001010 : CornerCheck form profiles criticalQ box_1111111111001010 :=
  cornerCheck_leaf box_1111111111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt269 pt270 pt276 pt277 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap64Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_1111111111001011 : RayRectangle := box_111111111100101.half false true

private def pw1091 := cornerPower qLo qHi (12327/12800:ℚ) (9420669846938,9420669846944) (by decide +kernel)

private def pw1092 := cornerPower qLo qHi (12273/12800:ℚ) (9355344758870,9355344758877) (by decide +kernel)

private def pw1093 := cornerPower qLo qHi (12673/12800:ℚ) (9843198987306,9843198987310) (by decide +kernel)

private def pw1094 := cornerPower qLo qHi (12873/12800:ℚ) (10090543053566,10090543053570) (by decide +kernel)

private def pt278 : CornerPoint qLo qHi := ⟨pw809,pw946,![pw1091,pw1092,pw1093,pw1094]⟩

private theorem check_1111111111001011 : CornerCheck form profiles criticalQ box_1111111111001011 :=
  cornerCheck_leaf box_1111111111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt276 pt277 pt275 pt278 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap65Cap) (ey:=gap63Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private theorem check_111111111100101 : CornerCheck form profiles criticalQ box_111111111100101 :=
  cornerCheck_split box_111111111100101 false check_1111111111001010 check_1111111111001011

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_split box_11111111110010 true check_111111111100100 check_111111111100101

private def box_11111111110011 : RayRectangle := box_1111111111001.half true true

private def box_111111111100110 : RayRectangle := box_11111111110011.half false false

private def box_1111111111001100 : RayRectangle := box_111111111100110.half true false

private def pw1095 := cornerPower qLo qHi (24669/25600:ℚ) (9429756039006,9429756039013) (by decide +kernel)

private def pw1096 := cornerPower qLo qHi (24531/25600:ℚ) (9346285103439,9346285103447) (by decide +kernel)

private def pw1097 := cornerPower qLo qHi (25531/25600:ℚ) (9957313997311,9957313997315) (by decide +kernel)

private def pt279 : CornerPoint qLo qHi := ⟨pw1065,pw1065,![pw1095,pw1096,pw1097,pw1097]⟩

private theorem check_1111111111001100 : CornerCheck form profiles criticalQ box_1111111111001100 :=
  cornerCheck_leaf box_1111111111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt270 pt273 pt277 pt279 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap64Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111001101 : RayRectangle := box_111111111100110.half true true

private def pw1098 := cornerPower qLo qHi (15481/16000:ℚ) (9490777595768,9490777595774) (by decide +kernel)

private def pw1099 := cornerPower qLo qHi (7697/8000:ℚ) (9406380783606,9406380783612) (by decide +kernel)

private def pw1100 := cornerPower qLo qHi (16019/16000:ℚ) (10018827965708,10018827965711) (by decide +kernel)

private def pw1101 := cornerPower qLo qHi (7947/8000:ℚ) (9895199885814,9895199885818) (by decide +kernel)

private def pt280 : CornerPoint qLo qHi := ⟨pw1065,pw809,![pw1098,pw1099,pw1100,pw1101]⟩

private theorem check_1111111111001101 : CornerCheck form profiles criticalQ box_1111111111001101 :=
  cornerCheck_leaf box_1111111111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt273 pt274 pt279 pt280 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap64Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_split box_111111111100110 true check_1111111111001100 check_1111111111001101

private def box_111111111100111 : RayRectangle := box_11111111110011.half false true

private def box_1111111111001110 : RayRectangle := box_111111111100111.half true false

private def pw1102 := cornerPower qLo qHi (123773/128000:ℚ) (9481669740562,9481669740568) (by decide +kernel)

private def pw1103 := cornerPower qLo qHi (123227/128000:ℚ) (9415461888358,9415461888365) (by decide +kernel)

private def pw1104 := cornerPower qLo qHi (127227/128000:ℚ) (9904452331452,9904452331455) (by decide +kernel)

private def pw1105 := cornerPower qLo qHi (128227/128000:ℚ) (10028122895479,10028122895482) (by decide +kernel)

private def pt281 : CornerPoint qLo qHi := ⟨pw809,pw1065,![pw1102,pw1103,pw1104,pw1105]⟩

private theorem check_1111111111001110 : CornerCheck form profiles criticalQ box_1111111111001110 :=
  cornerCheck_leaf box_1111111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt277 pt279 pt278 pt281 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap65Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111001111 : RayRectangle := box_111111111100111.half true true

private def box_11111111110011110 : RayRectangle := box_1111111111001111.half false false

private def pw1106 := cornerPower qLo qHi (247/256:ℚ) (9448544411521,9448544411527) (by decide +kernel)

private def pw1107 := cornerPower qLo qHi (123559/128000:ℚ) (9455699740881,9455699740887) (by decide +kernel)

private def pw1108 := cornerPower qLo qHi (122941/128000:ℚ) (9380849961781,9380849961788) (by decide +kernel)

private def pw1109 := cornerPower qLo qHi (127441/128000:ℚ) (9930870183219,9930870183222) (by decide +kernel)

private def pw1110 := cornerPower qLo qHi (127941/128000:ℚ) (9992695298455,9992695298458) (by decide +kernel)

private def pt282 : CornerPoint qLo qHi := ⟨pw1106,pw1065,![pw1107,pw1108,pw1109,pw1110]⟩

private def pw1111 := cornerPower qLo qHi (62031/64000:ℚ) (9516783079820,9516783079826) (by decide +kernel)

private def pw1112 := cornerPower qLo qHi (61719/64000:ℚ) (9441027406256,9441027406262) (by decide +kernel)

private def pw1113 := cornerPower qLo qHi (63969/64000:ℚ) (9992323925587,9992323925590) (by decide +kernel)

private def pw1114 := cornerPower qLo qHi (63719/64000:ℚ) (9930499660032,9930499660036) (by decide +kernel)

private def pt283 : CornerPoint qLo qHi := ⟨pw1106,pw809,![pw1111,pw1112,pw1113,pw1114]⟩

private def pw1115 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap66Cap : ℚ := cornerSeparatedError qHi (123/128:ℚ) (247/256:ℚ) pw1078.cert.values.hi

private theorem gap66 : MomentGapBound criticalQ ((123/128:ℚ):ℝ) ((247/256:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentGapBound_rational_separated pw1078 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011110 : CornerCheck form profiles criticalQ box_11111111110011110 :=
  cornerCheck_leaf box_11111111110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt279 pt280 pt282 pt283 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap66Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private def box_11111111110011111 : RayRectangle := box_1111111111001111.half false true

private def pw1116 := cornerPower qLo qHi (31069/32000:ℚ) (9542814817375,9542814817381) (by decide +kernel)

private def pw1117 := cornerPower qLo qHi (30931/32000:ℚ) (9475721018393,9475721018399) (by decide +kernel)

private def pw1118 := cornerPower qLo qHi (31931/32000:ℚ) (9965845805884,9965845805887) (by decide +kernel)

private def pt284 : CornerPoint qLo qHi := ⟨pw809,pw809,![pw1116,pw1117,pw1118,pw1118]⟩

private def pw1119 := cornerPower (2-qHi) (2-qLo) (256/247:ℚ) (10149646880844,10149646880851) (by decide +kernel)

private def gap67Cap : ℚ := cornerSeparatedError qHi (247/256:ℚ) (31/32:ℚ) pw1119.cert.values.hi

private theorem gap67 : MomentGapBound criticalQ ((247/256:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentGapBound_rational_separated pw1119 (B:=(247/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110011111 : CornerCheck form profiles criticalQ box_11111111110011111 :=
  cornerCheck_leaf box_11111111110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt282 pt283 pt281 pt284 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap67Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_1111111111001111 : CornerCheck form profiles criticalQ box_1111111111001111 :=
  cornerCheck_split box_1111111111001111 false check_11111111110011110 check_11111111110011111

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_split box_111111111100111 true check_1111111111001110 check_1111111111001111

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 false check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 true check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 false check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half true true

private def box_1111111111010 : RayRectangle := box_111111111101.half false false

private def box_11111111110100 : RayRectangle := box_1111111111010.half true false

private def box_111111111101000 : RayRectangle := box_11111111110100.half true false

private def pw1120 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw1121 := cornerPower qLo qHi (123067/128000:ℚ) (9396092775100,9396092775107) (by decide +kernel)

private def pw1122 := cornerPower qLo qHi (121933/128000:ℚ) (9259236664025,9259236664033) (by decide +kernel)

private def pw1123 := cornerPower qLo qHi (129933/128000:ℚ) (10240409114451,10240409114455) (by decide +kernel)

private def pw1124 := cornerPower qLo qHi (124933/128000:ℚ) (9622898512772,9622898512777) (by decide +kernel)

private def pt285 : CornerPoint qLo qHi := ⟨pw775,pw1120,![pw1121,pw1122,pw1123,pw1124]⟩

private def pw1125 := cornerPower qLo qHi (123923/128000:ℚ) (9499888677931,9499888677938) (by decide +kernel)

private def pw1126 := cornerPower qLo qHi (123077/128000:ℚ) (9397302913369,9397302913375) (by decide +kernel)

private def pw1127 := cornerPower qLo qHi (129077/128000:ℚ) (10133687546887,10133687546891) (by decide +kernel)

private def pw1128 := cornerPower qLo qHi (126077/128000:ℚ) (9762932634222,9762932634227) (by decide +kernel)

private def pt286 : CornerPoint qLo qHi := ⟨pw946,pw1120,![pw1125,pw1126,pw1127,pw1128]⟩

private def gap68Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (125/128:ℚ) pw821.cert.values.hi

private theorem gap68 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentGapBound_rational_separated pw821 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101000 : CornerCheck form profiles criticalQ box_111111111101000 :=
  cornerCheck_leaf box_111111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt250 pt285 pt274 pt286 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_111111111101001 : RayRectangle := box_11111111110100.half true true

private def pw1129 := cornerPower qLo qHi (62213/64000:ℚ) (9561077002601,9561077002607) (by decide +kernel)

private def pw1130 := cornerPower qLo qHi (61787/64000:ℚ) (9457519211130,9457519211137) (by decide +kernel)

private def pw1131 := cornerPower qLo qHi (64787/64000:ℚ) (10195600651612,10195600651616) (by decide +kernel)

private def pw1132 := cornerPower qLo qHi (62787/64000:ℚ) (9701269719063,9701269719068) (by decide +kernel)

private def pt287 : CornerPoint qLo qHi := ⟨pw946,pw983,![pw1129,pw1130,pw1131,pw1132]⟩

private def pw1133 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap69Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (63/64:ℚ) pw1133.cert.values.hi

private theorem gap69 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentGapBound_rational_separated pw1133 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101001 : CornerCheck form profiles criticalQ box_111111111101001 :=
  cornerCheck_leaf box_111111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt285 pt252 pt286 pt287 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap69Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private theorem check_11111111110100 : CornerCheck form profiles criticalQ box_11111111110100 :=
  cornerCheck_split box_11111111110100 true check_111111111101000 check_111111111101001

private def box_11111111110101 : RayRectangle := box_1111111111010.half true true

private def pw1134 := cornerPower qLo qHi (15679/16000:ℚ) (9683888008976,9683888008981) (by decide +kernel)

private def pw1135 := cornerPower qLo qHi (15571/16000:ℚ) (9578377075323,9578377075329) (by decide +kernel)

private def pw1136 := cornerPower qLo qHi (16321/16000:ℚ) (10319843853859,10319843853864) (by decide +kernel)

private def pt288 : CornerPoint qLo qHi := ⟨pw946,pw0,![pw1134,pw1135,pw1136,pw1135]⟩

private theorem check_11111111110101 : CornerCheck form profiles criticalQ box_11111111110101 :=
  cornerCheck_leaf box_11111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt252 pt253 pt287 pt288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap58Cap) (ey:=gap61Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_split box_1111111111010 true check_11111111110100 check_11111111110101

private def box_1111111111011 : RayRectangle := box_111111111101.half false true

private def box_11111111110110 : RayRectangle := box_1111111111011.half true false

private def box_111111111101100 : RayRectangle := box_11111111110110.half false false

private def box_1111111111011000 : RayRectangle := box_111111111101100.half true false

private def pw1137 := cornerPower qLo qHi (124351/128000:ℚ) (9551944299220,9551944299226) (by decide +kernel)

private def pw1138 := cornerPower qLo qHi (123649/128000:ℚ) (9466618500205,9466618500212) (by decide +kernel)

private def pw1139 := cornerPower qLo qHi (128649/128000:ℚ) (10080481643707,10080481643710) (by decide +kernel)

private def pw1140 := cornerPower qLo qHi (126649/128000:ℚ) (9833229343590,9833229343594) (by decide +kernel)

private def pt289 : CornerPoint qLo qHi := ⟨pw1065,pw1120,![pw1137,pw1138,pw1139,pw1140]⟩

private theorem check_1111111111011000 : CornerCheck form profiles criticalQ box_1111111111011000 :=
  cornerCheck_leaf box_1111111111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt274 pt286 pt280 pt289 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap64Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_1111111111011001 : RayRectangle := box_111111111101100.half true true

private def pw1141 := cornerPower qLo qHi (62427/64000:ℚ) (9613255905398,9613255905404) (by decide +kernel)

private def pw1142 := cornerPower qLo qHi (62073/64000:ℚ) (9526998016011,9526998016017) (by decide +kernel)

private def pw1143 := cornerPower qLo qHi (64573/64000:ℚ) (10142274807046,10142274807050) (by decide +kernel)

private def pw1144 := cornerPower qLo qHi (63073/64000:ℚ) (9771402607020,9771402607024) (by decide +kernel)

private def pt290 : CornerPoint qLo qHi := ⟨pw1065,pw983,![pw1141,pw1142,pw1143,pw1144]⟩

private theorem check_1111111111011001 : CornerCheck form profiles criticalQ box_1111111111011001 :=
  cornerCheck_leaf box_1111111111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt286 pt287 pt289 pt290 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap64Cap) (ey:=gap69Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private theorem check_111111111101100 : CornerCheck form profiles criticalQ box_111111111101100 :=
  cornerCheck_split box_111111111101100 true check_1111111111011000 check_1111111111011001

private def box_111111111101101 : RayRectangle := box_11111111110110.half false true

private def box_1111111111011010 : RayRectangle := box_111111111101101.half true false

private def box_11111111110110100 : RayRectangle := box_1111111111011010.half false false

private def pw1145 := cornerPower qLo qHi (24913/25600:ℚ) (9578011461485,9578011461491) (by decide +kernel)

private def pw1146 := cornerPower qLo qHi (24787/25600:ℚ) (9501346750485,9501346750491) (by decide +kernel)

private def pw1147 := cornerPower qLo qHi (25687/25600:ℚ) (10053917474500,10053917474503) (by decide +kernel)

private def pw1148 := cornerPower qLo qHi (25387/25600:ℚ) (9868447457068,9868447457072) (by decide +kernel)

private def pt291 : CornerPoint qLo qHi := ⟨pw1106,pw1120,![pw1145,pw1146,pw1147,pw1148]⟩

private theorem check_11111111110110100 : CornerCheck form profiles criticalQ box_11111111110110100 :=
  cornerCheck_leaf box_11111111110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt280 pt289 pt283 pt291 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap66Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_11111111110110101 : RayRectangle := box_1111111111011010.half false true

private def pw1149 := cornerPower qLo qHi (124779/128000:ℚ) (9604104833200,9604104833206) (by decide +kernel)

private def pw1150 := cornerPower qLo qHi (124221/128000:ℚ) (9536121911952,9536121911958) (by decide +kernel)

private def pw1151 := cornerPower qLo qHi (128221/128000:ℚ) (10027379184035,10027379184039) (by decide +kernel)

private def pw1152 := cornerPower qLo qHi (127221/128000:ℚ) (9903712018357,9903712018361) (by decide +kernel)

private def pt292 : CornerPoint qLo qHi := ⟨pw809,pw1120,![pw1149,pw1150,pw1151,pw1152]⟩

private theorem check_11111111110110101 : CornerCheck form profiles criticalQ box_11111111110110101 :=
  cornerCheck_leaf box_11111111110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt283 pt291 pt284 pt292 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap67Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_1111111111011010 : CornerCheck form profiles criticalQ box_1111111111011010 :=
  cornerCheck_split box_1111111111011010 false check_11111111110110100 check_11111111110110101

private def box_1111111111011011 : RayRectangle := box_111111111101101.half true true

private def pw1153 := cornerPower qLo qHi (62641/64000:ℚ) (9665539545258,9665539545263) (by decide +kernel)

private def pw1154 := cornerPower qLo qHi (62359/64000:ℚ) (9596664333354,9596664333360) (by decide +kernel)

private def pw1155 := cornerPower qLo qHi (64359/64000:ℚ) (10089052240581,10089052240584) (by decide +kernel)

private def pw1156 := cornerPower qLo qHi (63359/64000:ℚ) (9841721767781,9841721767785) (by decide +kernel)

private def pt293 : CornerPoint qLo qHi := ⟨pw809,pw983,![pw1153,pw1154,pw1155,pw1156]⟩

private theorem check_1111111111011011 : CornerCheck form profiles criticalQ box_1111111111011011 :=
  cornerCheck_leaf box_1111111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt289 pt290 pt292 pt293 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap65Cap) (ey:=gap69Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private theorem check_111111111101101 : CornerCheck form profiles criticalQ box_111111111101101 :=
  cornerCheck_split box_111111111101101 true check_1111111111011010 check_1111111111011011

private theorem check_11111111110110 : CornerCheck form profiles criticalQ box_11111111110110 :=
  cornerCheck_split box_11111111110110 false check_111111111101100 check_111111111101101

private def box_11111111110111 : RayRectangle := box_1111111111011.half true true

private def box_111111111101110 : RayRectangle := box_11111111110111.half true false

private def pw1157 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw1158 := cornerPower qLo qHi (124929/128000:ℚ) (9622410193738,9622410193743) (by decide +kernel)

private def pw1159 := cornerPower qLo qHi (124071/128000:ℚ) (9517877343810,9517877343816) (by decide +kernel)

private def pw1160 := cornerPower qLo qHi (130071/128000:ℚ) (10257652827534,10257652827539) (by decide +kernel)

private def pw1161 := cornerPower qLo qHi (125071/128000:ℚ) (9639751119229,9639751119234) (by decide +kernel)

private def pt294 : CornerPoint qLo qHi := ⟨pw946,pw1157,![pw1158,pw1159,pw1160,pw1161]⟩

private def pw1162 := cornerPower qLo qHi (25157/25600:ℚ) (9727118712149,9727118712154) (by decide +kernel)

private def pw1163 := cornerPower qLo qHi (25043/25600:ℚ) (9657348048249,9657348048255) (by decide +kernel)

private def pw1164 := cornerPower qLo qHi (25843/25600:ℚ) (10150864751428,10150864751432) (by decide +kernel)

private def pw1165 := cornerPower qLo qHi (25243/25600:ℚ) (9779875290353,9779875290358) (by decide +kernel)

private def pt295 : CornerPoint qLo qHi := ⟨pw809,pw1157,![pw1162,pw1163,pw1164,pw1165]⟩

private def gap70Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw995.cert.values.hi

private theorem gap70 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentGapBound_rational_separated pw995 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101110 : CornerCheck form profiles criticalQ box_111111111101110 :=
  cornerCheck_leaf box_111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt287 pt294 pt293 pt295 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap70Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private def box_111111111101111 : RayRectangle := box_11111111110111.half true true

private def pw1166 := cornerPower qLo qHi (7893/8000:ℚ) (9788842093842,9788842093846) (by decide +kernel)

private def pw1167 := cornerPower qLo qHi (7857/8000:ℚ) (9718172823605,9718172823610) (by decide +kernel)

private def pw1168 := cornerPower qLo qHi (8107/8000:ℚ) (10212816493706,10212816493711) (by decide +kernel)

private def pt296 : CornerPoint qLo qHi := ⟨pw809,pw0,![pw1166,pw1167,pw1168,pw1167]⟩

private def pw1169 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap71Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw1169.cert.values.hi

private theorem gap71 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentGapBound_rational_separated pw1169 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101111 : CornerCheck form profiles criticalQ box_111111111101111 :=
  cornerCheck_leaf box_111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt294 pt288 pt295 pt296 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap59Cap) (ey:=gap71Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel)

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

private def pw1170 := cornerPower qLo qHi (1539/1600:ℚ) (9402507163306,9402507163313) (by decide +kernel)

private def pw1171 := cornerPower qLo qHi (24/25:ℚ) (9373473786289,9373473786296) (by decide +kernel)

private def pw1172 := cornerPower qLo qHi (1561/1600:ℚ) (9616429027853,9616429027859) (by decide +kernel)

private def pw1173 := cornerPower qLo qHi (409/400:ℚ) (10358956147313,10358956147319) (by decide +kernel)

private def pt297 : CornerPoint qLo qHi := ⟨pw983,pw775,![pw1170,pw1171,pw1172,pw1173]⟩

private def pw1174 := cornerPower qLo qHi (62063/64000:ℚ) (9524565521514,9524565521520) (by decide +kernel)

private def pw1175 := cornerPower qLo qHi (61937/64000:ℚ) (9493935738857,9493935738863) (by decide +kernel)

private def pw1176 := cornerPower qLo qHi (62937/64000:ℚ) (9738029452433,9738029452438) (by decide +kernel)

private def pw1177 := cornerPower qLo qHi (64937/64000:ℚ) (10233040070298,10233040070303) (by decide +kernel)

private def pt298 : CornerPoint qLo qHi := ⟨pw983,pw946,![pw1174,pw1175,pw1176,pw1177]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt263 pt278 pt297 pt298 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap60Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw1178 := cornerPower qLo qHi (62491/64000:ℚ) (9628881163133,9628881163139) (by decide +kernel)

private def pw1179 := cornerPower qLo qHi (62509/64000:ℚ) (9633277454157,9633277454162) (by decide +kernel)

private def pw1180 := cornerPower qLo qHi (65509/64000:ℚ) (10376273227947,10376273227953) (by decide +kernel)

private def pt299 : CornerPoint qLo qHi := ⟨pw0,pw946,![pw1178,pw1179,pw1179,pw1180]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_leaf box_11111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt297 pt298 pt265 pt299 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap58Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def box_111111111110100 : RayRectangle := box_11111111111010.half true false

private def box_1111111111101000 : RayRectangle := box_111111111110100.half false false

private def pw1181 := cornerPower qLo qHi (61849/64000:ℚ) (9472565113126,9472565113133) (by decide +kernel)

private def pw1182 := cornerPower qLo qHi (61651/64000:ℚ) (9424546226808,9424546226814) (by decide +kernel)

private def pw1183 := cornerPower qLo qHi (63151/64000:ℚ) (9790562101361,9790562101366) (by decide +kernel)

private def pw1184 := cornerPower qLo qHi (64651/64000:ℚ) (10161699375851,10161699375855) (by decide +kernel)

private def pt300 : CornerPoint qLo qHi := ⟨pw1120,pw946,![pw1181,pw1182,pw1183,pw1184]⟩

private def pw1185 := cornerPower qLo qHi (124201/128000:ℚ) (9533688557870,9533688557876) (by decide +kernel)

private def pw1186 := cornerPower qLo qHi (123799/128000:ℚ) (9484826764881,9484826764887) (by decide +kernel)

private def pw1187 := cornerPower qLo qHi (126799/128000:ℚ) (9851694587398,9851694587402) (by decide +kernel)

private def pw1188 := cornerPower qLo qHi (128799/128000:ℚ) (10099116805768,10099116805772) (by decide +kernel)

private def pt301 : CornerPoint qLo qHi := ⟨pw1120,pw1065,![pw1185,pw1186,pw1187,pw1188]⟩

private theorem check_1111111111101000 : CornerCheck form profiles criticalQ box_1111111111101000 :=
  cornerCheck_leaf box_1111111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt278 pt281 pt300 pt301 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap68Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111101001 : RayRectangle := box_111111111110100.half false true

private def pw1189 := cornerPower qLo qHi (124629/128000:ℚ) (9585812340437,9585812340443) (by decide +kernel)

private def pw1190 := cornerPower qLo qHi (124371/128000:ℚ) (9554379371827,9554379371833) (by decide +kernel)

private def pw1191 := cornerPower qLo qHi (126371/128000:ℚ) (9799040910596,9799040910600) (by decide +kernel)

private def pw1192 := cornerPower qLo qHi (129371/128000:ℚ) (10170295386720,10170295386724) (by decide +kernel)

private def pt302 : CornerPoint qLo qHi := ⟨pw983,pw1065,![pw1189,pw1190,pw1191,pw1192]⟩

private theorem check_1111111111101001 : CornerCheck form profiles criticalQ box_1111111111101001 :=
  cornerCheck_leaf box_1111111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt300 pt301 pt298 pt302 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap69Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private theorem check_111111111110100 : CornerCheck form profiles criticalQ box_111111111110100 :=
  cornerCheck_split box_111111111110100 false check_1111111111101000 check_1111111111101001

private def box_111111111110101 : RayRectangle := box_11111111111010.half true true

private def box_1111111111101010 : RayRectangle := box_111111111110101.half false false

private def box_11111111111010100 : RayRectangle := box_1111111111101010.half false false

private def pw1193 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw1194 := cornerPower qLo qHi (123987/128000:ℚ) (9507666019170,9507666019176) (by decide +kernel)

private def pw1195 := cornerPower qLo qHi (123513/128000:ℚ) (9450120837798,9450120837805) (by decide +kernel)

private def pw1196 := cornerPower qLo qHi (127013/128000:ℚ) (9878060460125,9878060460129) (by decide +kernel)

private def pw1197 := cornerPower qLo qHi (128513/128000:ℚ) (10063596745500,10063596745503) (by decide +kernel)

private def pt303 : CornerPoint qLo qHi := ⟨pw1193,pw1065,![pw1194,pw1195,pw1196,pw1197]⟩

private def pw1198 := cornerPower qLo qHi (12449/12800:ℚ) (9568872789658,9568872789664) (by decide +kernel)

private def pw1199 := cornerPower qLo qHi (12401/12800:ℚ) (9510461574905,9510461574911) (by decide +kernel)

private def pw1200 := cornerPower qLo qHi (12751/12800:ℚ) (9939393624617,9939393624620) (by decide +kernel)

private def pw1201 := cornerPower qLo qHi (12801/12800:ℚ) (10001238280246,10001238280249) (by decide +kernel)

private def pt304 : CornerPoint qLo qHi := ⟨pw1193,pw809,![pw1198,pw1199,pw1200,pw1201]⟩

private def gap72Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (249/256:ℚ) pw821.cert.values.hi

private theorem gap72 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((249/256:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentGapBound_rational_separated pw821 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111010100 : CornerCheck form profiles criticalQ box_11111111111010100 :=
  cornerCheck_leaf box_11111111111010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt281 pt284 pt303 pt304 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap72Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private def box_11111111111010101 : RayRectangle := box_1111111111101010.half false true

private def pw1202 := cornerPower qLo qHi (3897/4000:ℚ) (9594956977945,9594956977951) (by decide +kernel)

private def pw1203 := cornerPower qLo qHi (1989/2000:ℚ) (9912967399842,9912967399846) (by decide +kernel)

private def pw1204 := cornerPower qLo qHi (16037/16000:ℚ) (10036677040130,10036677040133) (by decide +kernel)

private def pt305 : CornerPoint qLo qHi := ⟨pw1120,pw809,![pw1202,pw320,pw1203,pw1204]⟩

private def pw1205 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap73Cap : ℚ := cornerSeparatedError qHi (249/256:ℚ) (125/128:ℚ) pw1205.cert.values.hi

private theorem gap73 : MomentGapBound criticalQ ((249/256:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentGapBound_rational_separated pw1205 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111010101 : CornerCheck form profiles criticalQ box_11111111111010101 :=
  cornerCheck_leaf box_11111111111010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt303 pt304 pt301 pt305 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap73Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_1111111111101010 : CornerCheck form profiles criticalQ box_1111111111101010 :=
  cornerCheck_split box_1111111111101010 false check_11111111111010100 check_11111111111010101

private def box_1111111111101011 : RayRectangle := box_111111111110101.half false true

private def pw1206 := cornerPower qLo qHi (31283/32000:ℚ) (9647203927847,9647203927853) (by decide +kernel)

private def pw1207 := cornerPower qLo qHi (31217/32000:ℚ) (9614964461772,9614964461777) (by decide +kernel)

private def pw1208 := cornerPower qLo qHi (31717/32000:ℚ) (9860192892224,9860192892228) (by decide +kernel)

private def pw1209 := cornerPower qLo qHi (32217/32000:ℚ) (10107693245193,10107693245196) (by decide +kernel)

private def pt306 : CornerPoint qLo qHi := ⟨pw983,pw809,![pw1206,pw1207,pw1208,pw1209]⟩

private theorem check_1111111111101011 : CornerCheck form profiles criticalQ box_1111111111101011 :=
  cornerCheck_leaf box_1111111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt301 pt305 pt302 pt306 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap69Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_111111111110101 : CornerCheck form profiles criticalQ box_111111111110101 :=
  cornerCheck_split box_111111111110101 false check_1111111111101010 check_1111111111101011

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_split box_11111111111010 true check_111111111110100 check_111111111110101

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def box_111111111110110 : RayRectangle := box_11111111111011.half true false

private def pw1210 := cornerPower qLo qHi (25097/25600:ℚ) (9690374203036,9690374203041) (by decide +kernel)

private def pw1211 := cornerPower qLo qHi (25103/25600:ℚ) (9694046344005,9694046344010) (by decide +kernel)

private def pw1212 := cornerPower qLo qHi (26103/25600:ℚ) (10313205205449,10313205205454) (by decide +kernel)

private def pt307 : CornerPoint qLo qHi := ⟨pw0,pw1065,![pw1210,pw1211,pw1211,pw1212]⟩

private theorem check_111111111110110 : CornerCheck form profiles criticalQ box_111111111110110 :=
  cornerCheck_leaf box_111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt298 pt302 pt299 pt307 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap64Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_111111111110111 : RayRectangle := box_11111111111011.half true true

private def pw1213 := cornerPower qLo qHi (31497/32000:ℚ) (9752011600736,9752011600741) (by decide +kernel)

private def pw1214 := cornerPower qLo qHi (31503/32000:ℚ) (9754956154284,9754956154289) (by decide +kernel)

private def pw1215 := cornerPower qLo qHi (32503/32000:ℚ) (10250279205108,10250279205113) (by decide +kernel)

private def pt308 : CornerPoint qLo qHi := ⟨pw0,pw809,![pw1213,pw1214,pw1214,pw1215]⟩

private theorem check_111111111110111 : CornerCheck form profiles criticalQ box_111111111110111 :=
  cornerCheck_leaf box_111111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt302 pt306 pt307 pt308 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap61Cap) (ey:=gap65Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_split box_11111111111011 true check_111111111110110 check_111111111110111

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def box_11111111111100 : RayRectangle := box_1111111111110.half true false

private def box_111111111111000 : RayRectangle := box_11111111111100.half false false

private def box_1111111111110000 : RayRectangle := box_111111111111000.half true false

private def box_11111111111100000 : RayRectangle := box_1111111111110000.half false false

private def pw1216 := cornerPower qLo qHi (124993/128000:ℚ) (9630224395700,9630224395705) (by decide +kernel)

private def pw1217 := cornerPower qLo qHi (124507/128000:ℚ) (9570943939749,9570943939755) (by decide +kernel)

private def pw1218 := cornerPower qLo qHi (128007/128000:ℚ) (10000866790230,10000866790233) (by decide +kernel)

private def pw1219 := cornerPower qLo qHi (127507/128000:ℚ) (9939022984092,9939022984095) (by decide +kernel)

private def pt309 : CornerPoint qLo qHi := ⟨pw1193,pw1120,![pw1216,pw1217,pw1218,pw1219]⟩

private theorem check_11111111111100000 : CornerCheck form profiles criticalQ box_11111111111100000 :=
  cornerCheck_leaf box_11111111111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt284 pt292 pt304 pt309 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap72Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_11111111111100001 : RayRectangle := box_1111111111110000.half false true

private def box_111111111111000010 : RayRectangle := box_11111111111100001.half true false

private def pw1220 := cornerPower qLo qHi (249483/256000:ℚ) (9599530503404,9599530503410) (by decide +kernel)

private def pw1221 := cornerPower qLo qHi (248517/256000:ℚ) (9540685068573,9540685068579) (by decide +kernel)

private def pw1222 := cornerPower qLo qHi (255517/256000:ℚ) (9970112721428,9970112721432) (by decide +kernel)

private def pt310 : CornerPoint qLo qHi := ⟨pw1193,pw1193,![pw1220,pw1221,pw1222,pw1222]⟩

private def pw1223 := cornerPower qLo qHi (249911/256000:ℚ) (9625645477745,9625645477750) (by decide +kernel)

private def pw1224 := cornerPower qLo qHi (249089/256000:ℚ) (9575513238113,9575513238118) (by decide +kernel)

private def pw1225 := cornerPower qLo qHi (255089/256000:ℚ) (9943656357277,9943656357281) (by decide +kernel)

private def pw1226 := cornerPower qLo qHi (256089/256000:ℚ) (10005510781461,10005510781464) (by decide +kernel)

private def pt311 : CornerPoint qLo qHi := ⟨pw1120,pw1193,![pw1223,pw1224,pw1225,pw1226]⟩

private theorem check_111111111111000010 : CornerCheck form profiles criticalQ box_111111111111000010 :=
  cornerCheck_leaf box_111111111111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt304 pt310 pt305 pt311 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap73Cap) (ey:=gap72Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel)

private def box_111111111111000011 : RayRectangle := box_11111111111100001.half true true

private def pw1227 := cornerPower qLo qHi (125207/128000:ℚ) (9656370130365,9656370130370) (by decide +kernel)

private def pw1228 := cornerPower qLo qHi (124793/128000:ℚ) (9605812789166,9605812789172) (by decide +kernel)

private def pw1229 := cornerPower qLo qHi (127793/128000:ℚ) (9974380311044,9974380311047) (by decide +kernel)

private def pt312 : CornerPoint qLo qHi := ⟨pw1120,pw1120,![pw1227,pw1228,pw1229,pw1229]⟩

private theorem check_111111111111000011 : CornerCheck form profiles criticalQ box_111111111111000011 :=
  cornerCheck_leaf box_111111111111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt310 pt309 pt311 pt312 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap73Cap) (ey:=gap73Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private theorem check_11111111111100001 : CornerCheck form profiles criticalQ box_11111111111100001 :=
  cornerCheck_split box_11111111111100001 true check_111111111111000010 check_111111111111000011

private theorem check_1111111111110000 : CornerCheck form profiles criticalQ box_1111111111110000 :=
  cornerCheck_split box_1111111111110000 false check_11111111111100000 check_11111111111100001

private def box_1111111111110001 : RayRectangle := box_111111111111000.half true true

private def box_11111111111100010 : RayRectangle := box_1111111111110001.half false false

private def pw1230 := cornerPower qLo qHi (15687/16000:ℚ) (9691720595103,9691720595109) (by decide +kernel)

private def pw1231 := cornerPower qLo qHi (31251/32000:ℚ) (9631567697418,9631567697423) (by decide +kernel)

private def pw1232 := cornerPower qLo qHi (16063/16000:ℚ) (10062479731107,10062479731110) (by decide +kernel)

private def pw1233 := cornerPower qLo qHi (31751/32000:ℚ) (9876951091176,9876951091180) (by decide +kernel)

private def pt313 : CornerPoint qLo qHi := ⟨pw1193,pw983,![pw1230,pw1231,pw1232,pw1233]⟩

private theorem check_11111111111100010 : CornerCheck form profiles criticalQ box_11111111111100010 :=
  cornerCheck_leaf box_11111111111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt292 pt293 pt309 pt313 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap72Cap) (ey:=gap69Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private def box_11111111111100011 : RayRectangle := box_1111111111110001.half false true

private def box_111111111111000110 : RayRectangle := box_11111111111100011.half true false

private def pw1234 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw1235 := cornerPower qLo qHi (250489/256000:ℚ) (9660954436315,9660954436320) (by decide +kernel)

private def pw1236 := cornerPower qLo qHi (249511/256000:ℚ) (9601238159111,9601238159116) (by decide +kernel)

private def pw1237 := cornerPower qLo qHi (256511/256000:ℚ) (10031655802828,10031655802831) (by decide +kernel)

private def pw1238 := cornerPower qLo qHi (254511/256000:ℚ) (9907969097544,9907969097548) (by decide +kernel)

private def pt314 : CornerPoint qLo qHi := ⟨pw1193,pw1234,![pw1235,pw1236,pw1237,pw1238]⟩

private def pw1239 := cornerPower qLo qHi (250917/256000:ℚ) (9687130905649,9687130905654) (by decide +kernel)

private def pw1240 := cornerPower qLo qHi (250083/256000:ℚ) (9636147654760,9636147654765) (by decide +kernel)

private def pw1241 := cornerPower qLo qHi (256083/256000:ℚ) (10005139232881,10005139232884) (by decide +kernel)

private def pw1242 := cornerPower qLo qHi (255083/256000:ℚ) (9943285658093,9943285658097) (by decide +kernel)

private def pt315 : CornerPoint qLo qHi := ⟨pw1120,pw1234,![pw1239,pw1240,pw1241,pw1242]⟩

private def gap74Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (251/256:ℚ) pw1133.cert.values.hi

private theorem gap74 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentGapBound_rational_separated pw1133 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000110 : CornerCheck form profiles criticalQ box_111111111111000110 :=
  cornerCheck_leaf box_111111111111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt309 pt314 pt312 pt315 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap73Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_111111111111000111 : RayRectangle := box_11111111111100011.half true true

private def pw1243 := cornerPower qLo qHi (12571/12800:ℚ) (9717927773525,9717927773530) (by decide +kernel)

private def pw1244 := cornerPower qLo qHi (12529/12800:ℚ) (9666517805748,9666517805753) (by decide +kernel)

private def pw1245 := cornerPower qLo qHi (12829/12800:ℚ) (10035933094607,10035933094610) (by decide +kernel)

private def pw1246 := cornerPower qLo qHi (12729/12800:ℚ) (9912226851907,9912226851910) (by decide +kernel)

private def pt316 : CornerPoint qLo qHi := ⟨pw1120,pw983,![pw1243,pw1244,pw1245,pw1246]⟩

private def pw1247 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap75Cap : ℚ := cornerSeparatedError qHi (251/256:ℚ) (63/64:ℚ) pw1247.cert.values.hi

private theorem gap75 : MomentGapBound criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentGapBound_rational_separated pw1247 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000111 : CornerCheck form profiles criticalQ box_111111111111000111 :=
  cornerCheck_leaf box_111111111111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt314 pt313 pt315 pt316 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap73Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_11111111111100011 : CornerCheck form profiles criticalQ box_11111111111100011 :=
  cornerCheck_split box_11111111111100011 true check_111111111111000110 check_111111111111000111

private theorem check_1111111111110001 : CornerCheck form profiles criticalQ box_1111111111110001 :=
  cornerCheck_split box_1111111111110001 false check_11111111111100010 check_11111111111100011

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_split box_111111111111000 true check_1111111111110000 check_1111111111110001

private def box_111111111111001 : RayRectangle := box_11111111111100.half false true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half true false

private def box_11111111111100100 : RayRectangle := box_1111111111110010.half false false

private def box_111111111111001000 : RayRectangle := box_11111111111100100.half true false

private def pw1248 := cornerPower qLo qHi (62459/64000:ℚ) (9621067363553,9621067363559) (by decide +kernel)

private def pw1249 := cornerPower qLo qHi (62291/64000:ℚ) (9580083341340,9580083341346) (by decide +kernel)

private def pw1250 := cornerPower qLo qHi (63541/64000:ℚ) (9886567149663,9886567149667) (by decide +kernel)

private def pw1251 := cornerPower qLo qHi (64291/64000:ℚ) (10072162042684,10072162042688) (by decide +kernel)

private def pt317 : CornerPoint qLo qHi := ⟨pw1234,pw809,![pw1248,pw1249,pw1250,pw1251]⟩

private def pw1252 := cornerPower qLo qHi (250339/256000:ℚ) (9651786627509,9651786627515) (by decide +kernel)

private def pw1253 := cornerPower qLo qHi (249661/256000:ℚ) (9610388223420,9610388223425) (by decide +kernel)

private def pw1254 := cornerPower qLo qHi (254661/256000:ℚ) (9917225946705,9917225946709) (by decide +kernel)

private def pw1255 := cornerPower qLo qHi (256661/256000:ℚ) (10040955121839,10040955121842) (by decide +kernel)

private def pt318 : CornerPoint qLo qHi := ⟨pw1234,pw1193,![pw1252,pw1253,pw1254,pw1255]⟩

private theorem check_111111111111001000 : CornerCheck form profiles criticalQ box_111111111111001000 :=
  cornerCheck_leaf box_111111111111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt305 pt311 pt317 pt318 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap72Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel)

private def box_111111111111001001 : RayRectangle := box_11111111111100100.half true true

private def pw1256 := cornerPower qLo qHi (125421/128000:ℚ) (9682542018620,9682542018625) (by decide +kernel)

private def pw1257 := cornerPower qLo qHi (125079/128000:ℚ) (9640728415636,9640728415642) (by decide +kernel)

private def pw1258 := cornerPower qLo qHi (127579/128000:ℚ) (9947919764478,9947919764482) (by decide +kernel)

private def pw1259 := cornerPower qLo qHi (128079/128000:ℚ) (10009783956121,10009783956125) (by decide +kernel)

private def pt319 : CornerPoint qLo qHi := ⟨pw1234,pw1120,![pw1256,pw1257,pw1258,pw1259]⟩

private theorem check_111111111111001001 : CornerCheck form profiles criticalQ box_111111111111001001 :=
  cornerCheck_leaf box_111111111111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt311 pt312 pt318 pt319 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap73Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private theorem check_11111111111100100 : CornerCheck form profiles criticalQ box_11111111111100100 :=
  cornerCheck_split box_11111111111100100 true check_111111111111001000 check_111111111111001001

private def box_11111111111100101 : RayRectangle := box_1111111111110010.half false true

private def pw1260 := cornerPower qLo qHi (25127/25600:ℚ) (9708740041935,9708740041940) (by decide +kernel)

private def pw1261 := cornerPower qLo qHi (25073/25600:ℚ) (9675690774739,9675690774744) (by decide +kernel)

private def pw1262 := cornerPower qLo qHi (25473/25600:ℚ) (9921485168579,9921485168582) (by decide +kernel)

private def pw1263 := cornerPower qLo qHi (25673/25600:ℚ) (10045233876371,10045233876374) (by decide +kernel)

private def pt320 : CornerPoint qLo qHi := ⟨pw983,pw1120,![pw1260,pw1261,pw1262,pw1263]⟩

private theorem check_11111111111100101 : CornerCheck form profiles criticalQ box_11111111111100101 :=
  cornerCheck_leaf box_11111111111100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt317 pt319 pt306 pt320 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap75Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_split box_1111111111110010 false check_11111111111100100 check_11111111111100101

private def box_1111111111110011 : RayRectangle := box_111111111111001.half true true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half false false

private def box_111111111111001100 : RayRectangle := box_11111111111100110.half true false

private def pw1264 := cornerPower qLo qHi (50269/51200:ℚ) (9713333506801,9713333506806) (by decide +kernel)

private def pw1265 := cornerPower qLo qHi (50131/51200:ℚ) (9671103888857,9671103888862) (by decide +kernel)

private def pw1266 := cornerPower qLo qHi (51131/51200:ℚ) (9978648574654,9978648574657) (by decide +kernel)

private def pt321 : CornerPoint qLo qHi := ⟨pw1234,pw1234,![pw1264,pw1265,pw1266,pw1266]⟩

private theorem check_111111111111001100 : CornerCheck form profiles criticalQ box_111111111111001100 :=
  cornerCheck_leaf box_111111111111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt312 pt315 pt319 pt321 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_111111111111001101 : RayRectangle := box_11111111111100110.half true true

private def pw1267 := cornerPower qLo qHi (31481/32000:ℚ) (9744161062053,9744161062058) (by decide +kernel)

private def pw1268 := cornerPower qLo qHi (15697/16000:ℚ) (9701514614031,9701514614036) (by decide +kernel)

private def pw1269 := cornerPower qLo qHi (32019/32000:ℚ) (10009412348984,10009412348987) (by decide +kernel)

private def pw1270 := cornerPower qLo qHi (15947/16000:ℚ) (9947549006642,9947549006645) (by decide +kernel)

private def pt322 : CornerPoint qLo qHi := ⟨pw1234,pw983,![pw1267,pw1268,pw1269,pw1270]⟩

private theorem check_111111111111001101 : CornerCheck form profiles criticalQ box_111111111111001101 :=
  cornerCheck_leaf box_111111111111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt315 pt316 pt321 pt322 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_split box_11111111111100110 true check_111111111111001100 check_111111111111001101

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half false true

private def box_111111111111001110 : RayRectangle := box_11111111111100111.half true false

private def pw1271 := cornerPower qLo qHi (251773/256000:ℚ) (9739562221293,9739562221298) (by decide +kernel)

private def pw1272 := cornerPower qLo qHi (251227/256000:ℚ) (9706106817106,9706106817111) (by decide +kernel)

private def pw1273 := cornerPower qLo qHi (255227/256000:ℚ) (9952183846144,9952183846147) (by decide +kernel)

private def pw1274 := cornerPower qLo qHi (256227/256000:ℚ) (10014057804153,10014057804156) (by decide +kernel)

private def pt323 : CornerPoint qLo qHi := ⟨pw983,pw1234,![pw1271,pw1272,pw1273,pw1274]⟩

private theorem check_111111111111001110 : CornerCheck form profiles criticalQ box_111111111111001110 :=
  cornerCheck_leaf box_111111111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt319 pt321 pt320 pt323 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap75Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_111111111111001111 : RayRectangle := box_11111111111100111.half true true

private def box_1111111111110011110 : RayRectangle := box_111111111111001111.half false false

private def pw1275 := cornerPower qLo qHi (503/512:ℚ) (9722829208411,9722829208416) (by decide +kernel)

private def pw1276 := cornerPower qLo qHi (251559/256000:ℚ) (9726444601033,9726444601038) (by decide +kernel)

private def pw1277 := cornerPower qLo qHi (250941/256000:ℚ) (9688599518976,9688599518981) (by decide +kernel)

private def pw1278 := cornerPower qLo qHi (255441/256000:ℚ) (9965412968058,9965412968061) (by decide +kernel)

private def pw1279 := cornerPower qLo qHi (255941/256000:ℚ) (9996347402973,9996347402976) (by decide +kernel)

private def pt324 : CornerPoint qLo qHi := ⟨pw1275,pw1234,![pw1276,pw1277,pw1278,pw1279]⟩

private def pw1280 := cornerPower qLo qHi (126031/128000:ℚ) (9757287491847,9757287491852) (by decide +kernel)

private def pw1281 := cornerPower qLo qHi (125719/128000:ℚ) (9719030516844,9719030516849) (by decide +kernel)

private def pw1282 := cornerPower qLo qHi (127969/128000:ℚ) (9996161690858,9996161690861) (by decide +kernel)

private def pw1283 := cornerPower qLo qHi (127719/128000:ℚ) (9965227468256,9965227468260) (by decide +kernel)

private def pt325 : CornerPoint qLo qHi := ⟨pw1275,pw983,![pw1280,pw1281,pw1282,pw1283]⟩

private def pw1284 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap76Cap : ℚ := cornerSeparatedError qHi (251/256:ℚ) (503/512:ℚ) pw1247.cert.values.hi

private theorem gap76 : MomentGapBound criticalQ ((251/256:ℚ):ℝ) ((503/512:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentGapBound_rational_separated pw1247 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011110 : CornerCheck form profiles criticalQ box_1111111111110011110 :=
  cornerCheck_leaf box_1111111111110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt321 pt322 pt324 pt325 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap76Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private def box_1111111111110011111 : RayRectangle := box_111111111111001111.half false true

private def pw1285 := cornerPower qLo qHi (63069/64000:ℚ) (9770420442262,9770420442267) (by decide +kernel)

private def pw1286 := cornerPower qLo qHi (62931/64000:ℚ) (9736558078092,9736558078097) (by decide +kernel)

private def pw1287 := cornerPower qLo qHi (63931/64000:ℚ) (9982917512185,9982917512188) (by decide +kernel)

private def pt326 : CornerPoint qLo qHi := ⟨pw983,pw983,![pw1285,pw1286,pw1287,pw1287]⟩

private def pw1288 := cornerPower (2-qHi) (2-qLo) (512/503:ℚ) (10073876186261,10073876186266) (by decide +kernel)

private def gap77Cap : ℚ := cornerSeparatedError qHi (503/512:ℚ) (63/64:ℚ) pw1288.cert.values.hi

private theorem gap77 : MomentGapBound criticalQ ((503/512:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentGapBound_rational_separated pw1288 (B:=(503/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110011111 : CornerCheck form profiles criticalQ box_1111111111110011111 :=
  cornerCheck_leaf box_1111111111110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt324 pt325 pt323 pt326 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap77Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_111111111111001111 : CornerCheck form profiles criticalQ box_111111111111001111 :=
  cornerCheck_split box_111111111111001111 false check_1111111111110011110 check_1111111111110011111

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_split box_11111111111100111 true check_111111111111001110 check_111111111111001111

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 false check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 true check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 false check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half true true

private def box_111111111111010 : RayRectangle := box_11111111111101.half false false

private def box_1111111111110100 : RayRectangle := box_111111111111010.half true false

private def box_11111111111101000 : RayRectangle := box_1111111111110100.half true false

private def pw1289 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw1290 := cornerPower qLo qHi (251067/256000:ℚ) (9696311086883,9696311086888) (by decide +kernel)

private def pw1291 := cornerPower qLo qHi (249933/256000:ℚ) (9626988543710,9626988543716) (by decide +kernel)

private def pw1292 := cornerPower qLo qHi (257933/256000:ℚ) (10119941078174,10119941078178) (by decide +kernel)

private def pw1293 := cornerPower qLo qHi (252933/256000:ℚ) (9810780542609,9810780542613) (by decide +kernel)

private def pt327 : CornerPoint qLo qHi := ⟨pw809,pw1289,![pw1290,pw1291,pw1292,pw1293]⟩

private def pw1294 := cornerPower qLo qHi (251923/256000:ℚ) (9748760704006,9748760704011) (by decide +kernel)

private def pw1295 := cornerPower qLo qHi (251077/256000:ℚ) (9696923213069,9696923213074) (by decide +kernel)

private def pw1296 := cornerPower qLo qHi (257077/256000:ℚ) (10066761868115,10066761868119) (by decide +kernel)

private def pw1297 := cornerPower qLo qHi (254077/256000:ℚ) (9881203921863,9881203921867) (by decide +kernel)

private def pt328 : CornerPoint qLo qHi := ⟨pw1120,pw1289,![pw1294,pw1295,pw1296,pw1297]⟩

private def gap78Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (253/256:ℚ) pw995.cert.values.hi

private theorem gap78 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentGapBound_rational_separated pw995 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101000 : CornerCheck form profiles criticalQ box_11111111111101000 :=
  cornerCheck_leaf box_11111111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt293 pt327 pt316 pt328 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap68Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_11111111111101001 : RayRectangle := box_1111111111110100.half true true

private def pw1298 := cornerPower qLo qHi (126213/128000:ℚ) (9779629667190,9779629667195) (by decide +kernel)

private def pw1299 := cornerPower qLo qHi (125787/128000:ℚ) (9727363847739,9727363847744) (by decide +kernel)

private def pw1300 := cornerPower qLo qHi (128787/128000:ℚ) (10097625525379,10097625525382) (by decide +kernel)

private def pw1301 := cornerPower qLo qHi (126787/128000:ℚ) (9850216897422,9850216897426) (by decide +kernel)

private def pt329 : CornerPoint qLo qHi := ⟨pw1120,pw1157,![pw1298,pw1299,pw1300,pw1301]⟩

private def pw1302 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap79Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (127/128:ℚ) pw1302.cert.values.hi

private theorem gap79 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentGapBound_rational_separated pw1302 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101001 : CornerCheck form profiles criticalQ box_11111111111101001 :=
  cornerCheck_leaf box_11111111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt327 pt295 pt328 pt329 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap68Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private theorem check_1111111111110100 : CornerCheck form profiles criticalQ box_1111111111110100 :=
  cornerCheck_split box_1111111111110100 true check_11111111111101000 check_11111111111101001

private def box_1111111111110101 : RayRectangle := box_111111111111010.half true true

private def pw1303 := cornerPower qLo qHi (31679/32000:ℚ) (9841475572482,9841475572486) (by decide +kernel)

private def pw1304 := cornerPower qLo qHi (31571/32000:ℚ) (9788350683607,9788350683612) (by decide +kernel)

private def pw1305 := cornerPower qLo qHi (32321/32000:ℚ) (10159457379439,10159457379443) (by decide +kernel)

private def pt330 : CornerPoint qLo qHi := ⟨pw1120,pw0,![pw1303,pw1304,pw1305,pw1304]⟩

private theorem check_1111111111110101 : CornerCheck form profiles criticalQ box_1111111111110101 :=
  cornerCheck_leaf box_1111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt295 pt296 pt329 pt330 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap68Cap) (ey:=gap71Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel)

private theorem check_111111111111010 : CornerCheck form profiles criticalQ box_111111111111010 :=
  cornerCheck_split box_111111111111010 true check_1111111111110100 check_1111111111110101

private def box_111111111111011 : RayRectangle := box_11111111111101.half false true

private def box_1111111111110110 : RayRectangle := box_111111111111011.half true false

private def box_11111111111101100 : RayRectangle := box_1111111111110110.half false false

private def box_111111111111011000 : RayRectangle := box_11111111111101100.half true false

private def pw1306 := cornerPower qLo qHi (252351/256000:ℚ) (9775024654461,9775024654466) (by decide +kernel)

private def pw1307 := cornerPower qLo qHi (251649/256000:ℚ) (9731960562188,9731960562193) (by decide +kernel)

private def pw1308 := cornerPower qLo qHi (256649/256000:ℚ) (10040211059296,10040211059299) (by decide +kernel)

private def pw1309 := cornerPower qLo qHi (254649/256000:ℚ) (9916485281369,9916485281373) (by decide +kernel)

private def pt331 : CornerPoint qLo qHi := ⟨pw1234,pw1289,![pw1306,pw1307,pw1308,pw1309]⟩

private theorem check_111111111111011000 : CornerCheck form profiles criticalQ box_111111111111011000 :=
  cornerCheck_leaf box_111111111111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt316 pt328 pt322 pt331 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_111111111111011001 : RayRectangle := box_11111111111101100.half true true

private def pw1310 := cornerPower qLo qHi (126427/128000:ℚ) (9805924254196,9805924254200) (by decide +kernel)

private def pw1311 := cornerPower qLo qHi (126073/128000:ℚ) (9762441704440,9762441704445) (by decide +kernel)

private def pw1312 := cornerPower qLo qHi (128573/128000:ℚ) (10071044677494,10071044677498) (by decide +kernel)

private def pw1313 := cornerPower qLo qHi (127073/128000:ℚ) (9885457428204,9885457428208) (by decide +kernel)

private def pt332 : CornerPoint qLo qHi := ⟨pw1234,pw1157,![pw1310,pw1311,pw1312,pw1313]⟩

private theorem check_111111111111011001 : CornerCheck form profiles criticalQ box_111111111111011001 :=
  cornerCheck_leaf box_111111111111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt328 pt329 pt331 pt332 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap74Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private theorem check_11111111111101100 : CornerCheck form profiles criticalQ box_11111111111101100 :=
  cornerCheck_split box_11111111111101100 true check_111111111111011000 check_111111111111011001

private def box_11111111111101101 : RayRectangle := box_1111111111110110.half false true

private def box_111111111111011010 : RayRectangle := box_11111111111101101.half true false

private def box_1111111111110110100 : RayRectangle := box_111111111111011010.half false false

private def pw1314 := cornerPower qLo qHi (50513/51200:ℚ) (9788166407117,9788166407121) (by decide +kernel)

private def pw1315 := cornerPower qLo qHi (50387/51200:ℚ) (9749496721063,9749496721067) (by decide +kernel)

private def pw1316 := cornerPower qLo qHi (51287/51200:ℚ) (10026945361761,10026945361764) (by decide +kernel)

private def pw1317 := cornerPower qLo qHi (50987/51200:ℚ) (9934143359619,9934143359622) (by decide +kernel)

private def pt333 : CornerPoint qLo qHi := ⟨pw1275,pw1289,![pw1314,pw1315,pw1316,pw1317]⟩

private theorem check_1111111111110110100 : CornerCheck form profiles criticalQ box_1111111111110110100 :=
  cornerCheck_leaf box_1111111111110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt322 pt331 pt325 pt333 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap76Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_1111111111110110101 : RayRectangle := box_111111111111011010.half false true

private def pw1318 := cornerPower qLo qHi (252779/256000:ℚ) (9801314675000,9801314675004) (by decide +kernel)

private def pw1319 := cornerPower qLo qHi (252221/256000:ℚ) (9767044528821,9767044528825) (by decide +kernel)

private def pw1320 := cornerPower qLo qHi (256221/256000:ℚ) (10013686138464,10013686138467) (by decide +kernel)

private def pw1321 := cornerPower qLo qHi (255221/256000:ℚ) (9951813029661,9951813029664) (by decide +kernel)

private def pt334 : CornerPoint qLo qHi := ⟨pw983,pw1289,![pw1318,pw1319,pw1320,pw1321]⟩

private theorem check_1111111111110110101 : CornerCheck form profiles criticalQ box_1111111111110110101 :=
  cornerCheck_leaf box_1111111111110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt325 pt333 pt326 pt334 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap77Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_111111111111011010 : CornerCheck form profiles criticalQ box_111111111111011010 :=
  cornerCheck_split box_111111111111011010 false check_1111111111110110100 check_1111111111110110101

private def box_111111111111011011 : RayRectangle := box_11111111111101101.half true true

private def pw1322 := cornerPower qLo qHi (126641/128000:ℚ) (9832244889748,9832244889752) (by decide +kernel)

private def pw1323 := cornerPower qLo qHi (126359/128000:ℚ) (9797566140496,9797566140500) (by decide +kernel)

private def pw1324 := cornerPower qLo qHi (128359/128000:ℚ) (10044489696820,10044489696823) (by decide +kernel)

private def pw1325 := cornerPower qLo qHi (127359/128000:ℚ) (9920744385855,9920744385858) (by decide +kernel)

private def pt335 : CornerPoint qLo qHi := ⟨pw983,pw1157,![pw1322,pw1323,pw1324,pw1325]⟩

private theorem check_111111111111011011 : CornerCheck form profiles criticalQ box_111111111111011011 :=
  cornerCheck_leaf box_111111111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt331 pt332 pt334 pt335 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap75Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private theorem check_11111111111101101 : CornerCheck form profiles criticalQ box_11111111111101101 :=
  cornerCheck_split box_11111111111101101 true check_111111111111011010 check_111111111111011011

private theorem check_1111111111110110 : CornerCheck form profiles criticalQ box_1111111111110110 :=
  cornerCheck_split box_1111111111110110 false check_11111111111101100 check_11111111111101101

private def box_1111111111110111 : RayRectangle := box_111111111111011.half true true

private def box_11111111111101110 : RayRectangle := box_1111111111110111.half true false

private def pw1326 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw1327 := cornerPower qLo qHi (252929/256000:ℚ) (9810534633260,9810534633264) (by decide +kernel)

private def pw1328 := cornerPower qLo qHi (252071/256000:ℚ) (9757839680859,9757839680863) (by decide +kernel)

private def pw1329 := cornerPower qLo qHi (258071/256000:ℚ) (10128524038445,10128524038449) (by decide +kernel)

private def pw1330 := cornerPower qLo qHi (253071/256000:ℚ) (9819265808128,9819265808132) (by decide +kernel)

private def pt336 : CornerPoint qLo qHi := ⟨pw1120,pw1326,![pw1327,pw1328,pw1329,pw1330]⟩

private def pw1331 := cornerPower qLo qHi (50757/51200:ℚ) (9863211056831,9863211056835) (by decide +kernel)

private def pw1332 := cornerPower qLo qHi (50643/51200:ℚ) (9828122884402,9828122884406) (by decide +kernel)

private def pw1333 := cornerPower qLo qHi (51443/51200:ℚ) (10075328159169,10075328159172) (by decide +kernel)

private def pw1334 := cornerPower qLo qHi (50843/51200:ℚ) (9889711610123,9889711610127) (by decide +kernel)

private def pt337 : CornerPoint qLo qHi := ⟨pw983,pw1326,![pw1331,pw1332,pw1333,pw1334]⟩

private def gap80Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (255/256:ℚ) pw1169.cert.values.hi

private theorem gap80 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentGapBound_rational_separated pw1169 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101110 : CornerCheck form profiles criticalQ box_11111111111101110 :=
  cornerCheck_leaf box_11111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt329 pt336 pt335 pt337 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap69Cap) (ey:=gap80Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private def box_11111111111101111 : RayRectangle := box_1111111111110111.half true true

private def pw1335 := cornerPower qLo qHi (15893/16000:ℚ) (9894213146658,9894213146662) (by decide +kernel)

private def pw1336 := cornerPower qLo qHi (15857/16000:ℚ) (9858714731904,9858714731908) (by decide +kernel)

private def pw1337 := cornerPower qLo qHi (16107/16000:ℚ) (10106201497503,10106201497507) (by decide +kernel)

private def pt338 : CornerPoint qLo qHi := ⟨pw983,pw0,![pw1335,pw1336,pw1337,pw1336]⟩

private def pw1338 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap81Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (1:ℚ) pw1338.cert.values.hi

private theorem gap81 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentGapBound_rational_separated pw1338 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101111 : CornerCheck form profiles criticalQ box_11111111111101111 :=
  cornerCheck_leaf box_11111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt336 pt330 pt337 pt338 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap69Cap) (ey:=gap81Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel)

private theorem check_1111111111110111 : CornerCheck form profiles criticalQ box_1111111111110111 :=
  cornerCheck_split box_1111111111110111 true check_11111111111101110 check_11111111111101111

private theorem check_111111111111011 : CornerCheck form profiles criticalQ box_111111111111011 :=
  cornerCheck_split box_111111111111011 true check_1111111111110110 check_1111111111110111

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_split box_11111111111101 false check_111111111111010 check_111111111111011

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 true check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def box_111111111111100 : RayRectangle := box_11111111111110.half true false

private def box_1111111111111000 : RayRectangle := box_111111111111100.half false false

private def pw1339 := cornerPower qLo qHi (3139/3200:ℚ) (9699555518174,9699555518179) (by decide +kernel)

private def pw1340 := cornerPower qLo qHi (49/50:ℚ) (9684866954423,9684866954429) (by decide +kernel)

private def pw1341 := cornerPower qLo qHi (3161/3200:ℚ) (9807522428363,9807522428367) (by decide +kernel)

private def pw1342 := cornerPower qLo qHi (809/800:ℚ) (10178894079873,10178894079877) (by decide +kernel)

private def pt339 : CornerPoint qLo qHi := ⟨pw1157,pw809,![pw1339,pw1340,pw1341,pw1342]⟩

private def pw1343 := cornerPower qLo qHi (126063/128000:ℚ) (9761214419847,9761214419852) (by decide +kernel)

private def pw1344 := cornerPower qLo qHi (125937/128000:ℚ) (9745755513871,9745755513876) (by decide +kernel)

private def pw1345 := cornerPower qLo qHi (126937/128000:ℚ) (9868693901173,9868693901177) (by decide +kernel)

private def pw1346 := cornerPower qLo qHi (128937/128000:ℚ) (10116272371242,10116272371246) (by decide +kernel)

private def pt340 : CornerPoint qLo qHi := ⟨pw1157,pw1120,![pw1343,pw1344,pw1345,pw1346]⟩

private theorem check_1111111111111000 : CornerCheck form profiles criticalQ box_1111111111111000 :=
  cornerCheck_leaf box_1111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt306 pt320 pt339 pt340 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap70Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_1111111111111001 : RayRectangle := box_111111111111100.half false true

private def pw1347 := cornerPower qLo qHi (126491/128000:ℚ) (9813793116750,9813793116754) (by decide +kernel)

private def pw1348 := cornerPower qLo qHi (126509/128000:ℚ) (9816006654047,9816006654051) (by decide +kernel)

private def pw1349 := cornerPower qLo qHi (129509/128000:ℚ) (10187495454718,10187495454722) (by decide +kernel)

private def pt341 : CornerPoint qLo qHi := ⟨pw0,pw1120,![pw1347,pw1348,pw1348,pw1349]⟩

private theorem check_1111111111111001 : CornerCheck form profiles criticalQ box_1111111111111001 :=
  cornerCheck_leaf box_1111111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt339 pt340 pt308 pt341 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap71Cap) (ey:=gap68Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_111111111111100 : CornerCheck form profiles criticalQ box_111111111111100 :=
  cornerCheck_split box_111111111111100 false check_1111111111111000 check_1111111111111001

private def box_111111111111101 : RayRectangle := box_11111111111110.half true true

private def box_1111111111111010 : RayRectangle := box_111111111111101.half false false

private def box_11111111111110100 : RayRectangle := box_1111111111111010.half false false

private def box_111111111111101000 : RayRectangle := box_11111111111110100.half true false

private def pw1350 := cornerPower qLo qHi (125849/128000:ℚ) (9734964181825,9734964181829) (by decide +kernel)

private def pw1351 := cornerPower qLo qHi (125651/128000:ℚ) (9710699822196,9710699822201) (by decide +kernel)

private def pw1352 := cornerPower qLo qHi (127151/128000:ℚ) (9895076541434,9895076541437) (by decide +kernel)

private def pw1353 := cornerPower qLo qHi (128651/128000:ℚ) (10080730028973,10080730028976) (by decide +kernel)

private def pt342 : CornerPoint qLo qHi := ⟨pw1289,pw1120,![pw1350,pw1351,pw1352,pw1353]⟩

private def pw1354 := cornerPower qLo qHi (252201/256000:ℚ) (9765817030691,9765817030696) (by decide +kernel)

private def pw1355 := cornerPower qLo qHi (251799/256000:ℚ) (9741156395353,9741156395358) (by decide +kernel)

private def pw1356 := cornerPower qLo qHi (254799/256000:ℚ) (9925745065387,9925745065391) (by decide +kernel)

private def pw1357 := cornerPower qLo qHi (256799/256000:ℚ) (10049513303650,10049513303653) (by decide +kernel)

private def pt343 : CornerPoint qLo qHi := ⟨pw1289,pw1234,![pw1354,pw1355,pw1356,pw1357]⟩

private theorem check_111111111111101000 : CornerCheck form profiles criticalQ box_111111111111101000 :=
  cornerCheck_leaf box_111111111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt320 pt323 pt342 pt343 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap78Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_111111111111101001 : RayRectangle := box_11111111111110100.half true true

private def box_1111111111111010010 : RayRectangle := box_111111111111101001.half false false

private def pw1358 := cornerPower qLo qHi (505/512:ℚ) (9784174064243,9784174064248) (by decide +kernel)

private def pw1359 := cornerPower qLo qHi (251987/256000:ℚ) (9752686365279,9752686365284) (by decide +kernel)

private def pw1360 := cornerPower qLo qHi (251513/256000:ℚ) (9723625777734,9723625777739) (by decide +kernel)

private def pw1361 := cornerPower qLo qHi (255013/256000:ℚ) (9938961211167,9938961211170) (by decide +kernel)

private def pw1362 := cornerPower qLo qHi (256513/256000:ℚ) (10031779772830,10031779772833) (by decide +kernel)

private def pt344 : CornerPoint qLo qHi := ⟨pw1358,pw1234,![pw1359,pw1360,pw1361,pw1362]⟩

private def pw1363 := cornerPower qLo qHi (25249/25600:ℚ) (9783559911001,9783559911006) (by decide +kernel)

private def pw1364 := cornerPower qLo qHi (25201/25600:ℚ) (9754097292275,9754097292280) (by decide +kernel)

private def pw1365 := cornerPower qLo qHi (25551/25600:ℚ) (9969679815214,9969679815217) (by decide +kernel)

private def pw1366 := cornerPower qLo qHi (25601/25600:ℚ) (10000619133049,10000619133052) (by decide +kernel)

private def pt345 : CornerPoint qLo qHi := ⟨pw1358,pw983,![pw1363,pw1364,pw1365,pw1366]⟩

private def gap82Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (505/512:ℚ) pw995.cert.values.hi

private theorem gap82 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((505/512:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentGapBound_rational_separated pw995 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111010010 : CornerCheck form profiles criticalQ box_1111111111111010010 :=
  cornerCheck_leaf box_1111111111111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt323 pt326 pt344 pt345 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap82Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private def box_1111111111111010011 : RayRectangle := box_111111111111101001.half false true

private def pw1367 := cornerPower qLo qHi (7897/8000:ℚ) (9796705895771,9796705895775) (by decide +kernel)

private def pw1368 := cornerPower qLo qHi (31537/32000:ℚ) (9771648153902,9771648153907) (by decide +kernel)

private def pw1369 := cornerPower qLo qHi (3989/4000:ℚ) (9956448602198,9956448602201) (by decide +kernel)

private def pw1370 := cornerPower qLo qHi (32037/32000:ℚ) (10018332325479,10018332325482) (by decide +kernel)

private def pt346 : CornerPoint qLo qHi := ⟨pw1289,pw983,![pw1367,pw1368,pw1369,pw1370]⟩

private def pw1371 := cornerPower (2-qHi) (2-qLo) (512/505:ℚ) (10057298405635,10057298405639) (by decide +kernel)

private def gap83Cap : ℚ := cornerSeparatedError qHi (505/512:ℚ) (253/256:ℚ) pw1371.cert.values.hi

private theorem gap83 : MomentGapBound criticalQ ((505/512:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentGapBound_rational_separated pw1371 (B:=(505/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111010011 : CornerCheck form profiles criticalQ box_1111111111111010011 :=
  cornerCheck_leaf box_1111111111111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt344 pt345 pt343 pt346 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap83Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_111111111111101001 : CornerCheck form profiles criticalQ box_111111111111101001 :=
  cornerCheck_split box_111111111111101001 false check_1111111111111010010 check_1111111111111010011

private theorem check_11111111111110100 : CornerCheck form profiles criticalQ box_11111111111110100 :=
  cornerCheck_split box_11111111111110100 true check_111111111111101000 check_111111111111101001

private def box_11111111111110101 : RayRectangle := box_1111111111111010.half false true

private def box_111111111111101010 : RayRectangle := box_11111111111110101.half true false

private def pw1372 := cornerPower qLo qHi (252629/256000:ℚ) (9792097916607,9792097916611) (by decide +kernel)

private def pw1373 := cornerPower qLo qHi (252371/256000:ℚ) (9776252579586,9776252579590) (by decide +kernel)

private def pw1374 := cornerPower qLo qHi (254371/256000:ℚ) (9899332250466,9899332250469) (by decide +kernel)

private def pw1375 := cornerPower qLo qHi (257371/256000:ℚ) (10085015030344,10085015030347) (by decide +kernel)

private def pt347 : CornerPoint qLo qHi := ⟨pw1157,pw1234,![pw1372,pw1373,pw1374,pw1375]⟩

private theorem check_111111111111101010 : CornerCheck form profiles criticalQ box_111111111111101010 :=
  cornerCheck_leaf box_111111111111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt342 pt343 pt340 pt347 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap79Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_111111111111101011 : RayRectangle := box_11111111111110101.half true true

private def pw1376 := cornerPower qLo qHi (63283/64000:ℚ) (9823017404242,9823017404246) (by decide +kernel)

private def pw1377 := cornerPower qLo qHi (63217/64000:ℚ) (9806784797572,9806784797576) (by decide +kernel)

private def pw1378 := cornerPower qLo qHi (63717/64000:ℚ) (9930005637054,9930005637057) (by decide +kernel)

private def pw1379 := cornerPower qLo qHi (64217/64000:ℚ) (10053793403601,10053793403605) (by decide +kernel)

private def pt348 : CornerPoint qLo qHi := ⟨pw1157,pw983,![pw1376,pw1377,pw1378,pw1379]⟩

private theorem check_111111111111101011 : CornerCheck form profiles criticalQ box_111111111111101011 :=
  cornerCheck_leaf box_111111111111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt343 pt346 pt347 pt348 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap79Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_11111111111110101 : CornerCheck form profiles criticalQ box_11111111111110101 :=
  cornerCheck_split box_11111111111110101 true check_111111111111101010 check_111111111111101011

private theorem check_1111111111111010 : CornerCheck form profiles criticalQ box_1111111111111010 :=
  cornerCheck_split box_1111111111111010 false check_11111111111110100 check_11111111111110101

private def box_1111111111111011 : RayRectangle := box_111111111111101.half false true

private def box_11111111111110110 : RayRectangle := box_1111111111111011.half true false

private def pw1380 := cornerPower qLo qHi (50697/51200:ℚ) (9844737844655,9844737844659) (by decide +kernel)

private def pw1381 := cornerPower qLo qHi (50703/51200:ℚ) (9846584590667,9846584590671) (by decide +kernel)

private def pw1382 := cornerPower qLo qHi (51703/51200:ℚ) (10156156994781,10156156994785) (by decide +kernel)

private def pt349 : CornerPoint qLo qHi := ⟨pw0,pw1234,![pw1380,pw1381,pw1381,pw1382]⟩

private theorem check_11111111111110110 : CornerCheck form profiles criticalQ box_11111111111110110 :=
  cornerCheck_leaf box_11111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt340 pt347 pt341 pt349 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap71Cap) (ey:=gap74Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private def box_11111111111110111 : RayRectangle := box_1111111111111011.half true true

private def pw1383 := cornerPower qLo qHi (63497/64000:ℚ) (9875718512943,9875718512947) (by decide +kernel)

private def pw1384 := cornerPower qLo qHi (63503/64000:ℚ) (9877197613635,9877197613639) (by decide +kernel)

private def pw1385 := cornerPower qLo qHi (64503/64000:ℚ) (10124854183321,10124854183324) (by decide +kernel)

private def pt350 : CornerPoint qLo qHi := ⟨pw0,pw983,![pw1383,pw1384,pw1384,pw1385]⟩

private theorem check_11111111111110111 : CornerCheck form profiles criticalQ box_11111111111110111 :=
  cornerCheck_leaf box_11111111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt347 pt348 pt349 pt350 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap71Cap) (ey:=gap75Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private theorem check_1111111111111011 : CornerCheck form profiles criticalQ box_1111111111111011 :=
  cornerCheck_split box_1111111111111011 true check_11111111111110110 check_11111111111110111

private theorem check_111111111111101 : CornerCheck form profiles criticalQ box_111111111111101 :=
  cornerCheck_split box_111111111111101 false check_1111111111111010 check_1111111111111011

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_split box_11111111111110 true check_111111111111100 check_111111111111101

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half true false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half false false

private def box_111111111111110000 : RayRectangle := box_11111111111111000.half true false

private def box_1111111111111100000 : RayRectangle := box_111111111111110000.half false false

private def pw1386 := cornerPower qLo qHi (252993/256000:ℚ) (9814469455821,9814469455825) (by decide +kernel)

private def pw1387 := cornerPower qLo qHi (252507/256000:ℚ) (9784603979978,9784603979983) (by decide +kernel)

private def pw1388 := cornerPower qLo qHi (256007/256000:ℚ) (10000433391648,10000433391651) (by decide +kernel)

private def pw1389 := cornerPower qLo qHi (255507/256000:ℚ) (9969494286103,9969494286106) (by decide +kernel)

private def pt351 : CornerPoint qLo qHi := ⟨pw1358,pw1289,![pw1386,pw1387,pw1388,pw1389]⟩

private theorem check_1111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111100000 :=
  cornerCheck_leaf box_1111111111111100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt326 pt334 pt345 pt351 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap82Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_1111111111111100001 : RayRectangle := box_111111111111110000.half false true

private def box_11111111111111000010 : RayRectangle := box_1111111111111100001.half true false

private def pw1390 := cornerPower qLo qHi (505483/512000:ℚ) (9799010185383,9799010185388) (by decide +kernel)

private def pw1391 := cornerPower qLo qHi (504517/512000:ℚ) (9769346241280,9769346241285) (by decide +kernel)

private def pw1392 := cornerPower qLo qHi (511517/512000:ℚ) (9985052233647,9985052233650) (by decide +kernel)

private def pt352 : CornerPoint qLo qHi := ⟨pw1358,pw1358,![pw1390,pw1391,pw1392,pw1392]⟩

private def pw1393 := cornerPower qLo qHi (505911/512000:ℚ) (9812163825084,9812163825088) (by decide +kernel)

private def pw1394 := cornerPower qLo qHi (505089/512000:ℚ) (9786907218701,9786907218705) (by decide +kernel)

private def pw1395 := cornerPower qLo qHi (511089/512000:ℚ) (9971813491576,9971813491579) (by decide +kernel)

private def pw1396 := cornerPower qLo qHi (512089/512000:ℚ) (10002755250666,10002755250669) (by decide +kernel)

private def pt353 : CornerPoint qLo qHi := ⟨pw1289,pw1358,![pw1393,pw1394,pw1395,pw1396]⟩

private theorem check_11111111111111000010 : CornerCheck form profiles criticalQ box_11111111111111000010 :=
  cornerCheck_leaf box_11111111111111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt345 pt352 pt346 pt353 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap83Cap) (ey:=gap82Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private def box_11111111111111000011 : RayRectangle := box_1111111111111100001.half true true

private def pw1397 := cornerPower qLo qHi (253207/256000:ℚ) (9827630747292,9827630747297) (by decide +kernel)

private def pw1398 := cornerPower qLo qHi (252793/256000:ℚ) (9802175069060,9802175069064) (by decide +kernel)

private def pw1399 := cornerPower qLo qHi (255793/256000:ℚ) (9987187123560,9987187123563) (by decide +kernel)

private def pt354 : CornerPoint qLo qHi := ⟨pw1289,pw1289,![pw1397,pw1398,pw1399,pw1399]⟩

private theorem check_11111111111111000011 : CornerCheck form profiles criticalQ box_11111111111111000011 :=
  cornerCheck_leaf box_11111111111111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt352 pt351 pt353 pt354 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap83Cap) (ey:=gap83Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel)

private theorem check_1111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111100001 :=
  cornerCheck_split box_1111111111111100001 true check_11111111111111000010 check_11111111111111000011

private theorem check_111111111111110000 : CornerCheck form profiles criticalQ box_111111111111110000 :=
  cornerCheck_split box_111111111111110000 false check_1111111111111100000 check_1111111111111100001

private def box_111111111111110001 : RayRectangle := box_11111111111111000.half true true

private def box_1111111111111100010 : RayRectangle := box_111111111111110001.half false false

private def pw1400 := cornerPower qLo qHi (31687/32000:ℚ) (9845414970015,9845414970020) (by decide +kernel)

private def pw1401 := cornerPower qLo qHi (63251/64000:ℚ) (9815145812094,9815145812098) (by decide +kernel)

private def pw1402 := cornerPower qLo qHi (32063/32000:ℚ) (10031221912276,10031221912279) (by decide +kernel)

private def pw1403 := cornerPower qLo qHi (63751/64000:ℚ) (9938405261220,9938405261223) (by decide +kernel)

private def pt355 : CornerPoint qLo qHi := ⟨pw1358,pw1157,![pw1400,pw1401,pw1402,pw1403]⟩

private theorem check_1111111111111100010 : CornerCheck form profiles criticalQ box_1111111111111100010 :=
  cornerCheck_leaf box_1111111111111100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt334 pt335 pt351 pt355 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap82Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private def box_1111111111111100011 : RayRectangle := box_111111111111110001.half false true

private def box_11111111111111000110 : RayRectangle := box_1111111111111100011.half true false

private def pw1404 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw1405 := cornerPower qLo qHi (506489/512000:ℚ) (9829937718601,9829937718605) (by decide +kernel)

private def pw1406 := cornerPower qLo qHi (505511/512000:ℚ) (9799870504778,9799870504783) (by decide +kernel)

private def pw1407 := cornerPower qLo qHi (512511/512000:ℚ) (10015823285697,10015823285700) (by decide +kernel)

private def pw1408 := cornerPower qLo qHi (510511/512000:ℚ) (9953945294074,9953945294077) (by decide +kernel)

private def pt356 : CornerPoint qLo qHi := ⟨pw1358,pw1404,![pw1405,pw1406,pw1407,pw1408]⟩

private def pw1409 := cornerPower qLo qHi (506917/512000:ℚ) (9843106658688,9843106658693) (by decide +kernel)

private def pw1410 := cornerPower qLo qHi (506083/512000:ℚ) (9817451701394,9817451701398) (by decide +kernel)

private def pw1411 := cornerPower qLo qHi (512083/512000:ℚ) (10002569494624,10002569494627) (by decide +kernel)

private def pw1412 := cornerPower qLo qHi (511083/512000:ℚ) (9971627947811,9971627947815) (by decide +kernel)

private def pt357 : CornerPoint qLo qHi := ⟨pw1289,pw1404,![pw1409,pw1410,pw1411,pw1412]⟩

private def gap84Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (507/512:ℚ) pw1302.cert.values.hi

private theorem gap84 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentGapBound_rational_separated pw1302 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000110 : CornerCheck form profiles criticalQ box_11111111111111000110 :=
  cornerCheck_leaf box_11111111111111000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt351 pt356 pt354 pt357 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap83Cap) (ey:=gap84Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private def box_11111111111111000111 : RayRectangle := box_1111111111111100011.half true true

private def pw1413 := cornerPower qLo qHi (25371/25600:ℚ) (9858591555569,9858591555573) (by decide +kernel)

private def pw1414 := cornerPower qLo qHi (25329/25600:ℚ) (9832737112122,9832737112126) (by decide +kernel)

private def pw1415 := cornerPower qLo qHi (25629/25600:ℚ) (10017960601246,10017960601249) (by decide +kernel)

private def pw1416 := cornerPower qLo qHi (25529/25600:ℚ) (9956077727076,9956077727079) (by decide +kernel)

private def pt358 : CornerPoint qLo qHi := ⟨pw1289,pw1157,![pw1413,pw1414,pw1415,pw1416]⟩

private def pw1417 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap85Cap : ℚ := cornerSeparatedError qHi (507/512:ℚ) (127/128:ℚ) pw1417.cert.values.hi

private theorem gap85 : MomentGapBound criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentGapBound_rational_separated pw1417 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000111 : CornerCheck form profiles criticalQ box_11111111111111000111 :=
  cornerCheck_leaf box_11111111111111000111 qloPos qBounds.1 qBounds.2 qOne.le
    pt356 pt355 pt357 pt358 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap83Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private theorem check_1111111111111100011 : CornerCheck form profiles criticalQ box_1111111111111100011 :=
  cornerCheck_split box_1111111111111100011 true check_11111111111111000110 check_11111111111111000111

private theorem check_111111111111110001 : CornerCheck form profiles criticalQ box_111111111111110001 :=
  cornerCheck_split box_111111111111110001 false check_1111111111111100010 check_1111111111111100011

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_split box_11111111111111000 true check_111111111111110000 check_111111111111110001

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half false true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half true false

private def box_1111111111111100100 : RayRectangle := box_111111111111110010.half false false

private def box_11111111111111001000 : RayRectangle := box_1111111111111100100.half true false

private def pw1418 := cornerPower qLo qHi (126459/128000:ℚ) (9809858394280,9809858394285) (by decide +kernel)

private def pw1419 := cornerPower qLo qHi (126291/128000:ℚ) (9789210657492,9789210657497) (by decide +kernel)

private def pw1420 := cornerPower qLo qHi (127541/128000:ℚ) (9943223875392,9943223875395) (by decide +kernel)

private def pw1421 := cornerPower qLo qHi (128291/128000:ℚ) (10036057084114,10036057084117) (by decide +kernel)

private def pt359 : CornerPoint qLo qHi := ⟨pw1404,pw983,![pw1418,pw1419,pw1420,pw1421]⟩

private def pw1422 := cornerPower qLo qHi (506339/512000:ℚ) (9825323975835,9825323975840) (by decide +kernel)

private def pw1423 := cornerPower qLo qHi (505661/512000:ℚ) (9804479833329,9804479833333) (by decide +kernel)

private def pw1424 := cornerPower qLo qHi (510661/512000:ℚ) (9958581233097,9958581233100) (by decide +kernel)

private def pw1425 := cornerPower qLo qHi (512661/512000:ℚ) (10020469838604,10020469838607) (by decide +kernel)

private def pt360 : CornerPoint qLo qHi := ⟨pw1404,pw1358,![pw1422,pw1423,pw1424,pw1425]⟩

private theorem check_11111111111111001000 : CornerCheck form profiles criticalQ box_11111111111111001000 :=
  cornerCheck_leaf box_11111111111111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt346 pt353 pt359 pt360 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap82Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private def box_11111111111111001001 : RayRectangle := box_1111111111111100100.half true true

private def pw1426 := cornerPower qLo qHi (253421/256000:ℚ) (9840798547130,9840798547135) (by decide +kernel)

private def pw1427 := cornerPower qLo qHi (253079/256000:ℚ) (9819757790599,9819757790603) (by decide +kernel)

private def pw1428 := cornerPower qLo qHi (255579/256000:ℚ) (9973947336448,9973947336452) (by decide +kernel)

private def pw1429 := cornerPower qLo qHi (256079/256000:ℚ) (10004891536657,10004891536660) (by decide +kernel)

private def pt361 : CornerPoint qLo qHi := ⟨pw1404,pw1289,![pw1426,pw1427,pw1428,pw1429]⟩

private theorem check_11111111111111001001 : CornerCheck form profiles criticalQ box_11111111111111001001 :=
  cornerCheck_leaf box_11111111111111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt353 pt354 pt360 pt361 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap83Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel)

private theorem check_1111111111111100100 : CornerCheck form profiles criticalQ box_1111111111111100100 :=
  cornerCheck_split box_1111111111111100100 true check_11111111111111001000 check_11111111111111001001

private def box_1111111111111100101 : RayRectangle := box_111111111111110010.half false true

private def pw1430 := cornerPower qLo qHi (50727/51200:ℚ) (9853972853053,9853972853057) (by decide +kernel)

private def pw1431 := cornerPower qLo qHi (50673/51200:ℚ) (9837352139138,9837352139142) (by decide +kernel)

private def pw1432 := cornerPower qLo qHi (51073/51200:ℚ) (9960714032565,9960714032568) (by decide +kernel)

private def pw1433 := cornerPower qLo qHi (51273/51200:ℚ) (10022607520025,10022607520028) (by decide +kernel)

private def pt362 : CornerPoint qLo qHi := ⟨pw1157,pw1289,![pw1430,pw1431,pw1432,pw1433]⟩

private theorem check_1111111111111100101 : CornerCheck form profiles criticalQ box_1111111111111100101 :=
  cornerCheck_leaf box_1111111111111100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt359 pt361 pt348 pt362 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap85Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_split box_111111111111110010 false check_1111111111111100100 check_1111111111111100101

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half true true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half false false

private def box_11111111111111001100 : RayRectangle := box_1111111111111100110.half true false

private def pw1434 := cornerPower qLo qHi (101469/102400:ℚ) (9856282104462,9856282104465) (by decide +kernel)

private def pw1435 := cornerPower qLo qHi (101331/102400:ℚ) (9835044525724,9835044525728) (by decide +kernel)

private def pw1436 := cornerPower qLo qHi (102331/102400:ℚ) (9989322181916,9989322181919) (by decide +kernel)

private def pt363 : CornerPoint qLo qHi := ⟨pw1404,pw1404,![pw1434,pw1435,pw1436,pw1436]⟩

private theorem check_11111111111111001100 : CornerCheck form profiles criticalQ box_11111111111111001100 :=
  cornerCheck_leaf box_11111111111111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt354 pt357 pt361 pt363 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap84Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private def box_11111111111111001101 : RayRectangle := box_1111111111111100110.half true true

private def pw1437 := cornerPower qLo qHi (63481/64000:ℚ) (9871774644130,9871774644134) (by decide +kernel)

private def pw1438 := cornerPower qLo qHi (31697/32000:ℚ) (9850340035129,9850340035133) (by decide +kernel)

private def pw1439 := cornerPower qLo qHi (64019/64000:ℚ) (10004705765974,10004705765977) (by decide +kernel)

private def pw1440 := cornerPower qLo qHi (31947/32000:ℚ) (9973761778031,9973761778034) (by decide +kernel)

private def pt364 : CornerPoint qLo qHi := ⟨pw1404,pw1157,![pw1437,pw1438,pw1439,pw1440]⟩

private theorem check_11111111111111001101 : CornerCheck form profiles criticalQ box_11111111111111001101 :=
  cornerCheck_leaf box_11111111111111001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt357 pt358 pt363 pt364 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_split box_1111111111111100110 true check_11111111111111001100 check_11111111111111001101

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half false true

private def box_11111111111111001110 : RayRectangle := box_1111111111111100111.half true false

private def pw1441 := cornerPower qLo qHi (507773/512000:ℚ) (9869464053641,9869464053645) (by decide +kernel)

private def pw1442 := cornerPower qLo qHi (507227/512000:ℚ) (9852648972319,9852648972323) (by decide +kernel)

private def pw1443 := cornerPower qLo qHi (511227/512000:ℚ) (9976081349822,9976081349825) (by decide +kernel)

private def pw1444 := cornerPower qLo qHi (512227/512000:ℚ) (10007027991011,10007027991014) (by decide +kernel)

private def pt365 : CornerPoint qLo qHi := ⟨pw1157,pw1404,![pw1441,pw1442,pw1443,pw1444]⟩

private theorem check_11111111111111001110 : CornerCheck form profiles criticalQ box_11111111111111001110 :=
  cornerCheck_leaf box_11111111111111001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt361 pt363 pt362 pt365 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap85Cap) (ey:=gap84Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private def box_11111111111111001111 : RayRectangle := box_1111111111111100111.half true true

private def box_111111111111110011110 : RayRectangle := box_11111111111111001111.half false false

private def pw1445 := cornerPower qLo qHi (1015/1024:ℚ) (9861055190182,9861055190186) (by decide +kernel)

private def pw1446 := cornerPower qLo qHi (507559/512000:ℚ) (9862872266268,9862872266272) (by decide +kernel)

private def pw1447 := cornerPower qLo qHi (506941/512000:ℚ) (9843845296579,9843845296583) (by decide +kernel)

private def pw1448 := cornerPower qLo qHi (511441/512000:ℚ) (9982700955651,9982700955654) (by decide +kernel)

private def pw1449 := cornerPower qLo qHi (511941/512000:ℚ) (9998173639925,9998173639928) (by decide +kernel)

private def pt366 : CornerPoint qLo qHi := ⟨pw1445,pw1404,![pw1446,pw1447,pw1448,pw1449]⟩

private def pw1450 := cornerPower qLo qHi (254031/256000:ℚ) (9878368626327,9878368626331) (by decide +kernel)

private def pw1451 := cornerPower qLo qHi (253719/256000:ℚ) (9859145853548,9859145853552) (by decide +kernel)

private def pw1452 := cornerPower qLo qHi (255969/256000:ℚ) (9998080777448,9998080777451) (by decide +kernel)

private def pw1453 := cornerPower qLo qHi (255719/256000:ℚ) (9982608146239,9982608146242) (by decide +kernel)

private def pt367 : CornerPoint qLo qHi := ⟨pw1445,pw1157,![pw1450,pw1451,pw1452,pw1453]⟩

private def pw1454 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap86Cap : ℚ := cornerSeparatedError qHi (507/512:ℚ) (1015/1024:ℚ) pw1417.cert.values.hi

private theorem gap86 : MomentGapBound criticalQ ((507/512:ℚ):ℝ) ((1015/1024:ℚ):ℝ) (gap86Cap:ℝ) :=
  momentGapBound_rational_separated pw1417 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011110 : CornerCheck form profiles criticalQ box_111111111111110011110 :=
  cornerCheck_leaf box_111111111111110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt363 pt364 pt366 pt367 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap86Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private def box_111111111111110011111 : RayRectangle := box_11111111111111001111.half false true

private def pw1455 := cornerPower qLo qHi (127069/128000:ℚ) (9884964233424,9884964233428) (by decide +kernel)

private def pw1456 := cornerPower qLo qHi (126931/128000:ℚ) (9867954575672,9867954575676) (by decide +kernel)

private def pw1457 := cornerPower qLo qHi (127931/128000:ℚ) (9991457408704,9991457408707) (by decide +kernel)

private def pt368 : CornerPoint qLo qHi := ⟨pw1157,pw1157,![pw1455,pw1456,pw1457,pw1457]⟩

private def pw1458 := cornerPower (2-qHi) (2-qLo) (1024/1015:ℚ) (10036706357447,10036706357451) (by decide +kernel)

private def gap87Cap : ℚ := cornerSeparatedError qHi (1015/1024:ℚ) (127/128:ℚ) pw1458.cert.values.hi

private theorem gap87 : MomentGapBound criticalQ ((1015/1024:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap87Cap:ℝ) :=
  momentGapBound_rational_separated pw1458 (B:=(1015/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110011111 : CornerCheck form profiles criticalQ box_111111111111110011111 :=
  cornerCheck_leaf box_111111111111110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt366 pt367 pt365 pt368 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap87Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private theorem check_11111111111111001111 : CornerCheck form profiles criticalQ box_11111111111111001111 :=
  cornerCheck_split box_11111111111111001111 false check_111111111111110011110 check_111111111111110011111

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_split box_1111111111111100111 true check_11111111111111001110 check_11111111111111001111

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 false check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 true check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 false check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half true true

private def box_11111111111111010 : RayRectangle := box_1111111111111101.half false false

private def box_111111111111110100 : RayRectangle := box_11111111111111010.half true false

private def box_1111111111111101000 : RayRectangle := box_111111111111110100.half true false

private def pw1459 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw1460 := cornerPower qLo qHi (507067/512000:ℚ) (9847723481099,9847723481103) (by decide +kernel)

private def pw1461 := cornerPower qLo qHi (505933/512000:ℚ) (9812840122712,9812840122716) (by decide +kernel)

private def pw1462 := cornerPower qLo qHi (513933/512000:ℚ) (10059904566747,10059904566751) (by decide +kernel)

private def pw1463 := cornerPower qLo qHi (508933/512000:ℚ) (9905223512642,9905223512645) (by decide +kernel)

private def pt369 : CornerPoint qLo qHi := ⟨pw983,pw1459,![pw1460,pw1461,pw1462,pw1463]⟩

private def pw1464 := cornerPower qLo qHi (507923/512000:ℚ) (9874085434235,9874085434239) (by decide +kernel)

private def pw1465 := cornerPower qLo qHi (507077/512000:ℚ) (9848031297669,9848031297673) (by decide +kernel)

private def pw1466 := cornerPower qLo qHi (513077/512000:ℚ) (10033360439910,10033360439913) (by decide +kernel)

private def pw1467 := cornerPower qLo qHi (510077/512000:ℚ) (9940536465013,9940536465016) (by decide +kernel)

private def pt370 : CornerPoint qLo qHi := ⟨pw1289,pw1459,![pw1464,pw1465,pw1466,pw1467]⟩

private def gap88Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (509/512:ℚ) pw1169.cert.values.hi

private theorem gap88 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap88Cap:ℝ) :=
  momentGapBound_rational_separated pw1169 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101000 : CornerCheck form profiles criticalQ box_1111111111111101000 :=
  cornerCheck_leaf box_1111111111111101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt335 pt369 pt358 pt370 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap78Cap) (ey:=gap88Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel)

private def box_1111111111111101001 : RayRectangle := box_111111111111110100.half true true

private def pw1468 := cornerPower qLo qHi (254213/256000:ℚ) (9889588290996,9889588290999) (by decide +kernel)

private def pw1469 := cornerPower qLo qHi (253787/256000:ℚ) (9863334254465,9863334254469) (by decide +kernel)

private def pw1470 := cornerPower qLo qHi (256787/256000:ℚ) (10048769007105,10048769007108) (by decide +kernel)

private def pw1471 := cornerPower qLo qHi (254787/256000:ℚ) (9925004165289,9925004165292) (by decide +kernel)

private def pt371 : CornerPoint qLo qHi := ⟨pw1289,pw1326,![pw1468,pw1469,pw1470,pw1471]⟩

private def pw1472 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap89Cap : ℚ := cornerSeparatedError qHi (509/512:ℚ) (255/256:ℚ) pw1472.cert.values.hi

private theorem gap89 : MomentGapBound criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap89Cap:ℝ) :=
  momentGapBound_rational_separated pw1472 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101001 : CornerCheck form profiles criticalQ box_1111111111111101001 :=
  cornerCheck_leaf box_1111111111111101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt369 pt337 pt370 pt371 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap78Cap) (ey:=gap89Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel)

private theorem check_111111111111110100 : CornerCheck form profiles criticalQ box_111111111111110100 :=
  cornerCheck_split box_111111111111110100 true check_1111111111111101000 check_1111111111111101001

private def box_111111111111110101 : RayRectangle := box_11111111111111010.half true true

private def pw1473 := cornerPower qLo qHi (63679/64000:ℚ) (9920620924052,9920620924056) (by decide +kernel)

private def pw1474 := cornerPower qLo qHi (63571/64000:ℚ) (9893966467544,9893966467548) (by decide +kernel)

private def pw1475 := cornerPower qLo qHi (64321/64000:ℚ) (10079612313064,10079612313067) (by decide +kernel)

private def pt372 : CornerPoint qLo qHi := ⟨pw1289,pw0,![pw1473,pw1474,pw1475,pw1474]⟩

private theorem check_111111111111110101 : CornerCheck form profiles criticalQ box_111111111111110101 :=
  cornerCheck_leaf box_111111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt337 pt338 pt371 pt372 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap78Cap) (ey:=gap81Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel)

private theorem check_11111111111111010 : CornerCheck form profiles criticalQ box_11111111111111010 :=
  cornerCheck_split box_11111111111111010 true check_111111111111110100 check_111111111111110101

private def box_11111111111111011 : RayRectangle := box_1111111111111101.half false true

private def box_111111111111110110 : RayRectangle := box_11111111111111011.half true false

private def box_1111111111111101100 : RayRectangle := box_111111111111110110.half false false

private def box_11111111111111011000 : RayRectangle := box_1111111111111101100.half true false

private def pw1476 := cornerPower qLo qHi (508351/512000:ℚ) (9887276162442,9887276162446) (by decide +kernel)

private def pw1477 := cornerPower qLo qHi (507649/512000:ℚ) (9865644315244,9865644315248) (by decide +kernel)

private def pw1478 := cornerPower qLo qHi (512649/512000:ℚ) (10020098085101,10020098085105) (by decide +kernel)

private def pw1479 := cornerPower qLo qHi (510649/512000:ℚ) (9958210328658,9958210328661) (by decide +kernel)

private def pt373 : CornerPoint qLo qHi := ⟨pw1404,pw1459,![pw1476,pw1477,pw1478,pw1479]⟩

private theorem check_11111111111111011000 : CornerCheck form profiles criticalQ box_11111111111111011000 :=
  cornerCheck_leaf box_11111111111111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt358 pt370 pt364 pt373 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap88Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel)

private def box_11111111111111011001 : RayRectangle := box_1111111111111101100.half true true

private def pw1480 := cornerPower qLo qHi (254427/256000:ℚ) (9902786655710,9902786655714) (by decide +kernel)

private def pw1481 := cornerPower qLo qHi (254073/256000:ℚ) (9880957362504,9880957362508) (by decide +kernel)

private def pw1482 := cornerPower qLo qHi (256573/256000:ℚ) (10035499135784,10035499135787) (by decide +kernel)

private def pw1483 := cornerPower qLo qHi (255073/256000:ℚ) (9942667837455,9942667837458) (by decide +kernel)

private def pt374 : CornerPoint qLo qHi := ⟨pw1404,pw1326,![pw1480,pw1481,pw1482,pw1483]⟩

private theorem check_11111111111111011001 : CornerCheck form profiles criticalQ box_11111111111111011001 :=
  cornerCheck_leaf box_11111111111111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt370 pt371 pt373 pt374 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap84Cap) (ey:=gap89Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel)

private theorem check_1111111111111101100 : CornerCheck form profiles criticalQ box_1111111111111101100 :=
  cornerCheck_split box_1111111111111101100 true check_11111111111111011000 check_11111111111111011001

private def box_1111111111111101101 : RayRectangle := box_111111111111110110.half false true

private def box_11111111111111011010 : RayRectangle := box_1111111111111101101.half true false

private def box_111111111111110110100 : RayRectangle := box_11111111111111011010.half false false

private def pw1484 := cornerPower qLo qHi (101713/102400:ℚ) (9893873963461,9893873963465) (by decide +kernel)

private def pw1485 := cornerPower qLo qHi (101587/102400:ℚ) (9874455179176,9874455179180) (by decide +kernel)

private def pw1486 := cornerPower qLo qHi (102487/102400:ℚ) (10013469335830,10013469335833) (by decide +kernel)

private def pw1487 := cornerPower qLo qHi (102187/102400:ℚ) (9967051604985,9967051604989) (by decide +kernel)

private def pt375 : CornerPoint qLo qHi := ⟨pw1445,pw1459,![pw1484,pw1485,pw1486,pw1487]⟩

private theorem check_111111111111110110100 : CornerCheck form profiles criticalQ box_111111111111110110100 :=
  cornerCheck_leaf box_111111111111110110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt364 pt373 pt367 pt375 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap86Cap) (ey:=gap88Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap86) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel)

private def box_111111111111110110101 : RayRectangle := box_11111111111111011010.half false true

private def pw1488 := cornerPower qLo qHi (508779/512000:ℚ) (9900473388712,9900473388715) (by decide +kernel)

private def pw1489 := cornerPower qLo qHi (508221/512000:ℚ) (9883268945633,9883268945637) (by decide +kernel)

private def pw1490 := cornerPower qLo qHi (512221/512000:ℚ) (10006842205688,10006842205692) (by decide +kernel)

private def pw1491 := cornerPower qLo qHi (511221/512000:ℚ) (9975895776753,9975895776756) (by decide +kernel)

private def pt376 : CornerPoint qLo qHi := ⟨pw1157,pw1459,![pw1488,pw1489,pw1490,pw1491]⟩

private theorem check_111111111111110110101 : CornerCheck form profiles criticalQ box_111111111111110110101 :=
  cornerCheck_leaf box_111111111111110110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt367 pt375 pt368 pt376 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap87Cap) (ey:=gap88Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap87) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap88) hp (by decide +kernel)

private theorem check_11111111111111011010 : CornerCheck form profiles criticalQ box_11111111111111011010 :=
  cornerCheck_split box_11111111111111011010 false check_111111111111110110100 check_111111111111110110101

private def box_11111111111111011011 : RayRectangle := box_1111111111111101101.half true true

private def pw1492 := cornerPower qLo qHi (254641/256000:ℚ) (9915991515821,9915991515824) (by decide +kernel)

private def pw1493 := cornerPower qLo qHi (254359/256000:ℚ) (9898592078642,9898592078646) (by decide +kernel)

private def pw1494 := cornerPower qLo qHi (256359/256000:ℚ) (10022235737254,10022235737257) (by decide +kernel)

private def pw1495 := cornerPower qLo qHi (255359/256000:ℚ) (9960343098810,9960343098813) (by decide +kernel)

private def pt377 : CornerPoint qLo qHi := ⟨pw1157,pw1326,![pw1492,pw1493,pw1494,pw1495]⟩

private theorem check_11111111111111011011 : CornerCheck form profiles criticalQ box_11111111111111011011 :=
  cornerCheck_leaf box_11111111111111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt373 pt374 pt376 pt377 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap85Cap) (ey:=gap89Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap89) hp (by decide +kernel)

private theorem check_1111111111111101101 : CornerCheck form profiles criticalQ box_1111111111111101101 :=
  cornerCheck_split box_1111111111111101101 true check_11111111111111011010 check_11111111111111011011

private theorem check_111111111111110110 : CornerCheck form profiles criticalQ box_111111111111110110 :=
  cornerCheck_split box_111111111111110110 false check_1111111111111101100 check_1111111111111101101

private def box_111111111111110111 : RayRectangle := box_11111111111111011.half true true

private def box_1111111111111101110 : RayRectangle := box_111111111111110111.half true false

private def pw1496 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw1497 := cornerPower qLo qHi (508929/512000:ℚ) (9905100122162,9905100122166) (by decide +kernel)

private def pw1498 := cornerPower qLo qHi (508071/512000:ℚ) (9878645978943,9878645978947) (by decide +kernel)

private def pw1499 := cornerPower qLo qHi (514071/512000:ℚ) (10064186299323,10064186299327) (by decide +kernel)

private def pw1500 := cornerPower qLo qHi (509071/512000:ℚ) (9909480831574,9909480831577) (by decide +kernel)

private def pt378 : CornerPoint qLo qHi := ⟨pw1289,pw1496,![pw1497,pw1498,pw1499,pw1500]⟩

private def pw1501 := cornerPower qLo qHi (101957/102400:ℚ) (9931518611072,9931518611076) (by decide +kernel)

private def pw1502 := cornerPower qLo qHi (101843/102400:ℚ) (9913923971146,9913923971149) (by decide +kernel)

private def pw1503 := cornerPower qLo qHi (102643/102400:ℚ) (10037637999886,10037637999890) (by decide +kernel)

private def pw1504 := cornerPower qLo qHi (102043/102400:ℚ) (9944799378536,9944799378539) (by decide +kernel)

private def pt379 : CornerPoint qLo qHi := ⟨pw1157,pw1496,![pw1501,pw1502,pw1503,pw1504]⟩

private def gap90Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (511/512:ℚ) pw1338.cert.values.hi

private theorem gap90 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap90Cap:ℝ) :=
  momentGapBound_rational_separated pw1338 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101110 : CornerCheck form profiles criticalQ box_1111111111111101110 :=
  cornerCheck_leaf box_1111111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt371 pt378 pt377 pt379 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap79Cap) (ey:=gap90Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap90) hp (by decide +kernel)

private def box_1111111111111101111 : RayRectangle := box_111111111111110111.half true true

private def pw1505 := cornerPower qLo qHi (31893/32000:ℚ) (9947054670793,9947054670796) (by decide +kernel)

private def pw1506 := cornerPower qLo qHi (31857/32000:ℚ) (9929264619594,9929264619598) (by decide +kernel)

private def pw1507 := cornerPower qLo qHi (32107/32000:ℚ) (10053048990075,10053048990078) (by decide +kernel)

private def pt380 : CornerPoint qLo qHi := ⟨pw1157,pw0,![pw1505,pw1506,pw1507,pw1506]⟩

private def pw1508 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap91Cap : ℚ := cornerSeparatedError qHi (511/512:ℚ) (1:ℚ) pw1508.cert.values.hi

private theorem gap91 : MomentGapBound criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap91Cap:ℝ) :=
  momentGapBound_rational_separated pw1508 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101111 : CornerCheck form profiles criticalQ box_1111111111111101111 :=
  cornerCheck_leaf box_1111111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt378 pt372 pt379 pt380 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap79Cap) (ey:=gap91Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap91) hp (by decide +kernel)

private theorem check_111111111111110111 : CornerCheck form profiles criticalQ box_111111111111110111 :=
  cornerCheck_split box_111111111111110111 true check_1111111111111101110 check_1111111111111101111

private theorem check_11111111111111011 : CornerCheck form profiles criticalQ box_11111111111111011 :=
  cornerCheck_split box_11111111111111011 true check_111111111111110110 check_111111111111110111

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_split box_1111111111111101 false check_11111111111111010 check_11111111111111011

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 true check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def box_11111111111111100 : RayRectangle := box_1111111111111110.half false false

private def box_111111111111111000 : RayRectangle := box_11111111111111100.half true false

private def pw1509 := cornerPower qLo qHi (6339/6400:ℚ) (9849354949383,9849354949387) (by decide +kernel)

private def pw1510 := cornerPower qLo qHi (99/100:ℚ) (9841967965352,9841967965356) (by decide +kernel)

private def pw1511 := cornerPower qLo qHi (6361/6400:ℚ) (9903588634827,9903588634831) (by decide +kernel)

private def pw1512 := cornerPower qLo qHi (1609/1600:ℚ) (10089300703766,10089300703770) (by decide +kernel)

private def pt381 : CornerPoint qLo qHi := ⟨pw1326,pw983,![pw1509,pw1510,pw1511,pw1512]⟩

private def pw1513 := cornerPower qLo qHi (254063/256000:ℚ) (9880340974041,9880340974044) (by decide +kernel)

private def pw1514 := cornerPower qLo qHi (253937/256000:ℚ) (9872575695428,9872575695432) (by decide +kernel)

private def pw1515 := cornerPower qLo qHi (254937/256000:ℚ) (9934266883504,9934266883507) (by decide +kernel)

private def pw1516 := cornerPower qLo qHi (256937/256000:ℚ) (10058074176150,10058074176153) (by decide +kernel)

private def pt382 : CornerPoint qLo qHi := ⟨pw1326,pw1289,![pw1513,pw1514,pw1515,pw1516]⟩

private theorem check_111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111000 :=
  cornerCheck_leaf box_111111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt348 pt362 pt381 pt382 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap80Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_111111111111111001 : RayRectangle := box_11111111111111100.half true true

private def box_1111111111111110010 : RayRectangle := box_111111111111111001.half false false

private def box_11111111111111100100 : RayRectangle := box_1111111111111110010.half true false

private def pw1517 := cornerPower qLo qHi (253849/256000:ℚ) (9867153662782,9867153662786) (by decide +kernel)

private def pw1518 := cornerPower qLo qHi (253651/256000:ℚ) (9854958109228,9854958109232) (by decide +kernel)

private def pw1519 := cornerPower qLo qHi (255151/256000:ℚ) (9947487214165,9947487214168) (by decide +kernel)

private def pw1520 := cornerPower qLo qHi (256651/256000:ℚ) (10040335068306,10040335068310) (by decide +kernel)

private def pt383 : CornerPoint qLo qHi := ⟨pw1459,pw1289,![pw1517,pw1518,pw1519,pw1520]⟩

private def pw1521 := cornerPower qLo qHi (508201/512000:ℚ) (9882652503953,9882652503956) (by decide +kernel)

private def pw1522 := cornerPower qLo qHi (507799/512000:ℚ) (9870265035738,9870265035742) (by decide +kernel)

private def pw1523 := cornerPower qLo qHi (510799/512000:ℚ) (9962847000593,9962847000596) (by decide +kernel)

private def pw1524 := cornerPower qLo qHi (512799/512000:ℚ) (10024745369732,10024745369735) (by decide +kernel)

private def pt384 : CornerPoint qLo qHi := ⟨pw1459,pw1404,![pw1521,pw1522,pw1523,pw1524]⟩

private theorem check_11111111111111100100 : CornerCheck form profiles criticalQ box_11111111111111100100 :=
  cornerCheck_leaf box_11111111111111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt362 pt365 pt383 pt384 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap88Cap) (ey:=gap84Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap88) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private def box_11111111111111100101 : RayRectangle := box_1111111111111110010.half true true

private def box_111111111111111001010 : RayRectangle := box_11111111111111100101.half false false

private def pw1525 := cornerPower qLo qHi (1017/1024:ℚ) (9891869786718,9891869786722) (by decide +kernel)

private def pw1526 := cornerPower qLo qHi (507987/512000:ℚ) (9876057466298,9876057466302) (by decide +kernel)

private def pw1527 := cornerPower qLo qHi (507513/512000:ℚ) (9861455552265,9861455552269) (by decide +kernel)

private def pw1528 := cornerPower qLo qHi (511013/512000:ℚ) (9969463364708,9969463364711) (by decide +kernel)

private def pw1529 := cornerPower qLo qHi (512513/512000:ℚ) (10015885234504,10015885234507) (by decide +kernel)

private def pt385 : CornerPoint qLo qHi := ⟨pw1525,pw1404,![pw1526,pw1527,pw1528,pw1529]⟩

private def pw1530 := cornerPower qLo qHi (50849/51200:ℚ) (9891561465135,9891561465139) (by decide +kernel)

private def pw1531 := cornerPower qLo qHi (50801/51200:ℚ) (9876766200822,9876766200825) (by decide +kernel)

private def pw1532 := cornerPower qLo qHi (51151/51200:ℚ) (9984835660023,9984835660026) (by decide +kernel)

private def pw1533 := cornerPower qLo qHi (51201/51200:ℚ) (10000309564755,10000309564758) (by decide +kernel)

private def pt386 : CornerPoint qLo qHi := ⟨pw1525,pw1157,![pw1530,pw1531,pw1532,pw1533]⟩

private def gap92Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1017/1024:ℚ) pw1169.cert.values.hi

private theorem gap92 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1017/1024:ℚ):ℝ) (gap92Cap:ℝ) :=
  momentGapBound_rational_separated pw1169 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111001010 : CornerCheck form profiles criticalQ box_111111111111111001010 :=
  cornerCheck_leaf box_111111111111111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt365 pt368 pt385 pt386 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap92Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap92) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private def box_111111111111111001011 : RayRectangle := box_11111111111111100101.half false true

private def pw1534 := cornerPower qLo qHi (15897/16000:ℚ) (9898160321178,9898160321182) (by decide +kernel)

private def pw1535 := cornerPower qLo qHi (63537/64000:ℚ) (9885580728318,9885580728322) (by decide +kernel)

private def pw1536 := cornerPower qLo qHi (7989/8000:ℚ) (9978215531686,9978215531689) (by decide +kernel)

private def pw1537 := cornerPower qLo qHi (64037/64000:ℚ) (10009164613721,10009164613724) (by decide +kernel)

private def pt387 : CornerPoint qLo qHi := ⟨pw1459,pw1157,![pw1534,pw1535,pw1536,pw1537]⟩

private def pw1538 := cornerPower (2-qHi) (2-qLo) (1024/1017:ℚ) (10028509684893,10028509684897) (by decide +kernel)

private def gap93Cap : ℚ := cornerSeparatedError qHi (1017/1024:ℚ) (509/512:ℚ) pw1538.cert.values.hi

private theorem gap93 : MomentGapBound criticalQ ((1017/1024:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap93Cap:ℝ) :=
  momentGapBound_rational_separated pw1538 (B:=(1017/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111001011 : CornerCheck form profiles criticalQ box_111111111111111001011 :=
  cornerCheck_leaf box_111111111111111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt385 pt386 pt384 pt387 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap93Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap93) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private theorem check_11111111111111100101 : CornerCheck form profiles criticalQ box_11111111111111100101 :=
  cornerCheck_split box_11111111111111100101 false check_111111111111111001010 check_111111111111111001011

private theorem check_1111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111110010 :=
  cornerCheck_split box_1111111111111110010 true check_11111111111111100100 check_11111111111111100101

private def box_1111111111111110011 : RayRectangle := box_111111111111111001.half false true

private def box_11111111111111100110 : RayRectangle := box_1111111111111110011.half true false

private def pw1539 := cornerPower qLo qHi (508629/512000:ℚ) (9895847453122,9895847453126) (by decide +kernel)

private def pw1540 := cornerPower qLo qHi (508371/512000:ℚ) (9887892710547,9887892710551) (by decide +kernel)

private def pw1541 := cornerPower qLo qHi (510371/512000:ℚ) (9949619136483,9949619136486) (by decide +kernel)

private def pw1542 := cornerPower qLo qHi (513371/512000:ℚ) (10042474312720,10042474312723) (by decide +kernel)

private def pt388 : CornerPoint qLo qHi := ⟨pw1326,pw1404,![pw1539,pw1540,pw1541,pw1542]⟩

private theorem check_11111111111111100110 : CornerCheck form profiles criticalQ box_11111111111111100110 :=
  cornerCheck_leaf box_11111111111111100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt383 pt384 pt382 pt388 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap89Cap) (ey:=gap84Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private def box_11111111111111100111 : RayRectangle := box_1111111111111110011.half true true

private def pw1543 := cornerPower qLo qHi (127283/128000:ℚ) (9911362905123,9911362905126) (by decide +kernel)

private def pw1544 := cornerPower qLo qHi (127217/128000:ℚ) (9903218487641,9903218487645) (by decide +kernel)

private def pw1545 := cornerPower qLo qHi (127717/128000:ℚ) (9964980137170,9964980137173) (by decide +kernel)

private def pw1546 := cornerPower qLo qHi (128217/128000:ℚ) (10026883387716,10026883387719) (by decide +kernel)

private def pt389 : CornerPoint qLo qHi := ⟨pw1326,pw1157,![pw1543,pw1544,pw1545,pw1546]⟩

private theorem check_11111111111111100111 : CornerCheck form profiles criticalQ box_11111111111111100111 :=
  cornerCheck_leaf box_11111111111111100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt384 pt387 pt388 pt389 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap89Cap) (ey:=gap85Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap89) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private theorem check_1111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111110011 :=
  cornerCheck_split box_1111111111111110011 true check_11111111111111100110 check_11111111111111100111

private theorem check_111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111001 :=
  cornerCheck_split box_111111111111111001 false check_1111111111111110010 check_1111111111111110011

private theorem check_11111111111111100 : CornerCheck form profiles criticalQ box_11111111111111100 :=
  cornerCheck_split box_11111111111111100 true check_111111111111111000 check_111111111111111001

private def box_11111111111111101 : RayRectangle := box_1111111111111110.half false true

private def box_111111111111111010 : RayRectangle := box_11111111111111101.half true false

private def pw1547 := cornerPower qLo qHi (254491/256000:ℚ) (9906735092056,9906735092060) (by decide +kernel)

private def pw1548 := cornerPower qLo qHi (254509/256000:ℚ) (9907845694443,9907845694446) (by decide +kernel)

private def pw1549 := cornerPower qLo qHi (257509/256000:ℚ) (10093587049165,10093587049169) (by decide +kernel)

private def pt390 : CornerPoint qLo qHi := ⟨pw0,pw1289,![pw1547,pw1548,pw1548,pw1549]⟩

private theorem check_111111111111111010 : CornerCheck form profiles criticalQ box_111111111111111010 :=
  cornerCheck_leaf box_111111111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt381 pt382 pt350 pt390 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap81Cap) (ey:=gap78Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_111111111111111011 : RayRectangle := box_11111111111111101.half true true

private def box_1111111111111110110 : RayRectangle := box_111111111111111011.half false false

private def pw1550 := cornerPower qLo qHi (254277/256000:ℚ) (9893534784555,9893534784559) (by decide +kernel)

private def pw1551 := cornerPower qLo qHi (254223/256000:ℚ) (9890204892308,9890204892311) (by decide +kernel)

private def pw1552 := cornerPower qLo qHi (254723/256000:ℚ) (9921053042842,9921053042846) (by decide +kernel)

private def pw1553 := cornerPower qLo qHi (257223/256000:ℚ) (10075824838214,10075824838218) (by decide +kernel)

private def pt391 : CornerPoint qLo qHi := ⟨pw1496,pw1289,![pw1550,pw1551,pw1552,pw1553]⟩

private def pw1554 := cornerPower qLo qHi (12739/12800:ℚ) (9924571982991,9924571982994) (by decide +kernel)

private def pw1555 := cornerPower qLo qHi (12761/12800:ℚ) (9951751227410,9951751227413) (by decide +kernel)

private def pw1556 := cornerPower qLo qHi (3209/3200:ℚ) (10044613725332,10044613725335) (by decide +kernel)

private def pt392 : CornerPoint qLo qHi := ⟨pw1496,pw1157,![pw1554,pw9,pw1555,pw1556]⟩

private theorem check_1111111111111110110 : CornerCheck form profiles criticalQ box_1111111111111110110 :=
  cornerCheck_leaf box_1111111111111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt382 pt389 pt391 pt392 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap90Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap90) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private def box_1111111111111110111 : RayRectangle := box_111111111111111011.half false true

private def pw1557 := cornerPower qLo qHi (127497/128000:ℚ) (9937787552518,9937787552521) (by decide +kernel)

private def pw1558 := cornerPower qLo qHi (127503/128000:ℚ) (9938528804661,9938528804664) (by decide +kernel)

private def pw1559 := cornerPower qLo qHi (128503/128000:ℚ) (10062355621221,10062355621225) (by decide +kernel)

private def pt393 : CornerPoint qLo qHi := ⟨pw0,pw1157,![pw1557,pw1558,pw1558,pw1559]⟩

private theorem check_1111111111111110111 : CornerCheck form profiles criticalQ box_1111111111111110111 :=
  cornerCheck_leaf box_1111111111111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt391 pt392 pt390 pt393 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap91Cap) (ey:=gap79Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap91) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private theorem check_111111111111111011 : CornerCheck form profiles criticalQ box_111111111111111011 :=
  cornerCheck_split box_111111111111111011 false check_1111111111111110110 check_1111111111111110111

private theorem check_11111111111111101 : CornerCheck form profiles criticalQ box_11111111111111101 :=
  cornerCheck_split box_11111111111111101 true check_111111111111111010 check_111111111111111011

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_split box_1111111111111110 false check_11111111111111100 check_11111111111111101

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 true check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 false check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 true check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 false check_1111111111110 check_1111111111111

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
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

end HlawkaHalfDirectBox11Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfDirectBox11Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox11Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

