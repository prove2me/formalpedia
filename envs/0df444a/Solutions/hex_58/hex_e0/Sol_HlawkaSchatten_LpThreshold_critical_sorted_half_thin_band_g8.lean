-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:38.256047+00:00
-- url     : https://prove2.me/submissions/8e2ba7bc-0b7b-4521-af91-d6daaab301e2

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
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox00111Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(191987/200000:ℚ), (126471/200000:ℚ), (-59229/100000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (77/200:ℚ), (19/200:ℚ), (3/100:ℚ)] ![(2491987/20000000:ℚ), (8226471/20000000:ℚ), (4640771/10000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)] ![(2491987/20000000:ℚ), (8026471/20000000:ℚ), (4740771/10000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)] ![(2041987/20000000:ℚ), (8676471/20000000:ℚ), (4640771/10000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(1841987/20000000:ℚ), (8676471/20000000:ℚ), (4740771/10000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (77/200:ℚ), (17/200:ℚ), (3/100:ℚ)] ![(23/200:ℚ), (83/200:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)] ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)] ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)]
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

private def diagRadius : ℚ := (1/512:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def box_00000 : RayRectangle := box_0000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (191987/200000:ℚ) (9372467890284,9372467890291) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (208013/200000:ℚ) (10642415828094,10642415828101) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (608719/800000:ℚ) (6484963561023,6484963561045) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (791281/800000:ℚ) (9827810376283,9827810376288) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (808719/800000:ℚ) (10173290916827,10173290916831) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (694419/800000:ℚ) (7990517441591,7990517441606) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (505581/800000:ℚ) (4831902633433,4831902633460) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (1094419/800000:ℚ) (16432487533435,16432487533493) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (53519/80000:ℚ) (5288032085135,5288032085160) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (46481/80000:ℚ) (4229050023951,4229050023978) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (73519/80000:ℚ) (8746757750288,8746757750298) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (93519/80000:ℚ) (12807845992993,12807845993018) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private theorem check_00000 : CornerCheck form profiles criticalQ box_00000 :=
  cornerCheck_sharp box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00001 : RayRectangle := box_0000.half true true

private def pw23 := cornerPower qLo qHi (44949/80000:ℚ) (4010264461168,4010264461195) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (75051/80000:ℚ) (9037398580633,9037398580643) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (84949/80000:ℚ) (10998089570268,10998089570278) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (375961/800000:ℚ) (3021454093680,3021454093707) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (424039/800000:ℚ) (3656376459452,3656376459480) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (775961/800000:ℚ) (9527941885605,9527941885611) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw26,pw27,pw28,pw28]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_sharp box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 true check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half false true

private def box_00010 : RayRectangle := box_0001.half false false

private def pw33 := cornerPower qLo qHi (1315309/1600000:ℚ) (7330474179754,7330474179773) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (684691/1600000:ℚ) (2604609511739,2604609511765) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2515309/1600000:ℚ) (20483291304814,20483291304916) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw33,pw34,pw33,pw35]⟩

private def pw36 := cornerPower qLo qHi (678393/1600000:ℚ) (2566739260731,2566739260757) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (521607/1600000:ℚ) (1692300129708,1692300129731) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (1478393/1600000:ℚ) (8822427587689,8822427587699) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (1878393/1600000:ℚ) (12894923082613,12894923082638) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw40.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (64/101:ℚ) (8274921621694,8274921621737) (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_sharp box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt5 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw42,pw43,pw44] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half false true

private def pw45 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (62089/80000:ℚ) (6691673499611,6691673499632) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (17911/80000:ℚ) (932871189652,932871189669) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (142089/80000:ℚ) (24854288846233,24854288846388) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw46,pw47,pw46,pw48]⟩

private def pw49 := cornerPower qLo qHi (9451/25000:ℚ) (2139997090553,2139997090579) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (3049/25000:ℚ) (356195862156,356195862167) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (21951/25000:ℚ) (8137149316949,8137149316963) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (34451/25000:ℚ) (16623588072866,16623588072926) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw45,pw7,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/57:ℚ) (7869366531100,7869366531151) (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_sharp box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap4Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 false check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw57 := cornerPower qLo qHi (290261/800000:ℚ) (2005113452533,2005113452558) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (709739/800000:ℚ) (8271717859593,8271717859607) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (890261/800000:ℚ) (11846379112260,11846379112276) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw57,pw58,pw59,pw57]⟩

private def pw60 := cornerPower qLo qHi (54183/200000:ℚ) (1262006684538,1262006684559) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (95817/200000:ℚ) (3115056392679,3115056392706) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (204183/200000:ℚ) (10333516918132,10333516918137) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (154183/200000:ℚ) (6620785735912,6620785735934) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt5 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw65,pw66,pw43] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw67 := cornerPower qLo qHi (16379/100000:ℚ) (568427349530,568427349544) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (83621/100000:ℚ) (7531348663732,7531348663749) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (116379/100000:ℚ) (12717706680944,12717706680968) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw67,pw68,pw69,pw67]⟩

private def pw70 := cornerPower qLo qHi (57503/800000:ℚ) (154082988946,154082988953) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (342497/800000:ℚ) (2606436626507,2606436626534) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (857503/800000:ℚ) (11162969610222,11162969610233) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (457503/800000:ℚ) (4124163519122,4124163519150) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw45,![pw70,pw71,pw72,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_sharp box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw75,pw32,pw76] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw77 := cornerPower qLo qHi (71987/320000:ℚ) (939959819032,939959819050) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (88013/320000:ℚ) (1292602595066,1292602595087) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (311987/320000:ℚ) (9606032391637,9606032391642) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw77,pw78,pw79,pw79]⟩

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_sharp box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt11 pt7 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw81,pw82,pw83] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def box_0011010 : RayRectangle := box_001101.half false false

private def pw84 := cornerPower qLo qHi (1283257/3200000:ℚ) (2349791280691,2349791280717) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (716743/3200000:ℚ) (933496588663,933496588681) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2883257/3200000:ℚ) (8477232601175,8477232601188) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (4083257/3200000:ℚ) (14715633348008,14715633348049) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (646341/3200000:ℚ) (792401225298,792401225315) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (553659/3200000:ℚ) (620019005620,620019005635) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3046341/3200000:ℚ) (9249686916541,9249686916548) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3446341/3200000:ℚ) (11247316014798,11247316014810) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw93.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw95 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_sharp box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw94,pw43,pw95] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half false true

private def pw96 := cornerPower qLo qHi (143203/800000:ℚ) (654356607222,654356607237) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (56797/800000:ℚ) (151095386083,151095386090) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (743203/800000:ℚ) (8898337720920,8898337720930) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (943203/800000:ℚ) (12982217734473,12982217734499) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw96,pw97,pw98,pw99]⟩

private def gap6Cap : ℚ := 4*(pw92.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw92 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw102 := cornerPower (2-qHi) (2-qLo) (64/89:ℚ) (8720923285107,8720923285141) (by decide +kernel)

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_sharp box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt9 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw101,pw65,pw102] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 false check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw103 := cornerPower qLo qHi (54847/320000:ℚ) (610834164915,610834164930) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (145153/320000:ℚ) (2856566866173,2856566866200) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (334847/320000:ℚ) (10745289215606,10745289215614) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (214847/320000:ℚ) (5318249442306,5318249442332) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (100353/800000:ℚ) (372444700491,372444700503) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (199647/800000:ℚ) (1108004428520,1108004428539) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (800353/800000:ℚ) (10006994549559,10006994549562) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (700353/800000:ℚ) (8099010676362,8099010676377) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw107,pw108,pw109,pw110]⟩

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_sharp box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt14 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw80,pw20,pw43] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw112 := cornerPower qLo qHi (41477/1600000:ℚ) (30602291076,30602291080) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (358523/1600000:ℚ) (934122142348,934122142366) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1641477/1600000:ℚ) (10413975980662,10413975980668) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (1241477/1600000:ℚ) (6689085759214,6689085759235) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_sharp box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw117,pw118,pw75] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw119 := cornerPower qLo qHi (327883/3200000:ℚ) (270264400589,270264400598) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (472117/3200000:ℚ) (481656169517,481656169530) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (3127883/3200000:ℚ) (9645165801149,9645165801154) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw119,pw120,pw121,pw121]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_sharp box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt19 pt16 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw111,pw21,pw118] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw122 := cornerPower qLo qHi (127177/1600000:ℚ) (180716854599,180716854606) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (72823/1600000:ℚ) (74681979919,74681979924) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1527177/1600000:ℚ) (9288278848384,9288278848392) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (1727177/1600000:ℚ) (11288792307234,11288792307246) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw122,pw123,pw124,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_sharp box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt21 pt17 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw127,pw43,pw83] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw128 := cornerPower qLo qHi (242183/3200000:ℚ) (167204135171,167204135179) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (757817/3200000:ℚ) (1019694854581,1019694854600) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (3242183/3200000:ℚ) (10209736815427,10209736815432) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (2642183/3200000:ℚ) (7381618409698,7381618409716) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw15,pw92,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (84327/1600000:ℚ) (94226898820,94226898826) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (215673/1600000:ℚ) (417415694673,417415694685) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1584327/1600000:ℚ) (9845188438891,9845188438895) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1484327/1600000:ℚ) (8878619524838,8878619524849) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw92,![pw132,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw137.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_sharp box_001111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw40,pw21,pw43] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw139 := cornerPower qLo qHi (377/128000:ℚ) (974244905,974244908) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (15623/128000:ℚ) (356634273409,356634273420) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (128377/128000:ℚ) (10046722296516,10046722296519) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (112377/128000:ℚ) (8135758544984,8135758544998) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw17,pw45,![pw139,pw140,pw141,pw142]⟩

private def gap8Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw143 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_sharp box_001111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt20 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw40,pw82,pw55] (by decide +kernel) (gx:=gap5Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw144 := cornerPower qLo qHi (582237/6400000:ℚ) (223834468515,223834468523) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (617763/6400000:ℚ) (245864325176,245864325186) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (6182237/6400000:ℚ) (9466101574080,9466101574087) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (6582237/6400000:ℚ) (10455054618485,10455054618492) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw92,pw17,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (263779/6400000:ℚ) (63814948074,63814948079) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (536221/6400000:ℚ) (196451375384,196451375392) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (6263779/6400000:ℚ) (9664754517643,9664754517648) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw148,pw149,pw150,pw150]⟩

private def pw151 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_sharp box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw152,pw30,pw82] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw153 := cornerPower qLo qHi (761/25600:ℚ) (38018203580,38018203585) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (839/25600:ℚ) (44377009225,44377009229) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (24761/25600:ℚ) (9485555364038,9485555364045) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (26361/25600:ℚ) (10475234634422,10475234634428) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw45,pw92,![pw153,pw154,pw155,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_sharp box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt22 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw151,pw43,pw158] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw159 := cornerPower qLo qHi (54679/6400000:ℚ) (5268996329,5268996332) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (454679/6400000:ℚ) (151255114478,151255114485) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (6345321/6400000:ℚ) (9864926018957,9864926018961) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (5945321/6400000:ℚ) (8897618989568,8897618989578) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw92,pw45,![pw159,pw160,pw161,pw162]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_sharp box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt25 pt27 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw138,pw21,pw43] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw163 := cornerPower qLo qHi (2091/128000:ℚ) (14719747013,14719747017) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (9909/128000:ℚ) (173309011261,173309011268) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (126091/128000:ℚ) (9764650960209,9764650960214) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (122091/128000:ℚ) (9278260344328,9278260344336) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw92,pw136,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (31021/6400000:ℚ) (2145685009,2145685012) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (168979/6400000:ℚ) (31504951410,31504951414) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (6231021/6400000:ℚ) (9584766399053,9584766399059) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (6431021/6400000:ℚ) (10076932465029,10076932465032) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw45,pw136,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw172 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw172.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw173 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_sharp box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw157,pw30,pw82] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw174 := cornerPower qLo qHi (135571/12800000:ℚ) (7406800342,7406800345) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (664429/12800000:ℚ) (91981687826,91981687832) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (12535571/12800000:ℚ) (9674554375412,9674554375417) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw174,pw175,pw176,pw176]⟩

private def pw177 := cornerPower qLo qHi (182887/12800000:ℚ) (11904226466,11904226469) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (582887/12800000:ℚ) (74743552157,74743552163) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (12617113/12800000:ℚ) (9774488069056,9774488069060) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (12217113/12800000:ℚ) (9287913746266,9287913746273) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw136,pw45,![pw177,pw178,pw179,pw180]⟩

private def gap10Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_sharp box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt29 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw143,pw30,pw43] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def pw181 := cornerPower qLo qHi (8013/400000:ℚ) (20338264856,20338264860) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (391987/400000:ℚ) (9684357898233,9684357898238) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw181,pw181,pw182,pw182]⟩

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_sharp box_001111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw137,pw30,pw21] (by decide +kernel) (gx:=gap10Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : CornerCheck form profiles criticalQ box_0011111111 :=
  cornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : CornerCheck form profiles criticalQ box_001111111 :=
  cornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : CornerCheck form profiles criticalQ box_001111 :=
  cornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw183 := cornerPower qLo qHi (59229/100000:ℚ) (4359890221014,4359890221042) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (259229/100000:ℚ) (45255666845127,45255666845590) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw183,pw183,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (77687/400000:ℚ) (744669794960,744669794976) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (277687/400000:ℚ) (5607591930103,5607591930128) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (877687/400000:ℚ) (34746853746367,34746853746661) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw185,pw186,pw186,pw187]⟩

private def gap11Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw188 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/83:ℚ) (6732933277029,6732933277100) (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_sharp box_010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw188,pw75,pw189] (by decide +kernel) (gx:=gap11Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw190 := cornerPower qLo qHi (228903/800000:ℚ) (1376164505588,1376164505610) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (628903/800000:ℚ) (6829067427468,6829067427489) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1428903/800000:ℚ) (25076809438474,25076809438632) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw190,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (34837/400000:ℚ) (208885959856,208885959864) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (134837/400000:ℚ) (1784432057057,1784432057080) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (334837/400000:ℚ) (7543950247097,7543950247114) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (634837/400000:ℚ) (20794430314660,20794430314766) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw193,pw194,pw195,pw196]⟩

private def gap12Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw197 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw199 := cornerPower (2-qHi) (2-qLo) (64/115:ℚ) (7840893250577,7840893250629) (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_sharp box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw198,pw55,pw199] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw200 := cornerPower qLo qHi (212877/1600000:ℚ) (408871398182,408871398194) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1412877/1600000:ℚ) (8210833703240,8210833703254) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (2212877/1600000:ℚ) (16719443840928,16719443840989) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw200,pw200,pw201,pw202]⟩

private def pw203 := cornerPower qLo qHi (3353/100000:ℚ) (46011615016,46011615021) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (15853/100000:ℚ) (539767409384,539767409397) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (90853/100000:ℚ) (8589528184829,8589528184841) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (128353/100000:ℚ) (14853181320676,14853181320718) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw203,pw204,pw205,pw206]⟩

private def gap13Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_sharp box_0110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt22 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw116,pw19,pw102] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw207 := cornerPower qLo qHi (7233/128000:ℚ) (105229803715,105229803722) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (119233/128000:ℚ) (8936382730033,8936382730043) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (151233/128000:ℚ) (13025946526142,13025946526168) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw207,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (5399/800000:ℚ) (3625771217,3625771220) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (55399/800000:ℚ) (145243399782,145243399789) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (755399/800000:ℚ) (9130885728440,9130885728449) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (905399/800000:ℚ) (12167231511527,12167231511546) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw92,![pw210,pw211,pw212,pw213]⟩

private def gap14Cap : ℚ := 4*(pw92.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw92 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_sharp box_011010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt28 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw143,pw19,pw83] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def pw214 := cornerPower qLo qHi (116721/6400000:ℚ) (17526738948,17526738952) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (6116721/6400000:ℚ) (9307597044538,9307597044546) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (6916721/6400000:ℚ) (11309551576283,11309551576295) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw214,pw214,pw215,pw216]⟩

private def pw217 := cornerPower qLo qHi (201737/6400000:ℚ) (41720177953,41720177958) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (198263/6400000:ℚ) (40587226735,40587226739) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6198263/6400000:ℚ) (9505023890136,9505023890142) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (6598263/6400000:ℚ) (10495429008470,10495429008477) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw92,pw45,![pw217,pw218,pw219,pw220]⟩

private def gap15Cap : ℚ := 4*(pw136.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw136 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_sharp box_0110101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt34 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw173,pw43,pw158] (by decide +kernel) (gx:=gap15Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw221 := cornerPower qLo qHi (137633/3200000:ℚ) (68275329995,68275330000) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (262367/3200000:ℚ) (189823123161,189823123169) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (3062367/3200000:ℚ) (9326930050095,9326930050103) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (3462367/3200000:ℚ) (11330324918187,11330324918199) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw45,![pw221,pw222,pw223,pw224]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw137.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw137 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw225 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_sharp box_0110101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt44 pt42 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw157,pw19,pw225] (by decide +kernel) (gx:=gap16Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw226 := cornerPower qLo qHi (105581/1600000:ℚ) (134554288404,134554288411) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (294419/1600000:ℚ) (683609738597,683609738612) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1494419/1600000:ℚ) (8974487611489,8974487611499) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (1894419/1600000:ℚ) (13069729564537,13069729564564) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw226,pw227,pw228,pw229]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw93.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_sharp box_01101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt45 pt40 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw127,pw19,pw230] (by decide +kernel) (gx:=gap17Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw231 := cornerPower qLo qHi (17911/160000:ℚ) (310957063216,310957063226) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (62089/160000:ℚ) (2230557833202,2230557833227) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (142089/160000:ℚ) (8284762948791,8284762948805) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (222089/160000:ℚ) (16815502865684,16815502865746) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw7,pw45,![pw231,pw232,pw233,pw234]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw40.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw235 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_sharp box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt46 pt38 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw197,pw55,pw235] (by decide +kernel) (gx:=gap18Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw236 := cornerPower qLo qHi (40771/200000:ℚ) (804081866629,804081866646) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (159229/200000:ℚ) (6967489217353,6967489217372) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (359229/200000:ℚ) (25300061177804,25300061177965) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw236,pw237,pw237,pw238]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw239 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private def pw240 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw241 := cornerPower (2-qHi) (2-qLo) (64/141:ℚ) (7204865763534,7204865763597) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt47 pt36 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw239,pw240,pw75,pw241] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_split box_011 false check_0110 check_0111

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def pw242 := cornerPower qLo qHi (93713/400000:ℚ) (1002446712791,1002446712810) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (293713/400000:ℚ) (6129120601700,6129120601723) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (506287/400000:ℚ) (14527803809507,14527803809546) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw242,pw243,pw244,pw242]⟩

private def pw245 := cornerPower qLo qHi (52191/160000:ℚ) (1693858495376,1693858495400) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (187809/160000:ℚ) (12891626428189,12891626428214) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (27809/160000:ℚ) (624499563654,624499563668) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw245,pw245,pw246,pw247]⟩

private def pw248 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw249 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt49 pt13 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw248,pw95,pw249] (by decide +kernel) (gx:=gap0Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw250 := cornerPower qLo qHi (50863/400000:ℚ) (380553417243,380553417254) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (150863/400000:ℚ) (2132084614418,2132084614443) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (449137/400000:ℚ) (12015821785643,12015821785661) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (149137/400000:ℚ) (2093552443766,2093552443791) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw250,pw251,pw252,pw253]⟩

private def pw254 := cornerPower qLo qHi (276981/1600000:ℚ) (620556895983,620556895997) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1723019/1600000:ℚ) (11245748754606,11245748754618) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (923019/1600000:ℚ) (4181553448109,4181553448137) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw254,pw254,pw255,pw256]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt51 pt20 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw54,pw66,pw76] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw257 := cornerPower qLo qHi (14719/200000:ℚ) (159954721184,159954721191) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (39719/200000:ℚ) (771447004845,771447004861) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (210281/200000:ℚ) (10826914167995,10826914168004) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (135281/200000:ℚ) (5381262279133,5381262279159) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (309033/3200000:ℚ) (246055485403,246055485412) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (3290967/3200000:ℚ) (10454291822211,10454291822217) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (2490967/3200000:ℚ) (6723332699591,6723332699612) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw261,pw261,pw262,pw263]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt53 pt25 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw101,pw31,pw75] (by decide +kernel) (gx:=gap5Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw264 := cornerPower qLo qHi (37451/800000:ℚ) (78089339418,78089339424) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (87451/800000:ℚ) (299457776716,299457776726) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (812549/800000:ℚ) (10249759376097,10249759376101) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (662549/800000:ℚ) (7417131439360,7417131439378) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw17,pw92,![pw264,pw265,pw266,pw267]⟩

private def pw268 := cornerPower qLo qHi (373137/6400000:ℚ) (110576364471,110576364478) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6426863/6400000:ℚ) (10066607947774,10066607947777) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (5626863/6400000:ℚ) (8154155494643,8154155494657) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw268,pw268,pw269,pw270]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_sharp box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt55 pt29 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw93,pw82,pw55] (by decide +kernel) (gx:=gap7Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw271 := cornerPower qLo qHi (53477/1600000:ℚ) (45779382089,45779382093) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (103477/1600000:ℚ) (130329249306,130329249313) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1596523/1600000:ℚ) (9965578682292,9965578682295) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1446523/1600000:ℚ) (8522895019314,8522895019326) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw92,pw136,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (100269/2560000:ℚ) (58862894325,58862894330) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (2539731/2560000:ℚ) (9874800279064,9874800279068) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (2379731/2560000:ℚ) (8907124341880,8907124341890) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw275,pw275,pw276,pw277]⟩

private def gap21Cap : ℚ := 4*(pw171.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw171 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_sharp box_100101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt57 pt33 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw143,pw30,pw19] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def pw278 := cornerPower qLo qHi (85529/3200000:ℚ) (32121513641,32121513646) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (135529/3200000:ℚ) (66628473897,66628473902) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (3164471/3200000:ℚ) (9824596922898,9824596922903) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (3014471/3200000:ℚ) (9096783665913,9096783665921) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw136,pw171,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (439303/25600000:ℚ) (15914282642,15914282646) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (839303/25600000:ℚ) (44402413310,44402413314) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (25160697/25600000:ℚ) (9729384464684,9729384464689) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (24760697/25600000:ℚ) (9485371390802,9485371390808) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw171,pw45,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (757761/25600000:ℚ) (37762052862,37762052866) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (25242239/25600000:ℚ) (9779407994240,9779407994245) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (24442239/25600000:ℚ) (9292741836449,9292741836457) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw171,pw171,![pw286,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw290 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap22Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw290.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw290 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap23Cap : ℚ := 4*(pw289.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw289 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010100 : CornerCheck form profiles criticalQ box_10010101010100 :=
  cornerCheck_sharp box_10010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw173,pw30,pw19] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def pw291 := cornerPower qLo qHi (83129/2560000:ℚ) (43732396172,43732396177) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (43129/2560000:ℚ) (15456659497,15456659501) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (2516871/2560000:ℚ) (9734296000117,9734296000122) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2476871/2560000:ℚ) (9490237106298,9490237106304) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw45,pw171,![pw291,pw292,pw293,pw294]⟩

private def gap24Cap : ℚ := 4*(pw289.cert.values.hi)

private theorem gap24 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_uniform pw289 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010101 : CornerCheck form profiles criticalQ box_10010101010101 :=
  cornerCheck_sharp box_10010101010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt34 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw173,pw30,pw43] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw295 := cornerPower qLo qHi (287437/6400000:ℚ) (73121553721,73121553726) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (87437/6400000:ℚ) (11088214703,11088214707) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (6312563/6400000:ℚ) (9784328833105,9784328833109) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (6112563/6400000:ℚ) (9297570852607,9297570852615) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw45,pw136,![pw295,pw296,pw297,pw298]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw290.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw290 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_sharp box_1001010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt58 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw173,pw173,pw30,pw19] (by decide +kernel) (gx:=gap10Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw299 := cornerPower qLo qHi (819803/12800000:ℚ) (128335414063,128335414070) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (419803/12800000:ℚ) (44427822760,44427822765) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (12780197/12800000:ℚ) (9975489994747,9975489994750) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (11580197/12800000:ℚ) (8532250667476,8532250667488) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw136,pw92,![pw299,pw300,pw301,pw302]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw172.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw172 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_sharp box_100101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt56 pt58 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw143,pw21,pw55] (by decide +kernel) (gx:=gap9Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw303 := cornerPower qLo qHi (223333/3200000:ℚ) (147052017439,147052017446) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (23333/3200000:ℚ) (4098744037,4098744040) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (3176667/3200000:ℚ) (9884678184613,9884678184616) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2976667/3200000:ℚ) (8916633439427,8916633439437) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw45,pw92,![pw303,pw304,pw305,pw306]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_sharp box_100101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw173,pw30,pw19] (by decide +kernel) (gx:=gap10Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw307 := cornerPower qLo qHi (138319/1280000:ℚ) (294039822468,294039822478) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (58319/1280000:ℚ) (74805143122,74805143127) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (1301681/1280000:ℚ) (10269792320364,10269792320369) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1061681/1280000:ℚ) (7434911533959,7434911533976) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw92,pw17,![pw307,pw308,pw309,pw310]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_sharp box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt54 pt56 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw151,pw151,pw82,pw75] (by decide +kernel) (gx:=gap7Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw311 := cornerPower qLo qHi (191281/1600000:ℚ) (345107402413,345107402424) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (8719/1600000:ℚ) (2583416308,2583416311) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1608719/1600000:ℚ) (10086508107528,10086508107531) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1408719/1600000:ℚ) (8172567775766,8172567775780) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw311,pw312,pw313,pw314]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_sharp box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt66 pt65 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw137,pw82,pw55] (by decide +kernel) (gx:=gap8Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw315 := cornerPower qLo qHi (35051/160000:ℚ) (901248821014,901248821031) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (4949/160000:ℚ) (40488958056,40488958061) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (164949/160000:ℚ) (10494665126323,10494665126329) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (124949/160000:ℚ) (6757644143897,6757644143918) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw315,pw316,pw317,pw318]⟩

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_sharp box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt52 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw126,pw118,pw75] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def pw319 := cornerPower qLo qHi (83621/200000:ℚ) (2510449554575,2510449554602) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (16379/200000:ℚ) (189475783175,189475783184) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (216379/200000:ℚ) (11328753398709,11328753398722) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (116379/200000:ℚ) (4239235560319,4239235560347) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw45,pw7,![pw319,pw320,pw321,pw322]⟩

private def pw323 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw323,pw197,pw83,pw76] (by decide +kernel) (gx:=gap20Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def pw324 := cornerPower qLo qHi (126471/200000:ℚ) (4836493188094,4836493188121) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (273529/200000:ℚ) (16425277352933,16425277352991) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw324,pw324,pw325,pw324]⟩

private def pw326 := cornerPower qLo qHi (326471/400000:ℚ) (7247394929755,7247394929774) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (73529/400000:ℚ) (682494999421,682494999436) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (473529/400000:ℚ) (13066416484992,13066416485019) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw326,pw327,pw328,pw327]⟩

private def gap27Cap : ℚ := 4*(pw7.cert.values.hi)

private theorem gap27 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_uniform pw7 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw329 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_sharp box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw329,pw22,pw42] (by decide +kernel) (gx:=gap27Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def pw330 := cornerPower qLo qHi (65989/2560000:ℚ) (30329247474,30329247478) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14011/2560000:ℚ) (2601225755,2601225759) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (2494011/2560000:ℚ) (9594536254010,9594536254016) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (2574011/2560000:ℚ) (10086884495099,10086884495103) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw136,pw45,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (648403/12800000:ℚ) (88490189066,88490189072) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (151597/12800000:ℚ) (8841766737,8841766741) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (12551597/12800000:ℚ) (9694165085133,9694165085138) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw136,pw136,![pw334,pw335,pw336,pw336]⟩

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_sharp box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt63 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw172,pw30,pw21] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw337 := cornerPower qLo qHi (180483/3200000:ℚ) (104914531998,104914532004) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (119517/3200000:ℚ) (54590474722,54590474727) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3119517/3200000:ℚ) (9604309781997,9604309782003) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (3219517/3200000:ℚ) (10096840150383,10096840150387) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw92,pw136,![pw337,pw338,pw339,pw340]⟩

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_sharp box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt73 pt44 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw137,pw173,pw43,pw82] (by decide +kernel) (gx:=gap26Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw341 := cornerPower qLo qHi (966861/12800000:ℚ) (166692582118,166692582126) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (233139/12800000:ℚ) (17490696124,17490696128) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (12633139/12800000:ℚ) (9794173251392,9794173251396) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (12233139/12800000:ℚ) (9307231662344,9307231662351) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw136,pw92,![pw341,pw342,pw343,pw344]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_sharp box_110000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt73 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw143,pw172,pw30,pw43] (by decide +kernel) (gx:=gap21Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw345 := cornerPower qLo qHi (104039/1280000:ℚ) (187227225256,187227225264) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (55961/1280000:ℚ) (70068308958,70068308963) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1255961/1280000:ℚ) (9703975935141,9703975935146) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw92,pw92,![pw345,pw346,pw347,pw347]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_sharp box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt75 pt74 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw173,pw30,pw21] (by decide +kernel) (gx:=gap26Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw348 := cornerPower qLo qHi (148431/1600000:ℚ) (230874018013,230874018022) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (151569/1600000:ℚ) (238657819876,238657819885) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1551569/1600000:ℚ) (9524507144463,9524507144469) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (1651569/1600000:ℚ) (10515637733390,10515637733397) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw17,pw92,![pw348,pw349,pw350,pw351]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_sharp box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt76 pt45 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw157,pw151,pw43,pw158] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def pw352 := cornerPower qLo qHi (1603777/12800000:ℚ) (371757068345,371757068357) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (396223/12800000:ℚ) (40538081406,40538081410) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (12796223/12800000:ℚ) (9995323526023,9995323526026) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (11596223/12800000:ℚ) (8550973325641,8550973325653) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw136,pw17,![pw352,pw353,pw354,pw355]⟩

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_sharp box_11000000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt67 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw172,pw21,pw19] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw356 := cornerPower qLo qHi (838653/6400000:ℚ) (399131304214,399131304226) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (361347/6400000:ℚ) (105090100802,105090100808) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (6361347/6400000:ℚ) (9904444928219,9904444928223) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (5961347/6400000:ℚ) (8935662866043,8935662866053) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw92,pw17,![pw356,pw357,pw358,pw359]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_sharp box_11000000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw138,pw137,pw30,pw43] (by decide +kernel) (gx:=gap26Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw360 := cornerPower qLo qHi (456091/3200000:ℚ) (456000841178,456000841191) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (343909/3200000:ℚ) (291498700600,291498700610) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (3143909/3200000:ℚ) (9723608620602,9723608620607) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw360,pw361,pw362,pw362]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_sharp box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw151,pw30,pw20] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw363 := cornerPower qLo qHi (370391/3200000:ℚ) (327868109292,327868109303) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (629609/3200000:ℚ) (760135791106,760135791122) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (3029609/3200000:ℚ) (9169294219420,9169294219428) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3629609/3200000:ℚ) (12209927470585,12209927470605) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw15,pw92,![pw363,pw364,pw365,pw366]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_sharp box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt77 pt46 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw126,pw43,pw83] (by decide +kernel) (gx:=gap17Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw367 := cornerPower qLo qHi (26481/160000:ℚ) (577896568615,577896568629) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (33519/160000:ℚ) (839617733795,839617733812) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (153519/160000:ℚ) (9365640457258,9365640457265) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (173519/160000:ℚ) (11371913793526,11371913793539) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_sharp box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw371,pw43,pw225] (by decide +kernel) (gx:=gap17Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw372 := cornerPower qLo qHi (1475569/6400000:ℚ) (977303558055,977303558074) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (524431/6400000:ℚ) (189649423820,189649423828) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (6524431/6400000:ℚ) (10309901499856,10309901499861) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (5324431/6400000:ℚ) (7470518833438,7470518833456) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw92,pw15,![pw372,pw373,pw374,pw375]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_sharp box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt68 pt79 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw101,pw157,pw82,pw55] (by decide +kernel) (gx:=gap15Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw376 := cornerPower qLo qHi (774549/3200000:ℚ) (1055608528582,1055608528601) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (425451/3200000:ℚ) (408410293856,408410293868) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (3225451/3200000:ℚ) (10126351922535,10126351922539) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (2825451/3200000:ℚ) (8209438296217,8209438296231) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw376,pw377,pw378,pw379]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_sharp box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt83 pt80 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw138,pw82,pw43] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def box_110000110 : RayRectangle := box_11000011.half true false

private def pw380 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (15383/80000:ℚ) (732975182682,732975182698) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (9617/80000:ℚ) (348140591831,348140591842) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (79617/80000:ℚ) (9924226242154,9924226242157) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (74617/80000:ℚ) (8954707261057,8954707261067) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw17,pw380,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (688849/3200000:ℚ) (876574612754,876574612771) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (711151/3200000:ℚ) (921979513702,921979513720) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3111151/3200000:ℚ) (9563517806240,9563517806246) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (3311151/3200000:ℚ) (10556098206950,10556098206956) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw380,![pw385,pw386,pw387,pw388]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw93.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000110 : CornerCheck form profiles criticalQ box_110000110 :=
  cornerCheck_sharp box_110000110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt85 pt82 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw371,pw101,pw30,pw158] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_110000111 : RayRectangle := box_11000011.half true true

private def pw389 := cornerPower qLo qHi (424039/1600000:ℚ) (1218792153149,1218792153169) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (375961/1600000:ℚ) (1007151364559,1007151364577) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (1575961/1600000:ℚ) (9762917906196,9762917906201) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw389,pw390,pw391,pw391]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw127.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw127 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw392 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_110000111 : CornerCheck form profiles criticalQ box_110000111 :=
  cornerCheck_sharp box_110000111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt84 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw392,pw40,pw21,pw20] (by decide +kernel) (gx:=gap17Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_split box_11000011 true check_110000110 check_110000111

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw393 := cornerPower qLo qHi (338339/1600000:ℚ) (852154119996,852154120013) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (661661/1600000:ℚ) (2467127157809,2467127157835) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (1461661/1600000:ℚ) (8664694504403,8664694504414) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (2061661/1600000:ℚ) (14945142108674,14945142108717) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw393,pw394,pw395,pw396]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt82 pt47 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw371,pw323,pw19,pw102] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw397 := cornerPower qLo qHi (15549/50000:ℚ) (1570362695983,1570362696006) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (21951/50000:ℚ) (2712383105648,2712383105674) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (46951/50000:ℚ) (9050876724993,9050876725002) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (59451/50000:ℚ) (13157458191070,13157458191098) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw397,pw398,pw399,pw400]⟩

private def pw401 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw402 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw401,pw402,pw30,pw230] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw403 := cornerPower qLo qHi (282293/640000:ℚ) (2732610573261,2732610573288) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (117707/640000:ℚ) (683052285080,683052285095) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (677707/640000:ℚ) (10949778491466,10949778491475) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (437707/640000:ℚ) (5476294099082,5476294099107) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw403,pw404,pw405,pw406]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt69 pt84 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw402,pw127,pw158,pw75] (by decide +kernel) (gx:=gap14Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw407 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (1093007/3200000:ℚ) (1822099730850,1822099730874) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (506993/3200000:ℚ) (539256515199,539256515213) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (3306993/3200000:ℚ) (10535095835029,10535095835035) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2506993/3200000:ℚ) (6792020006210,6792020006231) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw17,pw407,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (145817/400000:ℚ) (2020167033836,2020167033861) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (104183/400000:ℚ) (1185672766362,1185672766382) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (404183/400000:ℚ) (10166253681686,10166253681690) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (354183/400000:ℚ) (8246370034134,8246370034148) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw15,pw407,![pw412,pw413,pw414,pw415]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw40.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_sharp box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt91 pt87 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw392,pw20,pw30] (by decide +kernel) (gx:=gap17Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw416 := cornerPower qLo qHi (742497/1600000:ℚ) (2961647967302,2961647967329) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (457503/1600000:ℚ) (1374721173039,1374721173061) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (1657503/1600000:ℚ) (10575583890558,10575583890565) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (1257503/1600000:ℚ) (6826460200994,6826460201015) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw416,pw417,pw418,pw419]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw74.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_sharp box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt90 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw239,pw31,pw75] (by decide +kernel) (gx:=gap17Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def box_11001100 : RayRectangle := box_1100110.half false false

private def pw420 := cornerPower qLo qHi (921607/3200000:ℚ) (1390473107366,1390473107388) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1078393/3200000:ℚ) (1783637679647,1783637679670) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (3078393/3200000:ℚ) (9404410005694,9404410005701) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (3478393/3200000:ℚ) (11413558879296,11413558879309) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw407,pw15,![pw420,pw421,pw422,pw423]⟩

private def pw424 := cornerPower qLo qHi (248013/640000:ℚ) (2225677196911,2225677196937) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (231987/640000:ℚ) (2002078726797,2002078726822) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (631987/640000:ℚ) (9802285693176,9802285693180) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw407,pw407,![pw424,pw425,pw426,pw426]⟩

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_sharp box_11001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt92 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw197,pw74,pw21,pw158] (by decide +kernel) (gx:=gap30Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half false true

private def pw427 := cornerPower qLo qHi (656797/1600000:ℚ) (2438443612838,2438443612864) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (743203/1600000:ℚ) (2966112573638,2966112573665) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (1543203/1600000:ℚ) (9443238631462,9443238631469) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (1743203/1600000:ℚ) (11455260121716,11455260121730) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw7,pw407,![pw427,pw428,pw429,pw430]⟩

private def pw431 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_sharp box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt89 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw323,pw117,pw30,pw431] (by decide +kernel) (gx:=gap31Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 false check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw432 := cornerPower qLo qHi (1558523/3200000:ℚ) (3197418235809,3197418235837) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1241477/3200000:ℚ) (2229695253070,2229695253095) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (3241477/3200000:ℚ) (10206213325341,10206213325346) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (2841477/3200000:ℚ) (8283362917607,8283362917621) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw407,pw7,![pw432,pw433,pw434,pw435]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_sharp box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw197,pw20,pw30] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def box_110011110 : RayRectangle := box_11001111.half true false

private def pw436 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (699647/1600000:ℚ) (2695358120406,2695358120433) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (600353/1600000:ℚ) (2114756592171,2114756592196) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1600353/1600000:ℚ) (10003497049154,10003497049157) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1500353/1600000:ℚ) (9031034358473,9031034358482) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw407,pw436,![pw437,pw438,pw439,pw440]⟩

private def pw441 := cornerPower qLo qHi (1472823/3200000:ℚ) (2923267480902,2923267480929) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (1527177/3200000:ℚ) (3096092949459,3096092949487) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (3127177/3200000:ℚ) (9641715522123,9641715522129) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (3327177/3200000:ℚ) (10637191047371,10637191047378) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw7,pw436,![pw441,pw442,pw443,pw444]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw74.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011110 : CornerCheck form profiles criticalQ box_110011110 :=
  cornerCheck_sharp box_110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt98 pt96 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw80,pw21,pw158] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_110011111 : RayRectangle := box_11001111.half true true

private def pw445 := cornerPower qLo qHi (408013/800000:ℚ) (3439787604004,3439787604032) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (391987/800000:ℚ) (3228119299409,3228119299436) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (791987/800000:ℚ) (9841711919925,9841711919929) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw445,pw446,pw447,pw447]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw54.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw448 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_110011111 : CornerCheck form profiles criticalQ box_110011111 :=
  cornerCheck_sharp box_110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt97 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw448,pw16,pw21,pw20] (by decide +kernel) (gx:=gap31Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11001111 : CornerCheck form profiles criticalQ box_11001111 :=
  cornerCheck_split box_11001111 true check_110011110 check_110011111

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw449 := cornerPower qLo qHi (322313/800000:ℚ) (2367214020530,2367214020556) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (677687/800000:ℚ) (7687520431596,7687520431613) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (1277687/800000:ℚ) (21002816607955,21002816608063) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw449,pw450,pw450,pw451]⟩

private def pw452 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt89 pt48 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw100,pw452,pw65,pw199] (by decide +kernel) (gx:=gap19Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def box_1101100 : RayRectangle := box_110110.half true false

private def pw453 := cornerPower qLo qHi (571097/1600000:ℚ) (1953762470001,1953762470026) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1028903/1600000:ℚ) (4966958082939,4966958082966) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1428903/1600000:ℚ) (8358936479539,8358936479552) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (2228903/1600000:ℚ) (16911764842443,16911764842506) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (365163/800000:ℚ) (2885072078313,2885072078340) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (534837/800000:ℚ) (5282505002076,5282505002102) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (734837/800000:ℚ) (8740102257670,8740102257681) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (1034837/800000:ℚ) (15037312213026,15037312213071) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw3,pw407,![pw457,pw458,pw459,pw460]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw461 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw462 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_sharp box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt96 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw117,pw461,pw19,pw462] (by decide +kernel) (gx:=gap34Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half true true

private def pw463 := cornerPower qLo qHi (177911/320000:ℚ) (3943830886591,3943830886619) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (222089/320000:ℚ) (5605167621911,5605167621936) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (302089/320000:ℚ) (9127504531072,9127504531080) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (382089/320000:ℚ) (13245403234614,13245403234642) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw463,pw464,pw465,pw466]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_sharp box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt100 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw188,pw30,pw230] (by decide +kernel) (gx:=gap34Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 true check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half false true

private def pw467 := cornerPower qLo qHi (240771/400000:ℚ) (4472865102809,4472865102836) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (359229/400000:ℚ) (8433353725984,8433353725996) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (559229/400000:ℚ) (17008229468066,17008229468130) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw467,pw468,pw468,pw469]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw470 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw471 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw472 := cornerPower (2-qHi) (2-qLo) (64/103:ℚ) (8207851519947,8207851519992) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw470,pw471,pw65,pw472] (by decide +kernel) (gx:=gap35Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw473 := cornerPower qLo qHi (1379413/1600000:ℚ) (7904742588204,7904742588220) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (620587/1600000:ℚ) (2228832796078,2228832796103) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (1820587/1600000:ℚ) (12271646947359,12271646947379) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw473,pw474,pw475,pw474]⟩

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_sharp box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt71 pt93 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw197,pw83,pw240] (by decide +kernel) (gx:=gap13Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw476 := cornerPower qLo qHi (212191/320000:ℚ) (5214422366162,5214422366188) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (107809/320000:ℚ) (1782843432789,1782843432813) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (347809/320000:ℚ) (11411983108708,11411983108721) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (187809/320000:ℚ) (4297208809401,4297208809429) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw476,pw477,pw478,pw479]⟩

private def pw480 := cornerPower qLo qHi (2195439/3200000:ℚ) (5503700587396,5503700587421) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (1404561/3200000:ℚ) (2711455953584,2711455953611) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (3404561/3200000:ℚ) (11031971983716,11031971983726) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (2204561/3200000:ℚ) (5539989139357,5539989139382) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw407,pw3,![pw480,pw481,pw482,pw483]⟩

private def pw484 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt107 pt97 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw484,pw402,pw158,pw75] (by decide +kernel) (gx:=gap30Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw485 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (1876981/3200000:ℚ) (4293187702899,4293187702926) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (1323019/3200000:ℚ) (2466231878526,2466231878552) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (3323019/3200000:ℚ) (10616129235338,10616129235346) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (2523019/3200000:ℚ) (6860964643100,6860964643121) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw407,pw485,![pw486,pw487,pw488,pw489]⟩

private def pw490 := cornerPower qLo qHi (195051/320000:ℚ) (4562787194359,4562787194387) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (164949/320000:ℚ) (3498221708773,3498221708801) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (324949/320000:ℚ) (10246230794069,10246230794074) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (284949/320000:ℚ) (8320416875011,8320416875024) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw7,pw485,![pw490,pw491,pw492,pw493]⟩

private def gap36Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw494 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt109 pt100 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw494,pw448,pw20,pw30] (by decide +kernel) (gx:=gap31Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw495 := cornerPower qLo qHi (283621/400000:ℚ) (5798702816667,5798702816692) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (216379/400000:ℚ) (3776251132904,3776251132932) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (416379/400000:ℚ) (10656731811994,10656731812001) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (316379/400000:ℚ) (6895533247763,6895533247783) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw495,pw496,pw497,pw498]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw494.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw494 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw499 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw500 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt109 pt108 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw499,pw500,pw118,pw75] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw501 := cornerPower qLo qHi (726471/800000:ℚ) (8582917110407,8582917110418) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (473529/800000:ℚ) (4355472161670,4355472161697) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (873529/800000:ℚ) (11495437453608,11495437453622) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw501,pw502,pw503,pw502]⟩

private def pw504 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw505 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt106 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw504,pw505,pw225,pw240] (by decide +kernel) (gx:=gap18Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw506 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (1791281/3200000:ℚ) (3986678636664,3986678636691) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (1608719/3200000:ℚ) (3362169369174,3362169369202) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (3208719/3200000:ℚ) (10043219677385,10043219677388) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (3008719/3200000:ℚ) (9069287501410,9069287501419) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw7,pw506,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (1705581/3200000:ℚ) (3688630949088,3688630949116) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (1894419/3200000:ℚ) (4356576521518,4356576521545) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (3094419/3200000:ℚ) (9482126270857,9482126270863) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (3494419/3200000:ℚ) (11497017467185,11497017467198) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw485,pw7,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (186481/320000:ℚ) (4249148437227,4249148437254) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (193519/320000:ℚ) (4506116325854,4506116325881) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (313519/320000:ℚ) (9680902450937,9680902450942) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (333519/320000:ℚ) (10677823299488,10677823299495) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw485,pw506,![pw515,pw516,pw517,pw518]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw16.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_sharp box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw505,pw470,pw21,pw158] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def pw519 := cornerPower qLo qHi (2024039/3200000:ℚ) (4838398816396,4838398816423) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (1975961/3200000:ℚ) (4657510576896,4657510576923) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (3175961/3200000:ℚ) (9881196525049,9881196525053) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw485,pw485,![pw519,pw520,pw521,pw521]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw64.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_sharp box_111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt110 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw494,pw21,pw20] (by decide +kernel) (gx:=gap36Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw522 := cornerPower qLo qHi (65549/100000:ℚ) (5119930910100,5119930910126) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (71951/100000:ℚ) (5934836286486,5934836286510) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (96951/100000:ℚ) (9521072860405,9521072860411) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (109451/100000:ℚ) (11538830862270,11538830862284) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw3,pw485,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_sharp box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt116 pt104 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw526,pw329,pw30,pw431] (by decide +kernel) (gx:=gap37Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw527 := cornerPower qLo qHi (2342497/3200000:ℚ) (6099351304656,6099351304679) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (2057503/3200000:ℚ) (4965798961385,4965798961412) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (3257503/3200000:ℚ) (10286306028646,10286306028651) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (2857503/3200000:ℚ) (8357531835006,8357531835019) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw485,pw3,![pw527,pw528,pw529,pw530]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt111 pt116 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw329,pw526,pw20,pw30] (by decide +kernel) (gx:=gap36Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def pw531 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (545817/800000:ℚ) (5455419907281,5455419907307) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (504183/800000:ℚ) (4810743295231,4810743295258) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (804183/800000:ℚ) (10083000374973,10083000374977) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (754183/800000:ℚ) (9107600285683,9107600285691) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw485,pw531,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (2256797/3200000:ℚ) (5749480128637,5749480128662) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (2343203/3200000:ℚ) (6102265150536,6102265150560) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (3143203/3200000:ℚ) (9720148010515,9720148010520) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (3343203/3200000:ℚ) (10718512696704,10718512696712) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw3,pw531,![pw536,pw537,pw538,pw539]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw494.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw494 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw540 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_sharp box_111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt119 pt117 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw499,pw329,pw21,pw540] (by decide +kernel) (gx:=gap37Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half true true

private def box_1111001110 : RayRectangle := box_111100111.half false false

private def pw541 := cornerPower qLo qHi (888013/1280000:ℚ) (5601737846942,5601737846967) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (871987/1280000:ℚ) (5442354355457,5442354355482) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (1271987/1280000:ℚ) (9900960700376,9900960700379) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw531,pw531,![pw541,pw542,pw543,pw543]⟩

private def pw544 := cornerPower qLo qHi (4758523/6400000:ℚ) (6251769559814,6251769559837) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (4441477/6400000:ℚ) (5604561605319,5604561605344) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (6441477/6400000:ℚ) (10102912480993,10102912480997) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (6041477/6400000:ℚ) (9126779022748,9126779022756) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw531,pw3,![pw544,pw545,pw546,pw547]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw484.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw484 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_sharp box_1111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt118 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw188,pw82,pw30] (by decide +kernel) (gx:=gap40Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half false true

private def pw548 := cornerPower qLo qHi (1208013/1600000:ℚ) (6405571789281,6405571789303) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (1191987/1600000:ℚ) (6271406896507,6271406896529) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (1591987/1600000:ℚ) (9920739447372,9920739447375) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw548,pw549,pw550,pw550]⟩

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_sharp box_1111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt122 pt120 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw18,pw21,pw20] (by decide +kernel) (gx:=gap41Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_111100111 : CornerCheck form profiles criticalQ box_111100111 :=
  cornerCheck_split box_111100111 false check_1111001110 check_1111001111

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_split box_11110011 true check_111100110 check_111100111

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw551 := cornerPower qLo qHi (1122313/1600000:ℚ) (5700412480603,5700412480627) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (1477687/1600000:ℚ) (8815750897417,8815750897428) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (2077687/1600000:ℚ) (15129691297007,15129691297052) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw485,![pw551,pw552,pw552,pw553]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_sharp box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt117 pt105 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw55,pw43,pw462] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def pw554 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2171097/3200000:ℚ) (5407296413322,5407296413347) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (2628903/3200000:ℚ) (7322901064431,7322901064449) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (3028903/3200000:ℚ) (9165907779180,9165907779188) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (3828903/3200000:ℚ) (13289456794802,13289456794830) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw554,pw485,![pw555,pw556,pw557,pw558]⟩

private def pw559 := cornerPower qLo qHi (497911/640000:ℚ) (6717293236905,6717293236926) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (542089/640000:ℚ) (7686158533671,7686158533688) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (622089/640000:ℚ) (9560078336867,9560078336873) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (702089/640000:ℚ) (11580700253715,11580700253730) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw554,pw3,![pw559,pw560,pw561,pw562]⟩

private def gap42Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw18.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_sharp box_11110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt117 pt123 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw452,pw30,pw431] (by decide +kernel) (gx:=gap42Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11110111 : RayRectangle := box_1111011.half false true

private def pw563 := cornerPower qLo qHi (640771/800000:ℚ) (7034447609894,7034447609914) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (759229/800000:ℚ) (9204370503350,9204370503358) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (959229/800000:ℚ) (13333564317966,13333564317995) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw563,pw564,pw564,pw565]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw41.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw566 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw567 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_sharp box_11110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt126 pt124 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw566,pw65,pw43,pw567] (by decide +kernel) (gx:=gap43Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw568 := cornerPower qLo qHi (2979413/3200000:ℚ) (8929674332498,8929674332508) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (2220587/3200000:ℚ) (5603955612910,5603955612934) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (3420587/3200000:ℚ) (11114392111852,11114392111863) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw485,pw0,![pw568,pw569,pw570,pw569]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt112 pt118 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw188,pw158,pw471] (by decide +kernel) (gx:=gap36Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def pw571 := cornerPower qLo qHi (532191/640000:ℚ) (7464913399377,7464913399395) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (427809/640000:ℚ) (5281319227566,5281319227592) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (667809/640000:ℚ) (10697391563344,10697391563351) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (507809/640000:ℚ) (6930165930595,6930165930615) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw485,pw554,![pw571,pw572,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (683621/800000:ℚ) (7794483325890,7794483325906) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (616379/800000:ℚ) (6614780445271,6614780445292) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (816379/800000:ℚ) (10326438970053,10326438970058) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (716379/800000:ℚ) (8394707726536,8394707726549) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw3,pw554,![pw575,pw576,pw577,pw578]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_sharp box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt129 pt123 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw452,pw76,pw20,pw30] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw579 := cornerPower qLo qHi (1526471/1600000:ℚ) (9281474119390,9281474119398) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (1273529/1600000:ℚ) (6964862607589,6964862607609) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (1673529/1600000:ℚ) (10738108432402,10738108432410) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw579,pw580,pw581,pw580]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_sharp box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt128 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw240,pw118,pw471] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 true check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def box_1111110000 : RayRectangle := box_111111000.half false false

private def box_11111100000 : RayRectangle := box_1111110000.half true false

private def pw582 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (4991281/6400000:ℚ) (6743336663288,6743336663309) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (4808719/6400000:ℚ) (6356616269813,6356616269836) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (6408719/6400000:ℚ) (10021601239748,10021601239752) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (6208719/6400000:ℚ) (9530450119145,9530450119151) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw3,pw582,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (4905581/6400000:ℚ) (6560749212730,6560749212751) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (5094419/6400000:ℚ) (6965519225762,6965519225782) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (6294419/6400000:ℚ) (9739792757432,9739792757437) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (6694419/6400000:ℚ) (10738878806941,10738878806949) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw587,pw3,![pw588,pw589,pw590,pw591]⟩

private def pw592 := cornerPower qLo qHi (506481/640000:ℚ) (6901462892096,6901462892116) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (513519/640000:ℚ) (7054080418182,7054080418202) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (633519/640000:ℚ) (9839973830382,9839973830386) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (653519/640000:ℚ) (10336861018854,10336861018859) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw587,pw582,![pw592,pw593,pw594,pw595]⟩

private def gap44Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw18.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap45Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw18.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100000 : CornerCheck form profiles criticalQ box_11111100000 :=
  cornerCheck_sharp box_11111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw240,pw566,pw21,pw20] (by decide +kernel) (gx:=gap44Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_11111100001 : RayRectangle := box_1111110000.half true true

private def pw596 := cornerPower qLo qHi (515051/640000:ℚ) (7087464564663,7087464564683) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (484949/640000:ℚ) (6442249304103,6442249304125) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (644949/640000:ℚ) (10122839081840,10122839081843) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (604949/640000:ℚ) (9145972645491,9145972645499) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw3,pw587,![pw596,pw597,pw598,pw599]⟩

private def pw600 := cornerPower qLo qHi (5224039/6400000:ℚ) (7248501086173,7248501086192) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (5175961/6400000:ℚ) (7143053877492,7143053877511) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (6375961/6400000:ℚ) (9940532758425,9940532758428) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw587,pw587,![pw600,pw601,pw602,pw602]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw76.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw76 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100001 : CornerCheck form profiles criticalQ box_11111100001 :=
  cornerCheck_sharp box_11111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt135 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw566,pw21,pw82] (by decide +kernel) (gx:=gap44Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_split box_1111110000 true check_11111100000 check_11111100001

private def box_1111110001 : RayRectangle := box_111111000.half false true

private def pw603 := cornerPower qLo qHi (165549/200000:ℚ) (7410868993528,7410868993546) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (171951/200000:ℚ) (7870211011231,7870211011246) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (196951/200000:ℚ) (9759452138776,9759452138781) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (209451/200000:ℚ) (10759259182135,10759259182143) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw554,pw587,![pw603,pw604,pw605,pw606]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw566.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_sharp box_1111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt136 pt126 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw41,pw30,pw540] (by decide +kernel) (gx:=gap47Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 false check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw607 := cornerPower qLo qHi (5542497/6400000:ℚ) (7961231427214,7961231427229) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (5257503/6400000:ℚ) (7322232207997,7322232208016) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (6457503/6400000:ℚ) (10142780170035,10142780170039) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (6057503/6400000:ℚ) (9165181145726,9165181145734) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw587,pw554,![pw607,pw608,pw609,pw610]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt135 pt130 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw53,pw82,pw30] (by decide +kernel) (gx:=gap44Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def box_11111100110 : RayRectangle := box_1111110011.half true false

private def pw611 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (1345817/1600000:ℚ) (7601783044426,7601783044443) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (1304183/1600000:ℚ) (7232438252752,7232438252771) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (1604183/1600000:ℚ) (10041468536859,10041468536863) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (1554183/1600000:ℚ) (9549952580168,9549952580174) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw587,pw611,![pw612,pw613,pw614,pw615]⟩

private def pw616 := cornerPower qLo qHi (5456797/6400000:ℚ) (7767007905915,7767007905932) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (5543203/6400000:ℚ) (7962838792757,7962838792772) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (6343203/6400000:ℚ) (9859707553901,9859707553904) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (6543203/6400000:ℚ) (10356956586827,10356956586832) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw554,pw611,![pw616,pw617,pw618,pw619]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw566.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw566 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_sharp box_11111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt139 pt137 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw452,pw41,pw21,pw31] (by decide +kernel) (gx:=gap47Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11111100111 : RayRectangle := box_1111110011.half true true

private def pw620 := cornerPower qLo qHi (2808013/3200000:ℚ) (8129278613014,8129278613029) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (2791987/3200000:ℚ) (8055865964343,8055865964358) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (3191987/3200000:ℚ) (9960340625935,9960340625939) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw554,pw554,![pw620,pw621,pw622,pw622]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw248.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw248 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_sharp box_11111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt138 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw41,pw21,pw82] (by decide +kernel) (gx:=gap47Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 true check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw623 := cornerPower qLo qHi (2722313/3200000:ℚ) (7739568310248,7739568310264) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (3077687/3200000:ℚ) (9400991769635,9400991769642) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (3677687/3200000:ℚ) (12467260108011,12467260108032) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw0,pw587,![pw623,pw624,pw624,pw625]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt137 pt127 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw452,pw19,pw30,pw431] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw626 := cornerPower qLo qHi (1440771/1600000:ℚ) (8469242021382,8469242021395) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (1559229/1600000:ℚ) (9599142637232,9599142637238) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (1759229/1600000:ℚ) (11622625588436,11622625588451) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw0,pw554,![pw626,pw627,pw627,pw628]⟩

private def pw629 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt137 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw471,pw43,pw30,pw629] (by decide +kernel) (gx:=gap43Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw630 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (2893713/3200000:ℚ) (8526009645345,8526009645357) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (2506287/3200000:ℚ) (6788988672469,6788988672489) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (3306287/3200000:ℚ) (10531531309018,10531531309025) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (2706287/3200000:ℚ) (7667478516605,7667478516621) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw3,pw630,![pw631,pw632,pw633,pw634]⟩

private def pw635 := cornerPower qLo qHi (1483621/1600000:ℚ) (8871927167442,8871927167452) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (1416379/1600000:ℚ) (8243113638527,8243113638541) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (1616379/1600000:ℚ) (10162735738115,10162735738119) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (1516379/1600000:ℚ) (9184404515281,9184404515289) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw554,pw630,![pw635,pw636,pw637,pw638]⟩

private def gap50Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw41.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_sharp box_111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt144 pt141 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw75,pw20,pw30] (by decide +kernel) (gx:=gap42Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw639 := cornerPower qLo qHi (3126471/3200000:ℚ) (9638265698721,9638265698727) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (2873529/3200000:ℚ) (8431944478826,8431944478839) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (3273529/3200000:ℚ) (10366629559478,10366629559484) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw554,pw0,![pw639,pw640,pw641,pw640]⟩

private def gap51Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw55.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt131 pt145 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw471,pw20,pw65] (by decide +kernel) (gx:=gap42Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def box_111111110000 : RayRectangle := box_11111111000.half false false

private def pw642 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (1155051/1280000:ℚ) (8497608337958,8497608337970) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (1124949/1280000:ℚ) (8149291313080,8149291313094) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (1284949/1280000:ℚ) (10061350351970,10061350351973) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (1244949/1280000:ℚ) (9569469751244,9569469751250) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw554,pw642,![pw643,pw644,pw645,pw646]⟩

private def pw647 := cornerPower qLo qHi (11305581/12800000:ℚ) (8213787142873,8213787142886) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (11494419/12800000:ℚ) (8432296782467,8432296782480) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (12694419/12800000:ℚ) (9869579886492,9869579886495) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (13094419/12800000:ℚ) (10367009771597,10367009771602) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw642,pw554,![pw647,pw648,pw649,pw650]⟩

private def pw651 := cornerPower qLo qHi (11624039/12800000:ℚ) (8583505803752,8583505803764) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (11575961/12800000:ℚ) (8527304416693,8527304416706) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (12775961/12800000:ℚ) (9970250015991,9970250015994) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw642,pw642,![pw651,pw652,pw653,pw653]⟩

private def gap52Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw41.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_sharp box_111111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt141 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw504,pw471,pw21,pw82] (by decide +kernel) (gx:=gap52Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111110001 : RayRectangle := box_11111111000.half false true

private def pw654 := cornerPower qLo qHi (1137911/1280000:ℚ) (8298617796601,8298617796614) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (1182089/1280000:ℚ) (8815034635313,8815034635323) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (1262089/1280000:ℚ) (9779126146824,9779126146828) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (1342089/1280000:ℚ) (10779653815207,10779653815215) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw630,pw554,![pw654,pw655,pw656,pw657]⟩

private def pw658 := cornerPower qLo qHi (365549/400000:ℚ) (8669721700866,8669721700877) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (371951/400000:ℚ) (8911606074432,8911606074442) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (396951/400000:ℚ) (9879455865029,9879455865033) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (409451/400000:ℚ) (10377066555669,10377066555674) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw630,pw642,![pw658,pw659,pw660,pw661]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw471.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw471 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_sharp box_111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw504,pw55,pw30,pw31] (by decide +kernel) (gx:=gap53Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 false check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def box_111111110010 : RayRectangle := box_11111111001.half false false

private def pw662 := cornerPower qLo qHi (11942497/12800000:ℚ) (8959197813623,8959197813632) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (11657503/12800000:ℚ) (8622704342014,8622704342025) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (12857503/12800000:ℚ) (10071296701425,10071296701428) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (12457503/12800000:ℚ) (9579233850595,9579233850601) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw642,pw630,![pw662,pw663,pw664,pw665]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt145 pt149 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw504,pw21,pw30] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half false true

private def box_1111111100110 : RayRectangle := box_111111110011.half true false

private def pw666 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (2945817/3200000:ℚ) (8770609365039,8770609365050) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (2904183/3200000:ℚ) (8574955414559,8574955414570) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (3204183/3200000:ℚ) (10020726351489,10020726351492) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (3154183/3200000:ℚ) (9774020254038,9774020254042) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw642,pw666,![pw667,pw668,pw669,pw670]⟩

private def pw671 := cornerPower qLo qHi (11856797/12800000:ℚ) (8857511990768,8857511990779) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (11943203/12800000:ℚ) (8960037283634,8960037283644) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (12743203/12800000:ℚ) (9929762334071,9929762334074) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (12943203/12800000:ℚ) (10177900731505,10177900731510) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw630,pw666,![pw671,pw672,pw673,pw674]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw471.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw471 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_sharp box_1111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt149 pt153 pt151 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw55,pw21,pw82] (by decide +kernel) (gx:=gap53Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_1111111100111 : RayRectangle := box_111111110011.half true true

private def pw675 := cornerPower qLo qHi (6008013/6400000:ℚ) (9046783339013,9046783339022) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (5991987/6400000:ℚ) (9008565302382,9008565302392) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (6391987/6400000:ℚ) (9980163042317,9980163042321) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw630,pw630,![pw675,pw676,pw677,pw677]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw504.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw504 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_sharp box_1111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt152 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw55,pw21,pw21] (by decide +kernel) (gx:=gap53Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 true check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 false check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw678 := cornerPower qLo qHi (3040771/3200000:ℚ) (9222895829744,9222895829752) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (3159229/3200000:ℚ) (9798814773863,9798814773867) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (3359229/3200000:ℚ) (10800062699087,10800062699095) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw0,pw630,![pw678,pw679,pw679,pw680]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt155 pt143 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw30,pw30,pw540] (by decide +kernel) (gx:=gap51Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw681 := cornerPower qLo qHi (6326471/6400000:ℚ) (9818518012196,9818518012200) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (6073529/6400000:ℚ) (9203642746000,9203642746009) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (6473529/6400000:ℚ) (10182705778630,10182705778634) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw630,pw0,![pw681,pw682,pw683,pw682]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt145 pt146 pt155 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw65,pw82,pw30] (by decide +kernel) (gx:=gap50Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def box_11111111110000 : RayRectangle := box_1111111111000.half false false

private def pw684 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (2435051/2560000:ℚ) (9237527567907,9237527567915) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (2404949/2560000:ℚ) (9057189993843,9057189993852) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (2564949/2560000:ℚ) (10030657864912,10030657864915) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (2524949/2560000:ℚ) (9783860844312,9783860844316) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw630,pw684,![pw685,pw686,pw687,pw688]⟩

private def pw689 := cornerPower qLo qHi (24105581/25600000:ℚ) (9090693930783,9090693930792) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (24294419/25600000:ℚ) (9203824683347,9203824683355) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (25494419/25600000:ℚ) (9934710956553,9934710956556) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (25894419/25600000:ℚ) (10182894632206,10182894632210) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw684,pw630,![pw689,pw690,pw691,pw692]⟩

private def pw693 := cornerPower qLo qHi (24424039/25600000:ℚ) (9281777088262,9281777088270) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (24375961/25600000:ℚ) (9252835067359,9252835067367) (by decide +kernel)

private def pw695 := cornerPower qLo qHi (25575961/25600000:ℚ) (9985120918786,9985120918790) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw684,pw684,![pw693,pw694,pw695,pw695]⟩

private def gap56Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw55.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_sharp box_11111111110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt155 pt158 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw65,pw21,pw21] (by decide +kernel) (gx:=gap56Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private def box_11111111110001 : RayRectangle := box_1111111111000.half false true

private def pw696 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (2417911/2560000:ℚ) (9134682942467,9134682942475) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (2462089/2560000:ℚ) (9400625038549,9400625038556) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (2542089/2560000:ℚ) (9889335488559,9889335488563) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (2622089/2560000:ℚ) (10387126938130,10387126938136) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw696,pw630,![pw697,pw698,pw699,pw700]⟩

private def pw701 := cornerPower qLo qHi (765549/800000:ℚ) (9326104602527,9326104602535) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (771951/800000:ℚ) (9450018973475,9450018973481) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (796951/800000:ℚ) (9939660488953,9939660488956) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (809451/800000:ℚ) (10187889436964,10187889436968) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw696,pw684,![pw701,pw702,pw703,pw704]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw65.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_sharp box_11111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt159 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw30,pw82] (by decide +kernel) (gx:=gap57Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 false check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def box_11111111110010 : RayRectangle := box_1111111111001.half false false

private def pw705 := cornerPower qLo qHi (3083621/3200000:ℚ) (9429736651689,9429736651695) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (3016379/3200000:ℚ) (9105911221841,9105911221850) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (3216379/3200000:ℚ) (10081246677561,10081246677565) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (3116379/3200000:ℚ) (9589001624512,9589001624518) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw630,pw696,![pw705,pw706,pw707,pw708]⟩

private def pw709 := cornerPower qLo qHi (24742497/25600000:ℚ) (9474323268637,9474323268644) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (24457503/25600000:ℚ) (9301941449177,9301941449185) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (25657503/25600000:ℚ) (10035624983129,10035624983132) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (25257503/25600000:ℚ) (9788782509866,9788782509870) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw684,pw696,![pw709,pw710,pw711,pw712]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt163 pt160 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw21,pw30] (by decide +kernel) (gx:=gap56Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half false true

private def box_111111111100110 : RayRectangle := box_11111111110011.half true false

private def pw713 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (6145817/6400000:ℚ) (9377867794287,9377867794294) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (6104183/6400000:ℚ) (9277376266868,9277376266875) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (6404183/6400000:ℚ) (10010361195972,10010361195975) (by decide +kernel)

private def pw717 := cornerPower qLo qHi (6354183/6400000:ℚ) (9886771836643,9886771836647) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw684,pw713,![pw714,pw715,pw716,pw717]⟩

private def pw718 := cornerPower qLo qHi (24656797/25600000:ℚ) (9422363873674,9422363873681) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (24743203/25600000:ℚ) (9474751750053,9474751750059) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (25543203/25600000:ℚ) (9964858327443,9964858327446) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (25743203/25600000:ℚ) (10088805643102,10088805643106) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw696,pw713,![pw718,pw719,pw720,pw721]⟩

private def pw722 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw65.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw65 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_sharp box_111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt165 pt162 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw21,pw21] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_111111111100111 : RayRectangle := box_11111111110011.half true true

private def pw723 := cornerPower qLo qHi (12408013/12800000:ℚ) (9518987461280,9518987461287) (by decide +kernel)

private def pw724 := cornerPower qLo qHi (12391987/12800000:ℚ) (9499508377587,9499508377594) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (12791987/12800000:ℚ) (9990079703968,9990079703971) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw696,pw696,![pw723,pw724,pw725,pw725]⟩

private def pw726 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw726.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw726 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_sharp box_111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt165 pt164 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw19,pw21,pw21] (by decide +kernel) (gx:=gap57Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 true check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 false check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw727 := cornerPower qLo qHi (6240771/6400000:ℚ) (9608548192125,9608548192130) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (6359229/6400000:ℚ) (9899218756127,9899218756131) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (6559229/6400000:ℚ) (10397190918067,10397190918073) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw0,pw696,![pw727,pw728,pw728,pw729]⟩

private def gap60Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw19.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap61Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw55.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw55 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt161 pt167 pt156 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw30,pw30,pw31] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw730 := cornerPower qLo qHi (12726471/12800000:ℚ) (9909105666780,9909105666783) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (12473529/12800000:ℚ) (9598773072015,9598773072021) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (12873529/12800000:ℚ) (10091200279442,10091200279445) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw696,pw0,![pw730,pw731,pw732,pw731]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt163 pt157 pt167 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw43,pw21,pw30] (by decide +kernel) (gx:=gap61Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def pw733 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (4995051/5120000:ℚ) (9615974393321,9615974393326) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (4964949/5120000:ℚ) (9524288839787,9524288839793) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (5124949/5120000:ℚ) (10015324602954,10015324602957) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (5084949/5120000:ℚ) (9891712542268,9891712542272) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw696,pw733,![pw734,pw735,pw736,pw737]⟩

private def pw738 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (4977911/5120000:ℚ) (9563729134137,9563729134143) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (5022089/5120000:ℚ) (9698603572752,9698603572757) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (5102089/5120000:ℚ) (9944610931152,9944610931156) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (5182089/5120000:ℚ) (10192885145664,10192885145668) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw738,pw696,![pw739,pw740,pw741,pw742]⟩

private def pw743 := cornerPower qLo qHi (1565549/1600000:ℚ) (9660883526269,9660883526274) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (1571951/1600000:ℚ) (9723574306373,9723574306378) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (1596951/1600000:ℚ) (9969813396963,9969813396966) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (1609451/1600000:ℚ) (10093783367451,10093783367454) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw738,pw733,![pw743,pw744,pw745,pw746]⟩

private def gap62Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw19.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap63Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw19.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_sharp box_111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt170 pt171 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw43,pw21,pw21] (by decide +kernel) (gx:=gap62Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half false false

private def pw747 := cornerPower qLo qHi (6283621/6400000:ℚ) (9713323706556,9713323706561) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (6216379/6400000:ℚ) (9549093120396,9549093120402) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (6416379/6400000:ℚ) (10040593008859,10040593008863) (by decide +kernel)

private def pw750 := cornerPower qLo qHi (6316379/6400000:ℚ) (9793705088870,9793705088875) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw696,pw738,![pw747,pw748,pw749,pw750]⟩

private def pw751 := cornerPower qLo qHi (50024039/51200000:ℚ) (9638419306341,9638419306347) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (49975961/51200000:ℚ) (9623741189813,9623741189818) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (51175961/51200000:ℚ) (9992559437290,9992559437293) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw733,pw733,![pw751,pw752,pw753,pw753]⟩

private def pw754 := cornerPower qLo qHi (50342497/51200000:ℚ) (9735852154075,9735852154080) (by decide +kernel)

private def pw755 := cornerPower qLo qHi (50057503/51200000:ℚ) (9648640670506,9648640670512) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (51257503/51200000:ℚ) (10017806646950,10017806646953) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (50857503/51200000:ℚ) (9894183236695,9894183236698) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw733,pw738,![pw754,pw755,pw756,pw757]⟩

private def pw758 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw758.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw758 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt173 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw43,pw21,pw30] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half false true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half true false

private def pw759 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw760 := cornerPower qLo qHi (12545817/12800000:ℚ) (9687090519944,9687090519949) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (12504183/12800000:ℚ) (9636187961951,9636187961956) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (12804183/12800000:ℚ) (10005180102975,10005180102978) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (12754183/12800000:ℚ) (9943326434754,9943326434757) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw733,pw759,![pw760,pw761,pw762,pw763]⟩

private def pw764 := cornerPower qLo qHi (50256797/51200000:ℚ) (9709596509193,9709596509198) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (50343203/51200000:ℚ) (9736068557780,9736068557785) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (51143203/51200000:ℚ) (9982423456456,9982423456459) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (51343203/51200000:ℚ) (10044366599081,10044366599084) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw738,pw759,![pw764,pw765,pw766,pw767]⟩

private def pw768 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap65Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw758.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw758 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_sharp box_11111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt176 pt172 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw43,pw21,pw21] (by decide +kernel) (gx:=gap64Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half true true

private def pw769 := cornerPower qLo qHi (25208013/25600000:ℚ) (9758399857718,9758399857722) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (25191987/25600000:ℚ) (9748568729596,9748568729601) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (25591987/25600000:ℚ) (9995039397745,9995039397748) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw738,pw738,![pw769,pw770,pw771,pw771]⟩

private def pw772 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw772.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw772 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_sharp box_11111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt175 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw43,pw21,pw21] (by decide +kernel) (gx:=gap64Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 true check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 false check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw773 := cornerPower qLo qHi (12640771/12800000:ℚ) (9803552986751,9803552986755) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (12759229/12800000:ℚ) (9949562283033,9949562283036) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (12959229/12800000:ℚ) (10197881758189,10197881758194) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw0,pw738,![pw773,pw774,pw774,pw775]⟩

private def gap67Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw43.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt178 pt168 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw30,pw82] (by decide +kernel) (gx:=gap67Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw776 := cornerPower qLo qHi (25526471/25600000:ℚ) (9954514544475,9954514544479) (by decide +kernel)

private def pw777 := cornerPower qLo qHi (25273529/25600000:ℚ) (9798628581205,9798628581210) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (25673529/25600000:ℚ) (10045561941985,10045561941988) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw738,pw0,![pw776,pw777,pw778,pw777]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt173 pt169 pt178 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap62Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def pw779 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw780 := cornerPower qLo qHi (10115051/10240000:ℚ) (9807293453280,9807293453284) (by decide +kernel)

private def pw781 := cornerPower qLo qHi (10084949/10240000:ℚ) (9761074819832,9761074819837) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (10244949/10240000:ℚ) (10007661218884,10007661218887) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (10204949/10240000:ℚ) (9945801878983,9945801878987) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw738,pw779,![pw780,pw781,pw782,pw783]⟩

private def pw784 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw785 := cornerPower qLo qHi (10097911/10240000:ℚ) (9780966805822,9780966805826) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (10142089/10240000:ℚ) (9848876272405,9848876272409) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (10222089/10240000:ℚ) (9972291272635,9972291272638) (by decide +kernel)

private def pw788 := cornerPower qLo qHi (10302089/10240000:ℚ) (10096272569435,10096272569439) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw784,pw738,![pw785,pw786,pw787,pw788]⟩

private def pw789 := cornerPower qLo qHi (3165549/3200000:ℚ) (9829902035923,9829902035927) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (3171951/3200000:ℚ) (9861429682534,9861429682538) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (3196951/3200000:ℚ) (9984902488271,9984902488274) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (3209451/3200000:ℚ) (10046851296761,10046851296764) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw784,pw779,![pw789,pw790,pw791,pw792]⟩

private def gap68Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw43.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap69Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw43.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_sharp box_11111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt181 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half false false

private def pw793 := cornerPower qLo qHi (12683621/12800000:ℚ) (9856277177846,9856277177850) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (12616379/12800000:ℚ) (9773586826501,9773586826506) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (12816379/12800000:ℚ) (10020288917930,10020288917933) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (12716379/12800000:ℚ) (9896654158845,9896654158848) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw738,pw784,![pw793,pw794,pw795,pw796]⟩

private def pw797 := cornerPower qLo qHi (101224039/102400000:ℚ) (9818595342914,9818595342919) (by decide +kernel)

private def pw798 := cornerPower qLo qHi (101175961/102400000:ℚ) (9811204895279,9811204895283) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (102375961/102400000:ℚ) (9996279463143,9996279463146) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw779,pw779,![pw797,pw798,pw799,pw799]⟩

private def pw800 := cornerPower qLo qHi (101542497/102400000:ℚ) (9867599860715,9867599860719) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (101257503/102400000:ℚ) (9823740569813,9823740569817) (by decide +kernel)

private def pw802 := cornerPower qLo qHi (102457503/102400000:ℚ) (10008901861981,10008901861984) (by decide +kernel)

private def pw803 := cornerPower qLo qHi (102057503/102400000:ℚ) (9947039686379,9947039686382) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw779,pw784,![pw800,pw801,pw802,pw803]⟩

private def pw804 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw804.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw804 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt184 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap69Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half false true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half true false

private def pw805 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (25345817/25600000:ℚ) (9843086346436,9843086346440) (by decide +kernel)

private def pw807 := cornerPower qLo qHi (25304183/25600000:ℚ) (9817471994107,9817471994111) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (25604183/25600000:ℚ) (10002589927726,10002589927729) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (25554183/25600000:ℚ) (9971648357563,9971648357566) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw779,pw805,![pw806,pw807,pw808,pw809]⟩

private def pw810 := cornerPower qLo qHi (101456797/102400000:ℚ) (9854403436318,9854403436322) (by decide +kernel)

private def pw811 := cornerPower qLo qHi (101543203/102400000:ℚ) (9867708600449,9867708600453) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (102343203/102400000:ℚ) (9991210301740,9991210301743) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (102543203/102400000:ℚ) (10022174238678,10022174238681) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw784,pw805,![pw810,pw811,pw812,pw813]⟩

private def pw814 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw804.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw804 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_sharp box_1111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt187 pt183 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap70Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel)

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half true true

private def pw815 := cornerPower qLo qHi (50808013/51200000:ℚ) (9878927340700,9878927340704) (by decide +kernel)

private def pw816 := cornerPower qLo qHi (50791987/51200000:ℚ) (9873988993270,9873988993274) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (51191987/51200000:ℚ) (9997519585320,9997519585323) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw784,pw784,![pw815,pw816,pw817,pw817]⟩

private def pw818 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw818.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw818 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_sharp box_1111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt187 pt186 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap70Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel)

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 true check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 false check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw819 := cornerPower qLo qHi (25440771/25600000:ℚ) (9901596686255,9901596686258) (by decide +kernel)

private def pw820 := cornerPower qLo qHi (25559229/25600000:ℚ) (9974769375561,9974769375564) (by decide +kernel)

private def pw821 := cornerPower qLo qHi (25759229/25600000:ℚ) (10098761997940,10098761997944) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw0,pw784,![pw819,pw820,pw820,pw821]⟩

private def pw822 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap73Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw822.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw822 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt189 pt179 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw30,pw21] (by decide +kernel) (gx:=gap73Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw823 := cornerPower qLo qHi (51126471/51200000:ℚ) (9977247705727,9977247705731) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (50873529/51200000:ℚ) (9899125308703,9899125308707) (by decide +kernel)

private def pw825 := cornerPower qLo qHi (51273529/51200000:ℚ) (10022771415880,10022771415883) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw784,pw0,![pw823,pw824,pw825,pw824]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt180 pt189 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap68Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half false false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half true false

private def pw826 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (20355051/20480000:ℚ) (9903473734425,9903473734429) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (20324949/20480000:ℚ) (9880270860752,9880270860756) (by decide +kernel)

private def pw829 := cornerPower qLo qHi (20484949/20480000:ℚ) (10003830338766,10003830338769) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (20444949/20480000:ℚ) (9972887351140,9972887351143) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw784,pw826,![pw827,pw828,pw829,pw830]⟩

private def pw831 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (20337911/20480000:ℚ) (9890259616360,9890259616363) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (20382089/20480000:ℚ) (9924331970465,9924331970468) (by decide +kernel)

private def pw834 := cornerPower qLo qHi (20462089/20480000:ℚ) (9986142089371,9986142089374) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (20542089/20480000:ℚ) (10048093730656,10048093730659) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw831,pw784,![pw832,pw833,pw834,pw835]⟩

private def pw836 := cornerPower qLo qHi (6365549/6400000:ℚ) (9914816390314,9914816390317) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (6371951/6400000:ℚ) (9930625637343,9930625637347) (by decide +kernel)

private def pw838 := cornerPower qLo qHi (6396951/6400000:ℚ) (9992450191790,9992450191793) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (6409451/6400000:ℚ) (10023415545465,10023415545468) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw831,pw826,![pw836,pw837,pw838,pw839]⟩

private def gap74Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw822.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw822 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap75Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw822.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw822 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_sharp box_1111111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt189 pt192 pt193 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap74Cap) (gy:=gap75Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) hp (by decide +kernel)

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half true true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half false false

private def pw840 := cornerPower qLo qHi (25483621/25600000:ℚ) (9928042602884,9928042602888) (by decide +kernel)

private def pw841 := cornerPower qLo qHi (25416379/25600000:ℚ) (9886554202648,9886554202652) (by decide +kernel)

private def pw842 := cornerPower qLo qHi (25616379/25600000:ℚ) (10010142561837,10010142561840) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (25516379/25600000:ℚ) (9948277550626,9948277550629) (by decide +kernel)

private def pt195 : CornerPoint qLo qHi := ⟨pw784,pw831,![pw840,pw841,pw842,pw843]⟩

private def pw844 := cornerPower qLo qHi (203624039/204800000:ℚ) (9909144463389,9909144463393) (by decide +kernel)

private def pw845 := cornerPower qLo qHi (203575961/204800000:ℚ) (9905436439672,9905436439676) (by decide +kernel)

private def pw846 := cornerPower qLo qHi (204775961/204800000:ℚ) (9998139667699,9998139667702) (by decide +kernel)

private def pt196 : CornerPoint qLo qHi := ⟨pw826,pw826,![pw844,pw845,pw846,pw846]⟩

private def pw847 := cornerPower qLo qHi (203942497/204800000:ℚ) (9933718518984,9933718518987) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (203657503/204800000:ℚ) (9911725682249,9911725682253) (by decide +kernel)

private def pw849 := cornerPower qLo qHi (204857503/204800000:ℚ) (10004450565574,10004450565577) (by decide +kernel)

private def pw850 := cornerPower qLo qHi (204457503/204800000:ℚ) (9973506869233,9973506869236) (by decide +kernel)

private def pt197 : CornerPoint qLo qHi := ⟨pw826,pw831,![pw847,pw848,pw849,pw850]⟩

private def pw851 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap76Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw851.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw851 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt192 pt195 pt196 pt197 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half false true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half true false

private def pw852 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw853 := cornerPower qLo qHi (50945817/51200000:ℚ) (9921428683177,9921428683181) (by decide +kernel)

private def pw854 := cornerPower qLo qHi (50904183/51200000:ℚ) (9908580876797,9908580876800) (by decide +kernel)

private def pw855 := cornerPower qLo qHi (51204183/51200000:ℚ) (10001294932921,10001294932924) (by decide +kernel)

private def pw856 := cornerPower qLo qHi (51154183/51200000:ℚ) (9985820465209,9985820465212) (by decide +kernel)

private def pt198 : CornerPoint qLo qHi := ⟨pw826,pw852,![pw853,pw854,pw855,pw856]⟩

private def pw857 := cornerPower qLo qHi (203856797/204800000:ℚ) (9927103203701,9927103203705) (by decide +kernel)

private def pw858 := cornerPower qLo qHi (203943203/204800000:ℚ) (9933773022968,9933773022971) (by decide +kernel)

private def pw859 := cornerPower qLo qHi (204743203/204800000:ℚ) (9995604794289,9995604794292) (by decide +kernel)

private def pw860 := cornerPower qLo qHi (204943203/204800000:ℚ) (10011084853466,10011084853469) (by decide +kernel)

private def pt199 : CornerPoint qLo qHi := ⟨pw831,pw852,![pw857,pw858,pw859,pw860]⟩

private def pw861 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw851.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw851 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_sharp box_111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt196 pt198 pt194 pt199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap76Cap) (gy:=gap77Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) hp (by decide +kernel)

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half true true

private def pw862 := cornerPower qLo qHi (102008013/102400000:ℚ) (9939395632267,9939395632270) (by decide +kernel)

private def pw863 := cornerPower qLo qHi (101991987/102400000:ℚ) (9936920776675,9936920776679) (by decide +kernel)

private def pw864 := cornerPower qLo qHi (102391987/102400000:ℚ) (9998759764272,9998759764275) (by decide +kernel)

private def pt200 : CornerPoint qLo qHi := ⟨pw831,pw831,![pw862,pw863,pw864,pw864]⟩

private def pw865 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw865.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw865 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_sharp box_111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt198 pt197 pt199 pt200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap76Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 true check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 false check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 true check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half false true

private def pw866 := cornerPower qLo qHi (51040771/51200000:ℚ) (9950753449667,9950753449670) (by decide +kernel)

private def pw867 := cornerPower qLo qHi (51159229/51200000:ℚ) (9987381747265,9987381747268) (by decide +kernel)

private def pw868 := cornerPower qLo qHi (51359229/51200000:ℚ) (10049336221252,10049336221256) (by decide +kernel)

private def pt201 : CornerPoint qLo qHi := ⟨pw0,pw831,![pw866,pw867,pw867,pw868]⟩

private def pw869 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap79Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw869.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw869 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt193 pt200 pt190 pt201 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw30,pw21] (by decide +kernel) (gx:=gap79Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 false check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw870 := cornerPower qLo qHi (102326471/102400000:ℚ) (9988621461949,9988621461952) (by decide +kernel)

private def pw871 := cornerPower qLo qHi (102073529/102400000:ℚ) (9949515471722,9949515471726) (by decide +kernel)

private def pw872 := cornerPower qLo qHi (102473529/102400000:ℚ) (10011383318450,10011383318453) (by decide +kernel)

private def pt202 : CornerPoint qLo qHi := ⟨pw831,pw0,![pw870,pw871,pw872,pw871]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt195 pt191 pt200 pt202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap74Cap) (gy:=gap79Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def box_11111111111111111100 : RayRectangle := box_1111111111111111110.half false false

private def box_111111111111111111000 : RayRectangle := box_11111111111111111100.half true false

private def pw873 := cornerPower qLo qHi (1021/1024:ℚ) (9953605356567,9953605356570) (by decide +kernel)

private def pw874 := cornerPower qLo qHi (40835051/40960000:ℚ) (9951693674190,9951693674194) (by decide +kernel)

private def pw875 := cornerPower qLo qHi (40804949/40960000:ℚ) (9940068898435,9940068898438) (by decide +kernel)

private def pw876 := cornerPower qLo qHi (40964949/40960000:ℚ) (10001915101710,10001915101713) (by decide +kernel)

private def pw877 := cornerPower qLo qHi (40924949/40960000:ℚ) (9986440279690,9986440279693) (by decide +kernel)

private def pt203 : CornerPoint qLo qHi := ⟨pw831,pw873,![pw874,pw875,pw876,pw877]⟩

private def pw878 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw879 := cornerPower qLo qHi (40817911/40960000:ℚ) (9945073942554,9945073942557) (by decide +kernel)

private def pw880 := cornerPower qLo qHi (40862089/40960000:ℚ) (9962139470233,9962139470236) (by decide +kernel)

private def pw881 := cornerPower qLo qHi (40942089/40960000:ℚ) (9993070158109,9993070158113) (by decide +kernel)

private def pw882 := cornerPower qLo qHi (41022089/40960000:ℚ) (10024036220136,10024036220139) (by decide +kernel)

private def pt204 : CornerPoint qLo qHi := ⟨pw878,pw831,![pw879,pw880,pw881,pw882]⟩

private def pw883 := cornerPower qLo qHi (12765549/12800000:ℚ) (9957374576009,9957374576012) (by decide +kernel)

private def pw884 := cornerPower qLo qHi (12771951/12800000:ℚ) (9965290538046,9965290538049) (by decide +kernel)

private def pw885 := cornerPower qLo qHi (12796951/12800000:ℚ) (9996224832834,9996224832837) (by decide +kernel)

private def pw886 := cornerPower qLo qHi (12809451/12800000:ℚ) (10011705246230,10011705246233) (by decide +kernel)

private def pt205 : CornerPoint qLo qHi := ⟨pw878,pw873,![pw883,pw884,pw885,pw886]⟩

private def gap80Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw869.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw869 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap81Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1021/1024:ℚ) pw869.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw869 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111111000 :=
  cornerCheck_sharp box_111111111111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt200 pt203 pt204 pt205 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap80Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel)

private def box_111111111111111111001 : RayRectangle := box_11111111111111111100.half true true

private def box_1111111111111111110010 : RayRectangle := box_111111111111111111001.half false false

private def pw887 := cornerPower qLo qHi (51083621/51200000:ℚ) (9963997327655,9963997327658) (by decide +kernel)

private def pw888 := cornerPower qLo qHi (51016379/51200000:ℚ) (9943217388216,9943217388220) (by decide +kernel)

private def pw889 := cornerPower qLo qHi (51216379/51200000:ℚ) (10005070806573,10005070806576) (by decide +kernel)

private def pw890 := cornerPower qLo qHi (51116379/51200000:ℚ) (9974126401529,9974126401532) (by decide +kernel)

private def pt206 : CornerPoint qLo qHi := ⟨pw831,pw878,![pw887,pw888,pw889,pw890]⟩

private def pw891 := cornerPower qLo qHi (408424039/409600000:ℚ) (9954533975534,9954533975537) (by decide +kernel)

private def pw892 := cornerPower qLo qHi (408375961/409600000:ℚ) (9952676769573,9952676769576) (by decide +kernel)

private def pw893 := cornerPower qLo qHi (409575961/409600000:ℚ) (9999069817881,9999069817884) (by decide +kernel)

private def pt207 : CornerPoint qLo qHi := ⟨pw873,pw873,![pw891,pw892,pw893,pw893]⟩

private def pw894 := cornerPower qLo qHi (408742497/409600000:ℚ) (9966838924393,9966838924397) (by decide +kernel)

private def pw895 := cornerPower qLo qHi (408457503/409600000:ℚ) (9955826732503,9955826732506) (by decide +kernel)

private def pw896 := cornerPower qLo qHi (409657503/409600000:ℚ) (10002225191427,10002225191430) (by decide +kernel)

private def pw897 := cornerPower qLo qHi (409257503/409600000:ℚ) (9986750192254,9986750192257) (by decide +kernel)

private def pt208 : CornerPoint qLo qHi := ⟨pw873,pw878,![pw894,pw895,pw896,pw897]⟩

private def pw898 := cornerPower (2-qHi) (2-qLo) (1024/1021:ℚ) (10012184565234,10012184565237) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (511/512:ℚ) pw898.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw898 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111111110010 :=
  cornerCheck_sharp box_1111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt203 pt206 pt207 pt208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private def box_1111111111111111110011 : RayRectangle := box_111111111111111111001.half false true

private def box_11111111111111111100110 : RayRectangle := box_1111111111111111110011.half true false

private def pw899 := cornerPower qLo qHi (2043/2048:ℚ) (9961332266820,9961332266823) (by decide +kernel)

private def pw900 := cornerPower qLo qHi (102145817/102400000:ℚ) (9960685748687,9960685748690) (by decide +kernel)

private def pw901 := cornerPower qLo qHi (102104183/102400000:ℚ) (9954251705052,9954251705056) (by decide +kernel)

private def pw902 := cornerPower qLo qHi (102404183/102400000:ℚ) (10000647458724,10000647458727) (by decide +kernel)

private def pw903 := cornerPower qLo qHi (102354183/102400000:ℚ) (9992909304384,9992909304387) (by decide +kernel)

private def pt209 : CornerPoint qLo qHi := ⟨pw873,pw899,![pw900,pw901,pw902,pw903]⟩

private def pw904 := cornerPower qLo qHi (408656797/409600000:ℚ) (9963526996863,9963526996867) (by decide +kernel)

private def pw905 := cornerPower qLo qHi (408743203/409600000:ℚ) (9966866209871,9966866209874) (by decide +kernel)

private def pw906 := cornerPower qLo qHi (409543203/409600000:ℚ) (9997802308003,9997802308006) (by decide +kernel)

private def pw907 := cornerPower qLo qHi (409743203/409600000:ℚ) (10005541860182,10005541860185) (by decide +kernel)

private def pt210 : CornerPoint qLo qHi := ⟨pw878,pw899,![pw904,pw905,pw906,pw907]⟩

private def pw908 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap83Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (2043/2048:ℚ) pw898.cert.values.hi

private theorem gap83 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((2043/2048:ℚ):ℝ) (gap83Cap:ℝ) :=
  momentBlendGap_rational_separated pw898 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100110 : CornerCheck form profiles criticalQ box_11111111111111111100110 :=
  cornerCheck_sharp box_11111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt207 pt209 pt205 pt210 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap82Cap) (gy:=gap83Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap83) hp (by decide +kernel)

private def box_11111111111111111100111 : RayRectangle := box_1111111111111111110011.half true true

private def pw909 := cornerPower qLo qHi (204408013/204800000:ℚ) (9969680820167,9969680820170) (by decide +kernel)

private def pw910 := cornerPower qLo qHi (204391987/204800000:ℚ) (9968441973636,9968441973640) (by decide +kernel)

private def pw911 := cornerPower qLo qHi (204791987/204800000:ℚ) (9999379875039,9999379875042) (by decide +kernel)

private def pt211 : CornerPoint qLo qHi := ⟨pw878,pw878,![pw909,pw910,pw911,pw911]⟩

private def pw912 := cornerPower (2-qHi) (2-qLo) (2048/2043:ℚ) (10010150288631,10010150288634) (by decide +kernel)

private def gap84Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (511/512:ℚ) pw912.cert.values.hi

private theorem gap84 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap84Cap:ℝ) :=
  momentBlendGap_rational_separated pw912 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100111 : CornerCheck form profiles criticalQ box_11111111111111111100111 :=
  cornerCheck_sharp box_11111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt209 pt208 pt210 pt211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw21] (by decide +kernel) (gx:=gap82Cap) (gy:=gap84Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap84) hp (by decide +kernel)

private theorem check_1111111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111111110011 :=
  cornerCheck_split box_1111111111111111110011 true check_11111111111111111100110 check_11111111111111111100111

private theorem check_111111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111111001 :=
  cornerCheck_split box_111111111111111111001 false check_1111111111111111110010 check_1111111111111111110011

private theorem check_11111111111111111100 : CornerCheck form profiles criticalQ box_11111111111111111100 :=
  cornerCheck_split box_11111111111111111100 true check_111111111111111111000 check_111111111111111111001

private def box_11111111111111111101 : RayRectangle := box_1111111111111111110.half false true

private def pw913 := cornerPower qLo qHi (102240771/102400000:ℚ) (9975365508729,9975365508733) (by decide +kernel)

private def pw914 := cornerPower qLo qHi (102359229/102400000:ℚ) (9993690138624,9993690138627) (by decide +kernel)

private def pw915 := cornerPower qLo qHi (102559229/102400000:ℚ) (10024656908990,10024656908993) (by decide +kernel)

private def pt212 : CornerPoint qLo qHi := ⟨pw0,pw878,![pw913,pw914,pw914,pw915]⟩

private def pw916 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap85Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw916.cert.values.hi

private theorem gap85 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap85Cap:ℝ) :=
  momentBlendGap_rational_separated pw916 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111101 : CornerCheck form profiles criticalQ box_11111111111111111101 :=
  cornerCheck_sharp box_11111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt204 pt211 pt201 pt212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw30,pw21] (by decide +kernel) (gx:=gap85Cap) (gy:=gap80Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) hp (by decide +kernel)

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_split box_1111111111111111110 false check_11111111111111111100 check_11111111111111111101

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw917 := cornerPower qLo qHi (204726471/204800000:ℚ) (9994310133335,9994310133338) (by decide +kernel)

private def pw918 := cornerPower qLo qHi (204473529/204800000:ℚ) (9974745948028,9974745948031) (by decide +kernel)

private def pw919 := cornerPower qLo qHi (204873529/204800000:ℚ) (10005691061763,10005691061766) (by decide +kernel)

private def pt213 : CornerPoint qLo qHi := ⟨pw878,pw0,![pw917,pw918,pw919,pw918]⟩

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt206 pt202 pt211 pt213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw21,pw30] (by decide +kernel) (gx:=gap80Cap) (gy:=gap85Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap85) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_11111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_split box_1111111111111111111 false check_11111111111111111110 check_11111111111111111111

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_split box_111111111111111111 true check_1111111111111111110 check_1111111111111111111

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 false check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 true check_11111111111111110 check_11111111111111111

private theorem check_111111111111111 : CornerCheck form profiles criticalQ box_111111111111111 :=
  cornerCheck_split box_111111111111111 false check_1111111111111110 check_1111111111111111

private theorem check_11111111111111 : CornerCheck form profiles criticalQ box_11111111111111 :=
  cornerCheck_split box_11111111111111 true check_111111111111110 check_111111111111111

private theorem check_1111111111111 : CornerCheck form profiles criticalQ box_1111111111111 :=
  cornerCheck_split box_1111111111111 false check_11111111111110 check_11111111111111

private theorem check_111111111111 : CornerCheck form profiles criticalQ box_111111111111 :=
  cornerCheck_split box_111111111111 true check_1111111111110 check_1111111111111

private theorem check_11111111111 : CornerCheck form profiles criticalQ box_11111111111 :=
  cornerCheck_split box_11111111111 false check_111111111110 check_111111111111

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_split box_1111111111 true check_11111111110 check_11111111111

private theorem check_111111111 : CornerCheck form profiles criticalQ box_111111111 :=
  cornerCheck_split box_111111111 false check_1111111110 check_1111111111

private theorem check_11111111 : CornerCheck form profiles criticalQ box_11111111 :=
  cornerCheck_split box_11111111 true check_111111110 check_111111111

private theorem check_1111111 : CornerCheck form profiles criticalQ box_1111111 :=
  cornerCheck_split box_1111111 false check_11111110 check_11111111

private theorem check_111111 : CornerCheck form profiles criticalQ box_111111 :=
  cornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (19/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (17/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(2491987/20000000:ℚ), (8226471/20000000:ℚ), (4640771/10000000:ℚ)], ![(2491987/20000000:ℚ), (8026471/20000000:ℚ), (4740771/10000000:ℚ)], ![(2041987/20000000:ℚ), (8676471/20000000:ℚ), (4640771/10000000:ℚ)], ![(1841987/20000000:ℚ), (8676471/20000000:ℚ), (4740771/10000000:ℚ)], ![(23/200:ℚ), (83/200:ℚ), (47/100:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)]]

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

end HlawkaHalfThinBandBox00111Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (19/200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (163/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (17/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (159/400:ℚ), (29/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(2491987/20000000:ℚ), (8226471/20000000:ℚ), (4640771/10000000:ℚ)], ![(2491987/20000000:ℚ), (8026471/20000000:ℚ), (4740771/10000000:ℚ)], ![(2041987/20000000:ℚ), (8676471/20000000:ℚ), (4640771/10000000:ℚ)], ![(1841987/20000000:ℚ), (8676471/20000000:ℚ), (4740771/10000000:ℚ)], ![(23/200:ℚ), (83/200:ℚ), (47/100:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(41/400:ℚ), (171/400:ℚ), (47/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox00111Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox00111Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

