-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:07:40.150559+00:00
-- url     : https://prove2.me/submissions/2d11c099-696f-4c4a-a162-5348fe5de26e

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

namespace HlawkaHalfThinBandBox00100110Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(9787/10000:ℚ), (3087/4000:ℚ), (-15009/20000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (339/800:ℚ), (57/800:ℚ), (3/200:ℚ)] ![(86037/1000000:ℚ), (174587/400000:ℚ), (954991/2000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)] ![(86037/1000000:ℚ), (174087/400000:ℚ), (957491/2000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(82287/1000000:ℚ), (174087/400000:ℚ), (964991/2000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (351/800:ℚ), (9/160:ℚ), (3/200:ℚ)] ![(71037/1000000:ℚ), (180587/400000:ℚ), (954991/2000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)] ![(69787/1000000:ℚ), (180587/400000:ℚ), (957491/2000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (3/50:ℚ), (1/100:ℚ)] ![(69787/1000000:ℚ), (179087/400000:ℚ), (964991/2000000:ℚ)],
  cornerProfileOf 2 ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(131787/1600000:ℚ), (276687/640000:ℚ), (1552991/3200000:ℚ)],
  cornerProfileOf 2 ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(105787/1600000:ℚ), (287087/640000:ℚ), (1552991/3200000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (339/800:ℚ), (49/800:ℚ), (3/200:ℚ)] ![(61/800:ℚ), (351/800:ℚ), (97/200:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)] ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (343/800:ℚ), (9/160:ℚ), (3/200:ℚ)] ![(57/800:ℚ), (71/160:ℚ), (97/200:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)]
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

private def diagRadius : ℚ := (1/1024:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (15009/20000:ℚ) (6344387021286,6344387021308) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (55009/20000:ℚ) (49709394529183,49709394529723) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (64601/80000:ℚ) (7125823302969,7125823302988) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (24601/80000:ℚ) (1542700788741,1542700788764) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (184601/80000:ℚ) (37633076311787,37633076312125) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (3087/4000:ℚ) (6632155358384,6632155358405) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (4913/4000:ℚ) (13852118135704,13852118135738) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (13261/16000:ℚ) (7426022851066,7426022851083) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (5261/16000:ℚ) (1715462385872,1715462385895) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (18739/16000:ℚ) (12846070934320,12846070934345) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw13 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw13.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (64/177:ℚ) (6556004103482,6556004103556) (by decide +kernel)

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_sharp box_00 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw15,pw16,pw17] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_01 : RayRectangle := box_0.half true true

private def pw18 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (34583/40000:ℚ) (7940257873351,7940257873367) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (5417/40000:ℚ) (420508935647,420508935659) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (74583/40000:ℚ) (26844722982125,26844722982307) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw19,pw20,pw19,pw21]⟩

private def pw22 := cornerPower qLo qHi (7087/8000:ℚ) (8252533577465,8252533577479) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (913/8000:ℚ) (320615046915,320615046926) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8913/8000:ℚ) (11868299640398,11868299640414) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw0,pw18,![pw22,pw23,pw24,pw23]⟩

private def gap2Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw25 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw26 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw27 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/37:ℚ) (7061426198534,7061426198600) (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_sharp box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw25,pw26,pw27,pw28] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw29 := cornerPower qLo qHi (142897/160000:ℚ) (8359557703255,8359557703268) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (57103/160000:ℚ) (1953399190598,1953399190622) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (262897/160000:ℚ) (21969590608443,21969590608562) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw29,pw30,pw29,pw31]⟩

private def pw32 := cornerPower qLo qHi (35009/40000:ℚ) (8095840023518,8095840023533) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (4991/40000:ℚ) (369314285126,369314285137) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw18,pw18,![pw32,pw33,pw33,pw32]⟩

private def pw34 := cornerPower qLo qHi (144601/160000:ℚ) (8518104825342,8518104825354) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (55399/160000:ℚ) (1861819832138,1861819832162) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (15399/160000:ℚ) (244727961599,244727961608) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (104601/160000:ℚ) (5098483874601,5098483874627) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw18,pw12,![pw34,pw35,pw36,pw37]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt6 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw39,pw41] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw42 := cornerPower qLo qHi (73731/80000:ℚ) (8786767731192,8786767731203) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (46269/80000:ℚ) (4198518948250,4198518948278) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (113731/80000:ℚ) (17464840780562,17464840780630) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw42,pw43,pw42,pw44]⟩

private def pw45 := cornerPower qLo qHi (143749/160000:ℚ) (8438693840318,8438693840330) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (56251/160000:ℚ) (1907406657222,1907406657247) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (63749/160000:ℚ) (2325814725453,2325814725479) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (183749/160000:ℚ) (12452718581920,12452718581941) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw45,pw46,pw47,pw48]⟩

private def pw49 := cornerPower qLo qHi (74157/80000:ℚ) (8867368710275,8867368710285) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (45843/80000:ℚ) (4137416021277,4137416021304) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (34157/80000:ℚ) (2595264262962,2595264262988) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw49,pw50,pw51,pw49]⟩

private def pw52 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw52.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw57 := cornerPower qLo qHi (74583/80000:ℚ) (8948240994097,8948240994107) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (45417/80000:ℚ) (4076644340715,4076644340743) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (5417/80000:ℚ) (140169645215,140169645222) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (34583/80000:ℚ) (2646752624449,2646752624475) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw18,pw3,![pw57,pw58,pw59,pw60]⟩

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw63 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt8 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw61,pw62,pw63] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw64 := cornerPower qLo qHi (29261/32000:ℚ) (8677748651708,8677748651719) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (10739/32000:ℚ) (1771873676471,1771873676495) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (34739/32000:ℚ) (11390200983815,11390200983828) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw64,pw65,pw66,pw65]⟩

private def gap6Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt8 pt5 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw40,pw67,pw25] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw68 := cornerPower qLo qHi (145453/160000:ℚ) (8597789985039,8597789985050) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (54547/160000:ℚ) (1816641293569,1816641293593) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (94547/160000:ℚ) (4343902649037,4343902649065) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (25453/160000:ℚ) (542745267823,542745267837) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (75009/80000:ℚ) (9029383938423,9029383938432) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (44991/80000:ℚ) (4016205192596,4016205192624) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (4991/80000:ℚ) (123104761708,123104761714) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw72,pw73,pw73,pw74]⟩

private def gap7Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt12 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw61,pw54,pw76] (by decide +kernel) (gx:=gap7Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw77 := cornerPower qLo qHi (15087/16000:ℚ) (9110796904201,9110796904210) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (8913/16000:ℚ) (3956099880135,3956099880162) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (16913/16000:ℚ) (10919396902651,10919396902661) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw77,pw78,pw79,pw78]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw80 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw81 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt13 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw80,pw81,pw80] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw82 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (152027/160000:ℚ) (9221785364653,9221785364661) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (127973/160000:ℚ) (7018689843146,7018689843166) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (192027/160000:ℚ) (13353530319094,13353530319123) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw82,![pw83,pw84,pw83,pw85]⟩

private def pw86 := cornerPower qLo qHi (152879/160000:ℚ) (9303832535214,9303832535222) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (127121/160000:ℚ) (6944772047892,6944772047912) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (72879/160000:ℚ) (2875460763516,2875460763543) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (112879/160000:ℚ) (5752642121618,5752642121643) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw82,![pw86,pw87,pw88,pw89]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt17 pt11 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw75,pw92] (by decide +kernel) (gx:=gap1Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw93 := cornerPower qLo qHi (9787/10000:ℚ) (9664512411070,9664512411075) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (10213/10000:ℚ) (10339694040260,10339694040266) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw93,pw94,pw93,pw93]⟩

private def pw95 := cornerPower qLo qHi (39361/40000:ℚ) (9747987908169,9747987908173) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (40639/40000:ℚ) (10254378197714,10254378197719) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (19361/40000:ℚ) (3166119263544,3166119263571) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw95,pw96,pw97,pw97]⟩

private def pw98 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw98.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw99 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw100,pw99,pw101] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw102 := cornerPower qLo qHi (7437/8000:ℚ) (8907770979481,8907770979491) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (4563/8000:ℚ) (4106988695216,4106988695243) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (1437/8000:ℚ) (657959722581,657959722596) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (5437/8000:ℚ) (5421921222136,5421921222161) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (30661/32000:ℚ) (9344956626400,9344956626407) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (25339/32000:ℚ) (6907921562973,6907921562993) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (6661/32000:ℚ) (831137440626,831137440643) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (14661/32000:ℚ) (2902146235445,2902146235473) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw12,pw82,![pw106,pw107,pw108,pw109]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw52.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw110 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw111,pw53] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw112 := cornerPower qLo qHi (148953/160000:ℚ) (8927997523643,8927997523653) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (91047/160000:ℚ) (4091806136465,4091806136493) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (8953/160000:ℚ) (103606496641,103606496647) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (88953/160000:ℚ) (3943655215253,3943655215281) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (76759/80000:ℚ) (9365543764597,9365543764604) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (63241/80000:ℚ) (6889523467716,6889523467736) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (6759/80000:ℚ) (199070218318,199070218326) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (26759/80000:ℚ) (1762625160394,1762625160417) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw38,pw82,![pw116,pw117,pw118,pw119]⟩

private def pw120 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw121.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw122 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw123 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw122,pw123] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw124 := cornerPower qLo qHi (153731/160000:ℚ) (9386147618343,9386147618350) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (126269/160000:ℚ) (6871143487446,6871143487466) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6269/160000:ℚ) (58895463466,58895463471) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33731/160000:ℚ) (848050059068,848050059085) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw18,pw82,![pw124,pw125,pw126,pw127]⟩

private def gap13Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt12 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw128,pw80] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw129 := cornerPower qLo qHi (15787/16000:ℚ) (9789824941624,9789824941629) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (16213/16000:ℚ) (10211818181188,10211818181192) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3787/16000:ℚ) (1018805671842,1018805671861) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw129,pw130,pw131,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt20 pt22 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw100,pw133,pw134] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw135 := cornerPower qLo qHi (158083/160000:ℚ) (9810768247087,9810768247092) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (161917/160000:ℚ) (10190562680196,10190562680201) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (18083/160000:ℚ) (315703246623,315703246634) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw135,pw136,pw137,pw137]⟩

private def pw138 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw52,pw111] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw139 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (311601/320000:ℚ) (9587202117929,9587202117935) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (288399/320000:ℚ) (8480648665194,8480648665206) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (31601/320000:ℚ) (254918172881,254918172890) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (71601/320000:ℚ) (931983925261,931983925279) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw38,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (307249/320000:ℚ) (9375843602628,9375843602635) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (252751/320000:ℚ) (6880331212416,6880331212437) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (7249/320000:ℚ) (24713812871,24713812875) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (87249/320000:ℚ) (1274863756244,1274863756265) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw120,pw82,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (155907/160000:ℚ) (9597591230385,9597591230390) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (144093/160000:ℚ) (8470723446550,8470723446563) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (5907/160000:ℚ) (53596965692,53596965697) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (25907/160000:ℚ) (558168882938,558168882952) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw120,pw139,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw153 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw153.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw98.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw98 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt28 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw154,pw26] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw155 := cornerPower qLo qHi (312027/320000:ℚ) (9607984495031,9607984495037) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (287973/320000:ℚ) (8460802518140,8460802518153) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (7973/320000:ℚ) (28738752457,28738752461) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (32027/320000:ℚ) (260386246756,260386246765) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw18,pw139,![pw155,pw156,pw157,pw158]⟩

private def gap16Cap : ℚ := 4*(pw152.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw152 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw159 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw160 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_sharp box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt25 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw159,pw160] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw161 := cornerPower qLo qHi (316379/320000:ℚ) (9821246092956,9821246092960) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (323621/320000:ℚ) (10179941060418,10179941060422) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16379/320000:ℚ) (89956218919,89956218925) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw120,pw0,![pw161,pw162,pw163,pw163]⟩

private def pw164 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw164.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_sharp box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt27 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw121,pw165] (by decide +kernel) (gx:=gap14Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw166 := cornerPower qLo qHi (19787/20000:ℚ) (9831728066043,9831728066047) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (20213/20000:ℚ) (10169323529272,10169323529276) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (213/20000:ℚ) (7471763229,7471763233) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw18,pw0,![pw166,pw167,pw168,pw168]⟩

private def pw169 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_sharp box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt31 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw153,pw169] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw170 := cornerPower qLo qHi (149379/160000:ℚ) (8968501380807,8968501380817) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (90621/160000:ℚ) (4061503328159,4061503328186) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (30621/160000:ℚ) (727507468992,727507469008) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (49379/160000:ℚ) (1551506160371,1551506160394) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (19243/20000:ℚ) (9406768178022,9406768178029) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (15757/20000:ℚ) (6852781634839,6852781634859) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3257/20000:ℚ) (563265513054,563265513068) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (1743/20000:ℚ) (209104584531,209104584539) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw38,pw82,![pw174,pw175,pw176,pw177]⟩

private def gap18Cap : ℚ := 4*(pw120.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw178 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt25 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw178,pw62] (by decide +kernel) (gx:=gap18Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw179 := cornerPower qLo qHi (18699/20000:ℚ) (8988778673758,8988778673768) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (11301/20000:ℚ) (4046383119057,4046383119084) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (6301/20000:ℚ) (1603061900427,1603061900450) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (3699/20000:ℚ) (689141822261,689141822277) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw179,pw180,pw181,pw182]⟩

private def pw183 := cornerPower qLo qHi (154157/160000:ℚ) (9427405434037,9427405434044) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (125843/160000:ℚ) (6834437922602,6834437922622) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (45843/160000:ℚ) (1379138673757,1379138673779) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (5843/160000:ℚ) (52679496074,52679496079) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw12,pw82,![pw183,pw184,pw185,pw186]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw121.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw121 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw187 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw188 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw187,pw188] (by decide +kernel) (gx:=gap19Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw189 := cornerPower qLo qHi (154583/160000:ℚ) (9468729996779,9468729996786) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (125417/160000:ℚ) (6797804970215,6797804970236) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (85417/160000:ℚ) (3698092643780,3698092643808) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (45417/160000:ℚ) (1358881446904,1358881446925) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw3,pw82,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt15 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw110,pw80,pw193] (by decide +kernel) (gx:=gap5Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw194 := cornerPower qLo qHi (12307/12800:ℚ) (9396455810541,9396455810548) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (10093/12800:ℚ) (6861960294391,6861960294412) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (1293/12800:ℚ) (264236735199,264236735209) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1907/12800:ℚ) (489169142398,489169142411) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw120,pw82,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower qLo qHi (3903/4000:ℚ) (9618381910691,9618381910697) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (3597/4000:ℚ) (8450885881282,8450885881294) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (347/4000:ℚ) (207585467003,207585467012) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (153/4000:ℚ) (56692287632,56692287637) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw120,pw139,![pw198,pw199,pw200,pw201]⟩

private def gap20Cap : ℚ := 4*(pw152.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw152 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_sharp box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt31 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw154,pw122] (by decide +kernel) (gx:=gap20Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw202 := cornerPower qLo qHi (312453/320000:ℚ) (9628783476190,9628783476195) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (287547/320000:ℚ) (8440973537292,8440973537304) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (47547/320000:ℚ) (487089177457,487089177470) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (7547/320000:ℚ) (26343328921,26343328926) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw38,pw139,![pw202,pw203,pw204,pw205]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw153.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw206 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt35 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw169,pw206] (by decide +kernel) (gx:=gap21Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw207 := cornerPower qLo qHi (63361/64000:ℚ) (9842214165197,9842214165201) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (64639/64000:ℚ) (10158710087876,10158710087880) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (4639/64000:ℚ) (156145729742,156145729749) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw120,pw0,![pw207,pw208,pw209,pw209]⟩

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt40 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw128,pw154] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw210 := cornerPower qLo qHi (158509/160000:ℚ) (9852704389266,9852704389270) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (161491/160000:ℚ) (10148100737349,10148100737353) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (21491/160000:ℚ) (415077575227,415077575238) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw210,pw211,pw212,pw212]⟩

private def pw213 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt42 pt41 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw206,pw213] (by decide +kernel) (gx:=gap21Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw214 := cornerPower qLo qHi (312879/320000:ℚ) (9649599052005,9649599052010) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (287121/320000:ℚ) (8421161733198,8421161733210) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (87121/320000:ℚ) (1271900659381,1271900659402) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (47121/320000:ℚ) (480190386770,480190386782) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw12,pw139,![pw214,pw215,pw216,pw217]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt41 pt37 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw193,pw206] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw218 := cornerPower qLo qHi (79361/80000:ℚ) (9873697207547,9873697207551) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (80639/80000:ℚ) (10126894313379,10126894313383) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (20639/80000:ℚ) (1167900776404,1167900776424) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw218,pw219,pw220,pw220]⟩

private def pw221 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt43 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw160,pw221] (by decide +kernel) (gx:=gap19Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw222 := cornerPower qLo qHi (313731/320000:ℚ) (9691279950100,9691279950105) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (286269/320000:ℚ) (8381589697587,8381589697600) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (166269/320000:ℚ) (3542695561859,3542695561887) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (126269/320000:ℚ) (2290381162480,2290381162506) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw139,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt44 pt38 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw226,pw227] (by decide +kernel) (gx:=gap5Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw228 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (62661/64000:ℚ) (9670431213096,9670431213101) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (57339/64000:ℚ) (8401367116431,8401367116444) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (25339/64000:ℚ) (2302640520989,2302640521015) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (17339/64000:ℚ) (1262057444761,1262057444782) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw228,pw139,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower qLo qHi (31787/32000:ℚ) (9894706511697,9894706511700) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (32213/32000:ℚ) (10105704266332,10105704266335) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (12213/32000:ℚ) (2172533127061,2172533127086) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw228,pw0,![pw233,pw234,pw235,pw235]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw52.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw52 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw236 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw227,pw236] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw237 := cornerPower qLo qHi (39787/40000:ℚ) (9915732292540,9915732292544) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (40213/40000:ℚ) (10084530605191,10084530605195) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (20213/40000:ℚ) (3389774509755,3389774509783) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw237,pw238,pw239,pw239]⟩

private def pw240 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap23Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw240.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw240 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw241 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw242 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_sharp box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw241,pw242] (by decide +kernel) (gx:=gap23Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw243 := cornerPower qLo qHi (31087/32000:ℚ) (9551579058088,9551579058094) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (24913/32000:ℚ) (6724757312363,6724757312384) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (32913/32000:ℚ) (10455968490571,10455968490578) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw82,![pw243,pw244,pw245,pw244]⟩

private def pw246 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt38 pt16 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw110,pw246,pw15] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw247 := cornerPower qLo qHi (155009/160000:ℚ) (9510121230165,9510121230172) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (124991/160000:ℚ) (6761244732550,6761244732571) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (84991/160000:ℚ) (3668903076234,3668903076262) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw82,pw82,![pw247,pw248,pw248,pw249]⟩

private def pw250 := cornerPower qLo qHi (314583/320000:ℚ) (9733027114481,9733027114486) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (285417/320000:ℚ) (8342086496158,8342086496171) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (245417/320000:ℚ) (6566598529036,6566598529058) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (205417/320000:ℚ) (4953055215621,4953055215648) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw82,pw139,![pw250,pw251,pw252,pw253]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt46 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw39,pw15,pw76] (by decide +kernel) (gx:=gap9Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw254 := cornerPower qLo qHi (63087/64000:ℚ) (9774840470603,9774840470607) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (56913/64000:ℚ) (8302652214117,8302652214130) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (64913/64000:ℚ) (10227046360166,10227046360170) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw139,![pw254,pw255,pw256,pw255]⟩

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt52 pt50 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw39,pw100,pw25] (by decide +kernel) (gx:=gap10Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw257 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (632027/640000:ℚ) (9803269038899,9803269038904) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (607973/640000:ℚ) (9218540781924,9218540781932) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (327973/640000:ℚ) (3465923759888,3465923759916) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (287973/640000:ℚ) (2820267506045,2820267506072) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw257,![pw258,pw259,pw260,pw261]⟩

private def pw262 := cornerPower qLo qHi (633731/640000:ℚ) (9845193363460,9845193363464) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (606269/640000:ℚ) (9177623180107,9177623180115) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (486269/640000:ℚ) (6470064355244,6470064355266) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (446269/640000:ℚ) (5647047147668,5647047147692) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw82,pw257,![pw262,pw263,pw264,pw265]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw164.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw164 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw266 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw75,pw15,pw266] (by decide +kernel) (gx:=gap9Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw267 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (632879/640000:ℚ) (9824222947396,9824222947400) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (607121/640000:ℚ) (9198073583658,9198073583666) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (407121/640000:ℚ) (4882293269093,4882293269120) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (367121/640000:ℚ) (4144159081728,4144159081756) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw267,pw257,![pw268,pw269,pw270,pw271]⟩

private def pw272 := cornerPower qLo qHi (159361/160000:ℚ) (9936774540922,9936774540926) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (160639/160000:ℚ) (10063373338960,10063373338964) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (100639/160000:ℚ) (4795810164493,4795810164519) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw267,pw0,![pw272,pw273,pw274,pw274]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw13.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw53.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw275 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt49 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw275,pw275] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw276 := cornerPower qLo qHi (79787/80000:ℚ) (9957833247704,9957833247707) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (80213/80000:ℚ) (10042232476658,10042232476661) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (60213/80000:ℚ) (6374058852937,6374058852960) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw82,pw0,![pw276,pw277,pw278,pw278]⟩

private def pw279 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw279.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw279 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw280 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt57 pt55 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw280,pw280] (by decide +kernel) (gx:=gap27Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw281 := cornerPower qLo qHi (127087/128000:ℚ) (9887183681451,9887183681454) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (120913/128000:ℚ) (9136772796333,9136772796342) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (128913/128000:ℚ) (10113288022715,10113288022719) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw257,![pw281,pw282,pw283,pw282]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt55 pt53 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw75,pw138,pw75] (by decide +kernel) (gx:=gap10Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw284 := cornerPower qLo qHi (634583/640000:ℚ) (9866180277877,9866180277881) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (605417/640000:ℚ) (9157189581062,9157189581070) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (565417/640000:ℚ) (8216964399151,8216964399165) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (525417/640000:ℚ) (7314876275545,7314876275564) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw139,pw257,![pw284,pw285,pw286,pw287]⟩

private def pw288 := cornerPower qLo qHi (159787/160000:ℚ) (9978908403764,9978908403767) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (160213/160000:ℚ) (10021108027320,10021108027323) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (140213/160000:ℚ) (8112064659921,8112064659936) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw139,pw0,![pw288,pw289,pw290,pw290]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw25,pw25] (by decide +kernel) (gx:=gap15Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw291 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (1273731/1280000:ℚ) (9922485257638,9922485257641) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (1246269/1280000:ℚ) (9585556336904,9585556336910) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (1126269/1280000:ℚ) (8164452350823,8164452350837) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (1086269/1280000:ℚ) (7709667125764,7709667125781) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw139,pw291,![pw292,pw293,pw294,pw295]⟩

private def pw296 := cornerPower qLo qHi (255087/256000:ℚ) (9943532790316,9943532790319) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (248913/256000:ℚ) (9564791889887,9564791889893) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (256913/256000:ℚ) (10056585135503,10056585135506) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw291,![pw296,pw297,pw298,pw297]⟩

private def pw299 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw53.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw53 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt59 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw99,pw138,pw99] (by decide +kernel) (gx:=gap17Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw300 := cornerPower qLo qHi (1274583/1280000:ℚ) (9933006966473,9933006966476) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (1245417/1280000:ℚ) (9575172036029,9575172036035) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (1205417/1280000:ℚ) (9092343097884,9092343097892) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (1165417/1280000:ℚ) (8618797229262,8618797229274) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw257,pw291,![pw300,pw301,pw302,pw303]⟩

private def pw304 := cornerPower qLo qHi (319787/320000:ℚ) (9989452147428,9989452147431) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (320213/320000:ℚ) (10010551960340,10010551960344) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (300213/320000:ℚ) (9037828010525,9037828010534) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw257,pw0,![pw304,pw305,pw306,pw306]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw90.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt61 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw75,pw75] (by decide +kernel) (gx:=gap24Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw307 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (2553731/2560000:ℚ) (9961214801222,9961214801225) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2526269/2560000:ℚ) (9791968904706,9791968904710) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (2406269/2560000:ℚ) (9065070429688,9065070429697) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2366269/2560000:ℚ) (8827394940473,8827394940484) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw257,pw307,![pw308,pw309,pw310,pw311]⟩

private def pw312 := cornerPower qLo qHi (511087/512000:ℚ) (9971751643513,9971751643516) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (504913/512000:ℚ) (9781502601313,9781502601318) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (512913/512000:ℚ) (10028277837926,10028277837929) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw307,![pw312,pw313,pw314,pw313]⟩

private def pw315 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw90.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw90 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap26Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw316 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (5112027/5120000:ℚ) (9975329786761,9975329786764) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (5087973/5120000:ℚ) (9901037807463,9901037807466) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (4807973/5120000:ℚ) (9051445437488,9051445437497) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (4767973/5120000:ℚ) (8932382766728,8932382766738) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw257,pw316,![pw317,pw318,pw319,pw320]⟩

private def pw321 := cornerPower qLo qHi (1023087/1024000:ℚ) (9985872135211,9985872135214) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1016913/1024000:ℚ) (9890528613676,9890528613680) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1024913/1024000:ℚ) (10014135235145,10014135235148) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw0,pw316,![pw321,pw322,pw323,pw322]⟩

private def pw324 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw99.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap26Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw325 := cornerPower qLo qHi (5113731/5120000:ℚ) (9980600447253,9980600447257) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (5086269/5120000:ℚ) (9895782695687,9895782695691) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (4966269/5120000:ℚ) (9528302535613,9528302535619) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (4926269/5120000:ℚ) (9406952797745,9406952797752) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw291,pw316,![pw325,pw326,pw327,pw328]⟩

private def pw329 := cornerPower qLo qHi (639787/640000:ℚ) (9994725560171,9994725560174) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (640213/640000:ℚ) (10005275466769,10005275466772) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (620213/640000:ℚ) (9514424490923,9514424490929) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw291,pw0,![pw329,pw330,pw331,pw331]⟩

private def pw332 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw332.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw332 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt65 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw99,pw99] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw333 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (10232027/10240000:ℚ) (9987662082119,9987662082122) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (10207973/10240000:ℚ) (9950473497602,9950473497606) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (9927973/10240000:ℚ) (9521362580064,9521362580070) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (9887973/10240000:ℚ) (9460632321073,9460632321080) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw291,pw333,![pw334,pw335,pw336,pw337]⟩

private def pw338 := cornerPower qLo qHi (2047087/2048000:ℚ) (9992935146140,9992935146143) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (2040913/2048000:ℚ) (9945208715508,9945208715511) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (2048913/2048000:ℚ) (10007066696447,10007066696450) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw333,![pw338,pw339,pw340,pw339]⟩

private def pw341 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw332.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw332 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt72 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap29Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw342 := cornerPower qLo qHi (10233731/10240000:ℚ) (9990298485729,9990298485732) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (10206269/10240000:ℚ) (9947840978011,9947840978014) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (10086269/10240000:ℚ) (9763099859259,9763099859264) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (10046269/10240000:ℚ) (9701803899151,9701803899156) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw307,pw333,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower qLo qHi (1279787/1280000:ℚ) (9997362651708,9997362651711) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1280213/1280000:ℚ) (10002637605025,10002637605028) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1260213/1280000:ℚ) (9756097256981,9756097256985) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw307,pw0,![pw346,pw347,pw348,pw348]⟩

private def pw349 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw349.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw349 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt71 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw132,pw132] (by decide +kernel) (gx:=gap30Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw350 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (20472027/20480000:ℚ) (9993830338357,9993830338361) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (20447973/20480000:ℚ) (9975225404655,9975225404658) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (20167973/20480000:ℚ) (9759598326324,9759598326328) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (20127973/20480000:ℚ) (9728936599994,9728936599999) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw307,pw350,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (4095087/4096000:ℚ) (9996467342724,9996467342727) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (4088913/4096000:ℚ) (9972590469929,9972590469932) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (4096913/4096000:ℚ) (10003533117920,10003533117923) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw350,![pw355,pw356,pw357,pw356]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw99.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw358 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw349.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw349 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt76 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw359 := cornerPower qLo qHi (20473731/20480000:ℚ) (9995148808445,9995148808448) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (20446269/20480000:ℚ) (9973907905178,9973907905181) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (20326269/20480000:ℚ) (9881287906663,9881287906667) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (20286269/20480000:ℚ) (9850485492277,9850485492281) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw316,pw350,![pw359,pw360,pw361,pw362]⟩

private def pw363 := cornerPower qLo qHi (2559787/2560000:ℚ) (9998681293760,9998681293763) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (2560213/2560000:ℚ) (10001318770421,10001318770424) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2540213/2560000:ℚ) (9877770787130,9877770787134) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw316,pw0,![pw363,pw364,pw365,pw365]⟩

private def pw366 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw366.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw366 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt75 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw132,pw132] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw367 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (40952027/40960000:ℚ) (9996914993517,9996914993520) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (40927973/40960000:ℚ) (9987609867212,9987609867215) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (40647973/40960000:ℚ) (9879529289133,9879529289136) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (40607973/40960000:ℚ) (9864124657791,9864124657795) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw316,pw367,![pw368,pw369,pw370,pw371]⟩

private def pw372 := cornerPower qLo qHi (8191087/8192000:ℚ) (9998233613778,9998233613781) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (8184913/8192000:ℚ) (9986291764256,9986291764259) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (8192913/8192000:ℚ) (10001766501381,10001766501384) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw367,![pw372,pw373,pw374,pw373]⟩

private def pw375 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw366.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw366 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt77 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap32Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw376 := cornerPower qLo qHi (40953731/40960000:ℚ) (9997574295624,9997574295627) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (40926269/40960000:ℚ) (9986950807708,9986950807711) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (40806269/40960000:ℚ) (9940578550264,9940578550267) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (40766269/40960000:ℚ) (9925138837799,9925138837802) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw333,pw367,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (5119787/5120000:ℚ) (9999340638856,9999340638859) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (5120213/5120000:ℚ) (10000659377187,10000659377190) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (5100213/5120000:ℚ) (9938816045351,9938816045355) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw333,pw0,![pw380,pw381,pw382,pw382]⟩

private def pw383 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw383.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw383 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt79 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw132,pw132] (by decide +kernel) (gx:=gap33Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw384 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (81912027/81920000:ℚ) (9998457452844,9998457452847) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (81887973/81920000:ℚ) (9993804224942,9993804224945) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (81607973/81920000:ℚ) (9939697283390,9939697283393) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (81567973/81920000:ℚ) (9931976572658,9931976572662) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw333,pw384,![pw385,pw386,pw387,pw388]⟩

private def pw389 := cornerPower qLo qHi (16383087/16384000:ℚ) (9999116792493,9999116792496) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (16376913/16384000:ℚ) (9993145014606,9993145014609) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (16384913/16384000:ℚ) (10000883236295,10000883236298) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw384,![pw389,pw390,pw391,pw390]⟩

private def pw392 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw383.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw383 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw393 := cornerPower qLo qHi (81913731/81920000:ℚ) (9998787120663,9998787120666) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (81886269/81920000:ℚ) (9993474617768,9993474617771) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (81766269/81920000:ℚ) (9970272937139,9970272937142) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (81726269/81920000:ℚ) (9962543467411,9962543467414) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw350,pw384,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (10239787/10240000:ℚ) (9999670317422,9999670317425) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (10240213/10240000:ℚ) (10000329686587,10000329686590) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (10220213/10240000:ℚ) (9969390699570,9969390699573) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw350,pw0,![pw397,pw398,pw399,pw399]⟩

private def pw400 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw400.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw400 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw132,pw132] (by decide +kernel) (gx:=gap36Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw401 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (163832027/163840000:ℚ) (9999228715443,9999228715446) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (163807973/163840000:ℚ) (9996901935319,9996901935322) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (163527973/163840000:ℚ) (9969831814753,9969831814756) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (163487973/163840000:ℚ) (9965966866455,9965966866459) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw350,pw401,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (32767087/32768000:ℚ) (9999558392647,9999558392650) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (32760913/32768000:ℚ) (9996572290442,9996572290445) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (32768913/32768000:ℚ) (10000441614548,10000441614551) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw401,![pw406,pw407,pw408,pw407]⟩

private def pw409 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw400.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw400 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw132,pw138,pw132] (by decide +kernel) (gx:=gap37Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half false false

private def pw410 := cornerPower qLo qHi (163833731/163840000:ℚ) (9999393553543,9999393553546) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (163806269/163840000:ℚ) (9996737112379,9996737112382) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (163686269/163840000:ℚ) (9985132385664,9985132385667) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (163646269/163840000:ℚ) (9981265249023,9981265249026) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw367,pw401,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (20479787/20480000:ℚ) (9999835158209,9999835158212) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (20480213/20480000:ℚ) (10000164842791,10000164842794) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (20460213/20480000:ℚ) (9984691020748,9984691020751) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw367,pw0,![pw414,pw415,pw416,pw416]⟩

private def pw417 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw417.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw417 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw138,pw132,pw132] (by decide +kernel) (gx:=gap38Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_111111111111111111111111 : RayRectangle := box_11111111111111111111111.half false true

private theorem check_111111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111111 :=
  cornerCheck_split box_11111111111111111111111 false check_111111111111111111111110 check_111111111111111111111111

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_split box_1111111111111111111111 true check_11111111111111111111110 check_11111111111111111111111

private theorem check_111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111 :=
  cornerCheck_split box_111111111111111111111 false check_1111111111111111111110 check_1111111111111111111111

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_split box_11111111111111111111 true check_111111111111111111110 check_111111111111111111111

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
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(49/100:ℚ), (339/800:ℚ), (57/800:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (351/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (3/50:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (49/800:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (343/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(86037/1000000:ℚ), (174587/400000:ℚ), (954991/2000000:ℚ)], ![(86037/1000000:ℚ), (174087/400000:ℚ), (957491/2000000:ℚ)], ![(82287/1000000:ℚ), (174087/400000:ℚ), (964991/2000000:ℚ)], ![(71037/1000000:ℚ), (180587/400000:ℚ), (954991/2000000:ℚ)], ![(69787/1000000:ℚ), (180587/400000:ℚ), (957491/2000000:ℚ)], ![(69787/1000000:ℚ), (179087/400000:ℚ), (964991/2000000:ℚ)], ![(131787/1600000:ℚ), (276687/640000:ℚ), (1552991/3200000:ℚ)], ![(105787/1600000:ℚ), (287087/640000:ℚ), (1552991/3200000:ℚ)], ![(61/800:ℚ), (351/800:ℚ), (97/200:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)], ![(57/800:ℚ), (71/160:ℚ), (97/200:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 12) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox00100110Chart2
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox0010010Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2439/2500:ℚ), (626417/1000000:ℚ), (-602017/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)] ![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)] ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)] ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)],
  cornerProfileOf 2 ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)] ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)] ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)] ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)] ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]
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

private def diagRadius : ℚ := (1/1024:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (602017/1000000:ℚ) (4473919253088,4473919253115) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2602017/1000000:ℚ) (45525107676134,45525107676601) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (1577617/2000000:ℚ) (6866000340902,6866000340922) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (422383/2000000:ℚ) (850427848408,850427848425) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3577617/2000000:ℚ) (25136466695698,25136466695857) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (626417/1000000:ℚ) (4764708333505,4764708333532) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1373583/1000000:ℚ) (16538452049501,16538452049560) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (1626417/2000000:ℚ) (7205653824015,7205653824034) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (373583/2000000:ℚ) (700048843343,700048843359) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (2373583/2000000:ℚ) (13118394230659,13118394230686) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/167:ℚ) (6716170825308,6716170825379) (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_sharp box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (6684051/8000000:ℚ) (7521306882827,7521306882844) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (3315949/8000000:ℚ) (2476168209715,2476168209741) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (12684051/8000000:ℚ) (20761501643293,20761501643398) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw18,pw20]⟩

private def pw21 := cornerPower qLo qHi (1602017/2000000:ℚ) (7035070535619,7035070535638) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (397983/2000000:ℚ) (773889610909,773889610925) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (6781651/8000000:ℚ) (7696118174587,7696118174604) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3218349/8000000:ℚ) (2361651022076,2361651022102) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1218349/8000000:ℚ) (506502019936,506502019950) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4781651/8000000:ℚ) (4423252014090,4423252014118) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/115:ℚ) (7840893250577,7840893250629) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw30,pw31] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw32 := cornerPower qLo qHi (3528817/4000000:ℚ) (8198400627623,8198400627637) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2471183/4000000:ℚ) (4661192463149,4661192463176) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5528817/4000000:ℚ) (16703277783029,16703277783090) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw32,pw33,pw32,pw34]⟩

private def pw35 := cornerPower qLo qHi (6732851/8000000:ℚ) (7608527235126,7608527235143) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (3267149/8000000:ℚ) (2418659467194,2418659467220) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (2732851/8000000:ℚ) (1822452214944,1822452214968) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (8732851/8000000:ℚ) (11490350667250,11490350667264) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw35,pw36,pw37,pw38]⟩

private def pw39 := cornerPower qLo qHi (3553217/4000000:ℚ) (8288430243008,8288430243021) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (2446783/4000000:ℚ) (4588457502924,4588457502951) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (1553217/4000000:ℚ) (2232817636516,2232817636541) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw39,pw40,pw41,pw39]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw42.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw43.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/51:ℚ) (8241153953705,8241153953749) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw44,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (3577617/4000000:ℚ) (8378822231947,8378822231960) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2422383/4000000:ℚ) (4516145605255,4516145605282) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (422383/4000000:ℚ) (283475949468,283475949478) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (1577617/4000000:ℚ) (2288666780299,2288666780324) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw45,pw52,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw54 := cornerPower qLo qHi (6879251/8000000:ℚ) (7872407389699,7872407389715) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (3120749/8000000:ℚ) (2249147631269,2249147631295) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (9120749/8000000:ℚ) (12309731625492,12309731625512) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw54,pw55,pw56,pw55]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw58,pw59,pw60] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw61 := cornerPower qLo qHi (6830451/8000000:ℚ) (7784078592077,7784078592093) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (3169549/8000000:ℚ) (2305146009167,2305146009192) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (5169549/8000000:ℚ) (5005321082393,5005321082419) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (830451/8000000:ℚ) (275900171954,275900171963) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower qLo qHi (3602017/4000000:ℚ) (8469575566632,8469575566644) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (2397983/4000000:ℚ) (4444258533640,4444258533667) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (397983/4000000:ℚ) (257963203635,257963203645) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw65,pw66,pw66,pw67]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw51,pw68,pw69,pw68] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw70 := cornerPower qLo qHi (3626417/4000000:ℚ) (8560689229121,8560689229133) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (2373583/4000000:ℚ) (4372798076892,4372798076919) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4373583/4000000:ℚ) (11520217948880,11520217948894) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw70,pw71,pw72,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw42.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw68,pw74,pw75] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 true check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw76 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (7431217/8000000:ℚ) (8896794965532,8896794965542) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (6568783/8000000:ℚ) (7316766090223,7316766090241) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (9431217/8000000:ℚ) (12980444189101,12980444189127) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw76,![pw77,pw78,pw77,pw79]⟩

private def pw80 := cornerPower qLo qHi (7480017/8000000:ℚ) (8989572973538,8989572973548) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (6519983/8000000:ℚ) (7230799954591,7230799954610) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3480017/8000000:ℚ) (2673144226369,2673144226396) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5480017/8000000:ℚ) (5490069630779,5490069630804) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw76,![pw80,pw81,pw82,pw83]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw42.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw84 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (64/89:ℚ) (8720923285107,8720923285141) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw84,pw13,pw84,pw85] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw86 := cornerPower qLo qHi (2439/2500:ℚ) (9616038468848,9616038468854) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2561/2500:ℚ) (10389481534311,10389481534316) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw86,pw87,pw86,pw86]⟩

private def pw88 := cornerPower qLo qHi (9817/10000:ℚ) (9711508274083,9711508274088) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (10183/10000:ℚ) (10291596688102,10291596688107) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (4817/10000:ℚ) (3142048468319,3142048468346) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw88,pw89,pw90,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw91.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw92,pw59] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw94 := cornerPower qLo qHi (3565417/4000000:ℚ) (8333581005255,8333581005268) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (2434583/4000000:ℚ) (4552248561638,4552248561665) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (565417/4000000:ℚ) (450061043495,450061043507) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2565417/4000000:ℚ) (4946038894184,4946038894211) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw94,pw95,pw96,pw97]⟩

private def pw98 := cornerPower qLo qHi (7504417/8000000:ℚ) (9036095068469,9036095068478) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (6495583/8000000:ℚ) (7187957649392,7187957649411) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (1504417/8000000:ℚ) (707551788210,707551788225) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3504417/8000000:ℚ) (2702911474545,2702911474572) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw98,pw99,pw100,pw101]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw43.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw102 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw13,pw103,pw44] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half true false

private def pw104 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (14635251/16000000:ℚ) (8682215417330,8682215417341) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (11364749/16000000:ℚ) (5814839850715,5814839850740) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (2635251/16000000:ℚ) (573458573022,573458573036) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (8635251/16000000:ℚ) (3762492926189,3762492926216) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw17,pw104,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (14684051/16000000:ℚ) (8728144983305,8728144983316) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (11315949/16000000:ℚ) (5775314965134,5775314965159) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1315949/16000000:ℚ) (190767512720,190767512728) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (4684051/16000000:ℚ) (1427003680090,1427003680111) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw104,![pw109,pw110,pw111,pw112]⟩

private def gap12Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw42.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw114 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt10 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw114,pw115,pw69] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half true true

private def pw116 := cornerPower qLo qHi (7528817/8000000:ℚ) (9082705730773,9082705730782) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (6471183/8000000:ℚ) (7145209380640,7145209380659) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (471183/8000000:ℚ) (112370943555,112370943561) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1528817/8000000:ℚ) (725826458360,725826458376) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw76,![pw116,pw117,pw118,pw119]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw45.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw45 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw120 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt20 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw60,pw120,pw121] (by decide +kernel) (gx:=gap12Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 true check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw122 := cornerPower qLo qHi (3939/4000:ℚ) (9759373599735,9759373599740) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (4061/4000:ℚ) (10242782613203,10242782613208) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (939/4000:ℚ) (1005619021021,1005619021039) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw122,pw123,pw124,pw124]⟩

private def pw125 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw93,pw126,pw127] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw128 := cornerPower qLo qHi (7516617/8000000:ℚ) (9059389336165,9059389336174) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (6483383/8000000:ℚ) (7166571751291,7166571751310) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (516617/8000000:ℚ) (130022756955,130022756962) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (2516617/8000000:ℚ) (1599249966034,1599249966057) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw76,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower qLo qHi (39451/40000:ℚ) (9783338819317,9783338819321) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (40549/40000:ℚ) (10218407709385,10218407709389) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (4451/40000:ℚ) (308017903173,308017903183) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw132,pw133,pw134,pw134]⟩

private def pw135 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw135.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw136 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw137 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw43,pw137] (by decide +kernel) (gx:=gap15Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def pw138 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (15406817/16000000:ℚ) (9418796797307,9418796797314) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (14593183/16000000:ℚ) (8642693698785,8642693698796) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (1406817/16000000:ℚ) (212063551553,212063551561) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (3406817/16000000:ℚ) (861524982165,861524982182) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw27,pw138,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (7522717/8000000:ℚ) (9071044768536,9071044768545) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (6477283/8000000:ℚ) (7155887623885,7155887623904) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (22717/8000000:ℚ) (919420475,919420478) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (2022717/8000000:ℚ) (1131180567684,1131180567703) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw113,pw76,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (15419017/16000000:ℚ) (9430620728315,9430620728321) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (14580983/16000000:ℚ) (8631244589578,8631244589589) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (419017/16000000:ℚ) (31100423400,31100423404) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (2419017/16000000:ℚ) (500689269386,500689269399) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw113,pw138,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw152 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw152.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw91.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw153 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw154 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw155 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_sharp box_110111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw73,pw154,pw155] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_110111101 : RayRectangle := box_11011110.half false true

private def pw156 := cornerPower qLo qHi (15431217/16000000:ℚ) (9442450133181,9442450133188) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (14568783/16000000:ℚ) (8619801082672,8619801082684) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (568783/16000000:ℚ) (50479441750,50479441754) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (1431217/16000000:ℚ) (217922633141,217922633149) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw138,![pw156,pw157,pw158,pw159]⟩

private def gap18Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw160 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_sharp box_110111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt23 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw73,pw152,pw160] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw161 := cornerPower qLo qHi (78963/80000:ℚ) (9795329562197,9795329562201) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (81037/80000:ℚ) (10206228296729,10206228296734) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (3963/80000:ℚ) (85412112672,85412112678) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw113,pw0,![pw161,pw162,pw163,pw163]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw57.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_sharp box_110111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt26 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw135,pw164] (by decide +kernel) (gx:=gap16Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def pw165 := cornerPower qLo qHi (4939/5000:ℚ) (9807325724816,9807325724821) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (5061/5000:ℚ) (10194054245808,10194054245812) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (61/5000:ℚ) (9267275876,9267275880) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw165,pw166,pw167,pw167]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_sharp box_110111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw152,pw168] (by decide +kernel) (gx:=gap18Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

private theorem check_1101111 : CornerCheck form profiles criticalQ box_1101111 :=
  cornerCheck_split box_1101111 true check_11011110 check_11011111

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_split box_110111 false check_1101110 check_1101111

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half true false

private def box_111000 : RayRectangle := box_11100.half false false

private def pw169 := cornerPower qLo qHi (3589817/4000000:ℚ) (8424153794922,8424153794935) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2410183/4000000:ℚ) (4480148854991,4480148855018) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (1410183/4000000:ℚ) (1915814784924,1915814784948) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (589817/4000000:ℚ) (481230324694,481230324707) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw169,pw170,pw171,pw172]⟩

private def pw173 := cornerPower qLo qHi (7553217/8000000:ℚ) (9129404841208,9129404841216) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (6446783/8000000:ℚ) (7102555295331,7102555295350) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2446783/8000000:ℚ) (1529485834306,1529485834329) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (446783/8000000:ℚ) (103288633378,103288633384) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw17,pw76,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_sharp box_111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw60,pw177,pw58] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw178 := cornerPower qLo qHi (7577617/8000000:ℚ) (9176192281073,9176192281082) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (6422383/8000000:ℚ) (7059995541252,7059995541271) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (4422383/8000000:ℚ) (3908205053399,3908205053427) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (2422383/8000000:ℚ) (1505381868417,1505381868439) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw12,pw76,![pw178,pw179,pw180,pw181]⟩

private def pw182 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt34 pt13 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw60,pw68,pw182] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw183 := cornerPower qLo qHi (7534917/8000000:ℚ) (9094372221015,9094372221024) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (6465083/8000000:ℚ) (7134537023855,7134537023874) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (965083/8000000:ℚ) (350083634878,350083634889) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1034917/8000000:ℚ) (391075786636,391075786647) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw113,pw76,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (15443417/16000000:ℚ) (9454285010110,9454285010117) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (14556583/16000000:ℚ) (8608363180015,8608363180027) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1556583/16000000:ℚ) (248943529952,248943529962) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (443417/16000000:ℚ) (34019332130,34019332134) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw113,pw138,![pw187,pw188,pw189,pw190]⟩

private def gap20Cap : ℚ := 4*(pw151.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw151 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_sharp box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt30 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw73,pw135,pw120] (by decide +kernel) (gx:=gap20Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw191 := cornerPower qLo qHi (7541017/8000000:ℚ) (9106044237405,9106044237414) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (6458983/8000000:ℚ) (7123870555837,7123870555856) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (1458983/8000000:ℚ) (673984177415,673984177430) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (541017/8000000:ℚ) (139889634519,139889634526) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw27,pw76,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (15455617/16000000:ℚ) (9466125357307,9466125357314) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (14544383/16000000:ℚ) (8596930883556,8596930883568) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (2544383/16000000:ℚ) (542435383485,542435383499) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (544383/16000000:ℚ) (47090532722,47090532726) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw27,pw138,![pw195,pw196,pw197,pw198]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw152.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw199 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw200 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw73,pw199,pw200] (by decide +kernel) (gx:=gap21Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw201 := cornerPower qLo qHi (15817/16000:ℚ) (9819327305440,9819327305444) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (16183/16000:ℚ) (10181885558296,10181885558301) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1183/16000:ℚ) (161136180266,161136180273) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw113,pw0,![pw201,pw202,pw203,pw203]⟩

private def pw204 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt37 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw204,pw154] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw205 := cornerPower qLo qHi (39573/40000:ℚ) (9831334302331,9831334302336) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (40427/40000:ℚ) (10169722235873,10169722235877) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (5427/40000:ℚ) (421739968806,421739968818) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw205,pw206,pw207,pw207]⟩

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw115,pw200] (by decide +kernel) (gx:=gap21Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw208 := cornerPower qLo qHi (15480017/16000000:ℚ) (9489822455336,9489822455342) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (14519983/16000000:ℚ) (8574083117037,8574083117049) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4519983/16000000:ℚ) (1348597170612,1348597170633) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2519983/16000000:ℚ) (534213848915,534213848929) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw17,pw138,![pw208,pw209,pw210,pw211]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw135.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw135 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt39 pt34 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw73,pw182,pw115] (by decide +kernel) (gx:=gap22Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw212 := cornerPower qLo qHi (19817/20000:ℚ) (9855364537991,9855364537995) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (20183/20000:ℚ) (10145411693009,10145411693013) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (5183/20000:ℚ) (1176252783858,1176252783878) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw212,pw213,pw214,pw214]⟩

private def pw215 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt41 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw215,pw160] (by decide +kernel) (gx:=gap22Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw216 := cornerPower qLo qHi (15528817/16000000:ℚ) (9537282215869,9537282215875) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (14471183/16000000:ℚ) (8528454944380,8528454944392) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (8471183/16000000:ℚ) (3649820657799,3649820657827) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6471183/16000000:ℚ) (2381736460211,2381736460237) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw12,pw138,![pw216,pw217,pw218,pw219]⟩

private def pw220 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt42 pt35 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw73,pw220,pw58] (by decide +kernel) (gx:=gap4Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half true false

private def pw221 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (31333617/32000000:ℚ) (9671956132691,9671956132696) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (30666383/32000000:ℚ) (9347557125129,9347557125137) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8666383/32000000:ℚ) (1261338334987,1261338335008) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (6666383/32000000:ℚ) (832202268504,832202268520) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw17,pw221,![pw222,pw223,pw224,pw225]⟩

private def pw226 := cornerPower qLo qHi (31431217/32000000:ℚ) (9719749530359,9719749530364) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (30568783/32000000:ℚ) (9300448574047,9300448574054) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (16568783/32000000:ℚ) (3523089051890,3523089051918) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (14568783/32000000:ℚ) (2873267027555,2873267027583) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw12,pw221,![pw226,pw227,pw228,pw229]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw57.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw57 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw231 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_sharp box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw153,pw230,pw231] (by decide +kernel) (gx:=gap4Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half true true

private def box_111011110 : RayRectangle := box_11101111.half false false

private def pw232 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (31382417/32000000:ℚ) (9695841963028,9695841963033) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (30617583/32000000:ℚ) (9323991869222,9323991869230) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (12617583/32000000:ℚ) (2287703151440,2287703151466) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (10617583/32000000:ℚ) (1740227108618,1740227108642) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw232,pw221,![pw233,pw234,pw235,pw236]⟩

private def pw237 := cornerPower qLo qHi (7939/8000:ℚ) (9879416417955,9879416417959) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (8061/8000:ℚ) (10121122630675,10121122630679) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (3061/8000:ℚ) (2181279881271,2181279881297) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw232,pw0,![pw237,pw238,pw239,pw239]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw43.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw43 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap25Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw84.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_sharp box_111011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt43 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw58,pw52] (by decide +kernel) (gx:=gap24Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111011111 : RayRectangle := box_11101111.half false true

private def pw240 := cornerPower qLo qHi (9939/10000:ℚ) (9903489928412,9903489928415) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (10061/10000:ℚ) (10096855062357,10096855062360) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (5061/10000:ℚ) (3398018081934,3398018081962) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw240,pw241,pw242,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw243.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw243 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw244 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_sharp box_111011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt46 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw230,pw244] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 false check_111011110 check_111011111

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 true check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw245 := cornerPower qLo qHi (7626417/8000000:ℚ) (9270031677007,9270031677015) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (6373583/8000000:ℚ) (6975159621897,6975159621917) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8373583/8000000:ℚ) (10750188624633,10750188624641) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw0,pw76,![pw245,pw246,pw247,pw246]⟩

private def pw248 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt35 pt14 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw153,pw60,pw53,pw248] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw249 := cornerPower qLo qHi (15626417/16000000:ℚ) (9632463595980,9632463595986) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (14373583/16000000:ℚ) (8437468480804,8437468480816) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (16373583/16000000:ℚ) (10372591074537,10372591074542) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw138,![pw249,pw250,pw251,pw250]⟩

private def pw252 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_sharp box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt44 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw51,pw252,pw51] (by decide +kernel) (gx:=gap8Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw253 := cornerPower qLo qHi (15577617/16000000:ℚ) (9584829300631,9584829300637) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (14422383/16000000:ℚ) (8482916690252,8482916690264) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (12422383/16000000:ℚ) (6695588265592,6695588265613) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (10422383/16000000:ℚ) (5069376511936,5069376511963) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw76,pw138,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (31528817/32000000:ℚ) (9767629819976,9767629819980) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (30471183/32000000:ℚ) (9253427924096,9253427924104) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (24471183/32000000:ℚ) (6536718338630,6536718338652) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (22471183/32000000:ℚ) (5710447601209,5710447601234) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw76,pw221,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw262 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt46 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw153,pw261,pw262] (by decide +kernel) (gx:=gap9Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw263 := cornerPower qLo qHi (31480017/32000000:ℚ) (9743678820669,9743678820673) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (30519983/32000000:ℚ) (9276927254146,9276927254153) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (20519983/32000000:ℚ) (4944758212014,4944758212040) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (18519983/32000000:ℚ) (4202972185666,4202972185693) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw104,pw221,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (39817/40000:ℚ) (9927585055581,9927585055584) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (40183/40000:ℚ) (10072609001571,10072609001574) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (25183/40000:ℚ) (4802836274765,4802836274792) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw267,pw268,pw269,pw269]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt49 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw69,pw14] (by decide +kernel) (gx:=gap13Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw270 := cornerPower qLo qHi (19939/20000:ℚ) (9951701785710,9951701785714) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (20061/20000:ℚ) (10048384461862,10048384461865) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (15061/20000:ℚ) (6379260871237,6379260871259) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw76,pw0,![pw270,pw271,pw272,pw272]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw273,pw273] (by decide +kernel) (gx:=gap14Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw274 := cornerPower qLo qHi (31626417/32000000:ℚ) (9815596889802,9815596889807) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (30373583/32000000:ℚ) (9206495292022,9206495292030) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (32373583/32000000:ℚ) (10185666752533,10185666752537) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw221,![pw274,pw275,pw276,pw275]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt51 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw102,pw93,pw102] (by decide +kernel) (gx:=gap10Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw277 := cornerPower qLo qHi (31577617/32000000:ℚ) (9791602514327,9791602514332) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (30422383/32000000:ℚ) (9229950598507,9229950598515) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (28422383/32000000:ℚ) (8286880719641,8286880719655) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (26422383/32000000:ℚ) (7381863279640,7381863279658) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw138,pw221,![pw277,pw278,pw279,pw280]⟩

private def pw281 := cornerPower qLo qHi (39939/40000:ℚ) (9975840105080,9975840105083) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (40061/40000:ℚ) (10024181456803,10024181456806) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (35061/40000:ℚ) (8114907496465,8114907496479) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw138,pw0,![pw281,pw282,pw283,pw283]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw44,pw44] (by decide +kernel) (gx:=gap17Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw284 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (63528817/64000000:ℚ) (9883562870022,9883562870026) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (62471183/64000000:ℚ) (9624041947568,9624041947574) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (56471183/64000000:ℚ) (8200727732012,8200727732026) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (54471183/64000000:ℚ) (7745184297738,7745184297754) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw138,pw284,![pw285,pw286,pw287,pw288]⟩

private def pw289 := cornerPower qLo qHi (63626417/64000000:ℚ) (9907640106135,9907640106139) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (62373583/64000000:ℚ) (9600221602560,9600221602565) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (64373583/64000000:ℚ) (10092675802865,10092675802869) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw0,pw284,![pw289,pw290,pw291,pw290]⟩

private def pw292 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw84.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw84 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt60 pt57 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw92,pw136,pw92] (by decide +kernel) (gx:=gap19Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw293 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (127431217/128000000:ℚ) (9929661925918,9929661925921) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (126568783/128000000:ℚ) (9823359748344,9823359748348) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (112568783/128000000:ℚ) (8157775963060,8157775963074) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (110568783/128000000:ℚ) (7929250557671,7929250557686) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw138,pw293,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (127626417/128000000:ℚ) (9953780516558,9953780516561) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (126373583/128000000:ℚ) (9799358365575,9799358365579) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (128373583/128000000:ℚ) (10046298460591,10046298460594) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw293,![pw298,pw299,pw300,pw299]⟩

private def pw301 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw153.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap19Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw302 := cornerPower qLo qHi (127528817/128000000:ℚ) (9941718521874,9941718521877) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (126471183/128000000:ℚ) (9811356348249,9811356348253) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (120471183/128000000:ℚ) (9083914079485,9083914079494) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (118471183/128000000:ℚ) (8846054838847,8846054838857) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw221,pw293,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower qLo qHi (79939/80000:ℚ) (9987917356450,9987917356453) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (80061/80000:ℚ) (10012088034018,10012088034021) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (75061/80000:ℚ) (9039307215570,9039307215579) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw221,pw0,![pw306,pw307,pw308,pw308]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw92.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt59 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw102,pw102] (by decide +kernel) (gx:=gap23Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw309 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (255431217/256000000:ℚ) (9964808057903,9964808057907) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (254568783/256000000:ℚ) (9911534643188,9911534643192) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (240568783/256000000:ℚ) (9061600517336,9061600517345) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (238568783/256000000:ℚ) (8942488357707,8942488357717) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw221,pw309,![pw310,pw311,pw312,pw313]⟩

private def pw314 := cornerPower qLo qHi (255626417/256000000:ℚ) (9976880380152,9976880380155) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (254373583/256000000:ℚ) (9899491575122,9899491575126) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (256373583/256000000:ℚ) (10023139364127,10023139364130) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw0,pw309,![pw314,pw315,pw316,pw315]⟩

private def pw317 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw92.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap25Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw318 := cornerPower qLo qHi (255528817/256000000:ℚ) (9970843544703,9970843544706) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (254471183/256000000:ℚ) (9905512433669,9905512433673) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (248471183/256000000:ℚ) (9537897370857,9537897370864) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (246471183/256000000:ℚ) (9416502365625,9416502365632) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw284,pw309,![pw318,pw319,pw320,pw321]⟩

private def pw322 := cornerPower qLo qHi (159939/160000:ℚ) (9993958004309,9993958004312) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (160061/160000:ℚ) (10006043343306,10006043343309) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (155061/160000:ℚ) (9515178243297,9515178243303) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw284,pw0,![pw322,pw323,pw324,pw324]⟩

private def pw325 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap31Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw325.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw325 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt65 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw92,pw92] (by decide +kernel) (gx:=gap27Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw326 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (511431217/512000000:ℚ) (9982398305332,9982398305335) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (510568783/512000000:ℚ) (9955731056166,9955731056169) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (496568783/512000000:ℚ) (9526535307495,9526535307501) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (494568783/512000000:ℚ) (9465792849168,9465792849175) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw284,pw326,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (511626417/512000000:ℚ) (9988437721292,9988437721295) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (510373583/512000000:ℚ) (9949698947805,9949698947809) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (512373583/512000000:ℚ) (10011567214775,10011567214778) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw326,![pw331,pw332,pw333,pw332]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw153.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw153 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw334 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw325.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw325 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt70 pt67 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw335 := cornerPower qLo qHi (511528817/512000000:ℚ) (9985417844796,9985417844799) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (510471183/512000000:ℚ) (9952714833324,9952714833327) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (504471183/512000000:ℚ) (9767940116693,9767940116698) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (502471183/512000000:ℚ) (9706632920477,9706632920481) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw293,pw326,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (319939/320000:ℚ) (9996978833688,9996978833691) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (320061/320000:ℚ) (10003021503213,10003021503216) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (315061/320000:ℚ) (9756477635493,9756477635498) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw293,pw0,![pw339,pw340,pw341,pw341]⟩

private def pw342 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw342.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt69 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw125,pw125] (by decide +kernel) (gx:=gap28Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw343 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (1023431217/1024000000:ℚ) (9991197722091,9991197722094) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (1022568783/1024000000:ℚ) (9977856466997,9977856467000) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1008568783/1024000000:ℚ) (9762208255184,9762208255188) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (1006568783/1024000000:ℚ) (9731543499872,9731543499877) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw293,pw343,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower qLo qHi (1023626417/1024000000:ℚ) (9994218243543,9994218243546) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1022373583/1024000000:ℚ) (9974837771703,9974837771706) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1024373583/1024000000:ℚ) (10005782990471,10005782990474) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw0,pw343,![pw348,pw349,pw350,pw349]⟩

private def pw351 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw342.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt74 pt71 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw352 := cornerPower qLo qHi (1023528817/1024000000:ℚ) (9992707940696,9992707940699) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (1022471183/1024000000:ℚ) (9976347077210,9976347077214) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (1016471183/1024000000:ℚ) (9883718695025,9883718695029) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (1014471183/1024000000:ℚ) (9852913481521,9852913481525) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw309,pw343,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (639939/640000:ℚ) (9998489374729,9998489374732) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (640061/640000:ℚ) (10001510709494,10001510709497) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (635061/640000:ℚ) (9877961847690,9877961847694) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw309,pw0,![pw356,pw357,pw358,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw359.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw359 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt73 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw125,pw125] (by decide +kernel) (gx:=gap30Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw360 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (2047431217/2048000000:ℚ) (9995598503442,9995598503445) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (2046568783/2048000000:ℚ) (9988925968884,9988925968887) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (2032568783/2048000000:ℚ) (9880840116620,9880840116624) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (2030568783/2048000000:ℚ) (9865434730595,9865434730599) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw309,pw360,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower qLo qHi (2047626417/2048000000:ℚ) (9997108967507,9997108967510) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (2046373583/2048000000:ℚ) (9987415961266,9987415961269) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2048373583/2048000000:ℚ) (10002891340994,10002891340997) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw360,![pw365,pw366,pw367,pw366]⟩

private def pw368 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw359.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw359 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt78 pt75 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap31Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half true false

private def pw369 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (4095236017/4096000000:ℚ) (9997043900519,9997043900522) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4094763983/4096000000:ℚ) (9995217608193,9995217608196) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (4064763983/4096000000:ℚ) (9879400943469,9879400943473) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (4062763983/4096000000:ℚ) (9871697555762,9871697555765) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw309,pw369,![pw370,pw371,pw372,pw373]⟩

private def pw374 := cornerPower qLo qHi (4095626417/4096000000:ℚ) (9998554445188,9998554445191) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (4094373583/4096000000:ℚ) (9993707249607,9993707249610) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (4096373583/4096000000:ℚ) (10001445631935,10001445631938) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw369,![pw374,pw375,pw376,pw375]⟩

private def pw377 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def pw378 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw378.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw378 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap31Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half true true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half false false

private def pw379 := cornerPower qLo qHi (4095431217/4096000000:ℚ) (9997799162325,9997799162328) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (4094568783/4096000000:ℚ) (9994462418370,9994462418373) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (4080568783/4096000000:ℚ) (9940354159414,9940354159417) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (4078568783/4096000000:ℚ) (9932633260329,9932633260332) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw326,pw369,![pw379,pw380,pw381,pw382]⟩

private def pw383 := cornerPower qLo qHi (1279939/1280000:ℚ) (9999244676835,9999244676838) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (1280061/1280000:ℚ) (10000755344218,10000755344221) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1275061/1280000:ℚ) (9938911792929,9938911792933) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw326,pw0,![pw383,pw384,pw385,pw385]⟩

private def pw386 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw386.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw386 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt77 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw125,pw125] (by decide +kernel) (gx:=gap33Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half false true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half true false

private def pw387 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (8191236017/8192000000:ℚ) (9998521909939,9998521909942) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (8190763983/8192000000:ℚ) (9997608698557,9997608698560) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (8160763983/8192000000:ℚ) (9939632966515,9939632966519) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (8158763983/8192000000:ℚ) (9935772343594,9935772343598) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw326,pw387,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (8191626417/8192000000:ℚ) (9999277212952,9999277212955) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (8190373583/8192000000:ℚ) (9996853442061,9996853442064) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (8192373583/8192000000:ℚ) (10000722806326,10000722806329) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw0,pw387,![pw392,pw393,pw394,pw393]⟩

private def pw395 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw386.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw386 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt84 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap34Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half true true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half false false

private def pw396 := cornerPower qLo qHi (8191431217/8192000000:ℚ) (9998899558814,9998899558817) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (8190568783/8192000000:ℚ) (9997231067677,9997231067680) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (8176568783/8192000000:ℚ) (9970160617902,9970160617906) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (8174568783/8192000000:ℚ) (9966295622556,9966295622559) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw343,pw387,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (2559939/2560000:ℚ) (9999622335785,9999622335788) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (2560061/2560000:ℚ) (10000377669476,10000377669479) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (2555061/2560000:ℚ) (9969438627618,9969438627621) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw343,pw0,![pw400,pw401,pw402,pw402]⟩

private def pw403 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap41Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw403.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw403 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt83 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw125,pw125] (by decide +kernel) (gx:=gap35Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half false true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half true false

private def pw404 := cornerPower qLo qHi (8191/8192:ℚ) (9998065300400,9998065300403) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (16383236017/16384000000:ℚ) (9999260944889,9999260944892) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (16382763983/16384000000:ℚ) (9998804322894,9998804322897) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (16352763983/16384000000:ℚ) (9969799620348,9969799620351) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (16350763983/16384000000:ℚ) (9967867079367,9967867079370) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw343,pw404,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (16383626417/16384000000:ℚ) (9999638604065,9999638604068) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (16382373583/16384000000:ℚ) (9998426675347,9998426675350) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (16384373583/16384000000:ℚ) (10000361400752,10000361400755) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw404,![pw409,pw410,pw411,pw410]⟩

private def pw412 := cornerPower qLo qHi (1/16384:ℚ) (2090750,2090753) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (8191/8192:ℚ) pw403.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((8191/8192:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw403 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw125,pw136,pw125] (by decide +kernel) (gx:=gap36Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111111111111111111111 : RayRectangle := box_11111111111111111111111.half true true

private def box_1111111111111111111111110 : RayRectangle := box_111111111111111111111111.half false false

private def pw413 := cornerPower qLo qHi (16383431217/16384000000:ℚ) (9999449773819,9999449773822) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (16382568783/16384000000:ℚ) (9998615498462,9998615498465) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (16368568783/16384000000:ℚ) (9985076195111,9985076195114) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (16366568783/16384000000:ℚ) (9983142561699,9983142561702) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw360,pw404,![pw413,pw414,pw415,pw416]⟩

private def pw417 := cornerPower qLo qHi (5119939/5120000:ℚ) (9999811167234,9999811167237) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (5120061/5120000:ℚ) (10000188834079,10000188834082) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (5115061/5120000:ℚ) (9984714998328,9984714998331) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw360,pw0,![pw417,pw418,pw419,pw419]⟩

private def pw420 := cornerPower (2-qHi) (2-qLo) (8192/8191:ℚ) (10000506681332,10000506681335) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (8191/8192:ℚ) (1:ℚ) pw420.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((8191/8192:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw420 (B:=(8191/8192:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw136,pw125,pw125] (by decide +kernel) (gx:=gap37Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111111111111111111111111 : RayRectangle := box_111111111111111111111111.half false true

private theorem check_1111111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_111111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111111 :=
  cornerCheck_split box_111111111111111111111111 false check_1111111111111111111111110 check_1111111111111111111111111

private theorem check_11111111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111111 :=
  cornerCheck_split box_11111111111111111111111 true check_111111111111111111111110 check_111111111111111111111111

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_split box_1111111111111111111111 false check_11111111111111111111110 check_11111111111111111111111

private theorem check_111111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111111 :=
  cornerCheck_split box_111111111111111111111 true check_1111111111111111111110 check_1111111111111111111111

private theorem check_11111111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111111 :=
  cornerCheck_split box_11111111111111111111 false check_111111111111111111110 check_111111111111111111111

private theorem check_1111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111 :=
  cornerCheck_split box_1111111111111111111 true check_11111111111111111110 check_11111111111111111111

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
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)], ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) (cornerShift 2 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox0010010Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(49/100:ℚ), (339/800:ℚ), (57/800:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (351/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (3/50:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (49/800:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (343/800:ℚ), (9/160:ℚ), (3/200:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(86037/1000000:ℚ), (174587/400000:ℚ), (954991/2000000:ℚ)], ![(86037/1000000:ℚ), (174087/400000:ℚ), (957491/2000000:ℚ)], ![(82287/1000000:ℚ), (174087/400000:ℚ), (964991/2000000:ℚ)], ![(71037/1000000:ℚ), (180587/400000:ℚ), (954991/2000000:ℚ)], ![(69787/1000000:ℚ), (180587/400000:ℚ), (957491/2000000:ℚ)], ![(69787/1000000:ℚ), (179087/400000:ℚ), (964991/2000000:ℚ)], ![(131787/1600000:ℚ), (276687/640000:ℚ), (1552991/3200000:ℚ)], ![(105787/1600000:ℚ), (287087/640000:ℚ), (1552991/3200000:ℚ)], ![(61/800:ℚ), (351/800:ℚ), (97/200:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)], ![(57/800:ℚ), (71/160:ℚ), (97/200:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (347/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (1/20:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (9/160:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (11/25:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (347/800:ℚ), (9/160:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/25:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (11/25:ℚ), (1/20:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(38003/500000:ℚ), (45001417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45626417/100000000:ℚ), (47397983/100000000:ℚ)], ![(17439/250000:ℚ), (45001417/100000000:ℚ), (48022983/100000000:ℚ)], ![(26439/400000:ℚ), (71626417/160000000:ℚ), (77797983/160000000:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(53/800:ℚ), (71/160:ℚ), (49/100:ℚ)], ![(3/50:ℚ), (23/50:ℚ), (12/25:ℚ)], ![(3/50:ℚ), (9/20:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox00100110Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox00100110Chart2.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox0010010Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox0010010Chart2.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

