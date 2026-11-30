-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_fixed_half_band_11_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:48:46.695051+00:00
-- url     : https://prove2.me/submissions/a07e222d-185e-449a-9754-72caafe12d2c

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

namespace HlawkaHalfDirectBox11Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(431/500:ℚ), (18/125:ℚ), (-3/500:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)] ![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)] ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)] ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)],
  cornerProfileOf 1 ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (18/125:ℚ) (463485456077,463485456090) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (232/125:ℚ) (26649312769387,26649312769566) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (43/400:ℚ) (291620961355,291620961365) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (157/400:ℚ) (2271177585991,2271177586017) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (643/400:ℚ) (21219814121878,21219814121989) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (3/40:ℚ) (164821661155,164821661162) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (37/40:ℚ) (8837632051294,8837632051304) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (43/40:ℚ) (11214534157103,11214534157115) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (353/2000:ℚ) (639909579203,639909579218) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (647/2000:ℚ) (1671741489966,1671741489989) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (1353/2000:ℚ) (5382460226637,5382460226662) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (1647/2000:ℚ) (7350721590624,7350721590642) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := pw3.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_leaf box_000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw17 := cornerPower qLo qHi (359/1000:ℚ) (1971702488809,1971702488833) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (641/1000:ℚ) (4941709588727,4941709588753) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (1359/1000:ℚ) (16261022220977,16261022221033) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw17,pw18,pw19,pw17]⟩

private def pw20 := cornerPower qLo qHi (71/500:ℚ) (453324106698,453324106711) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (179/500:ℚ) (1963004640640,1963004640664) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (571/500:ℚ) (12342371440589,12342371440610) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (787/2000:ℚ) (2280355707754,2280355707780) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1213/2000:ℚ) (4526838177929,4526838177956) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1787/2000:ℚ) (8365399893889,8365399893902) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (213/2000:ℚ) (287333062671,287333062681) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw23,pw24,pw25,pw26]⟩

private def gap2Cap : ℚ := pw15.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw27 := cornerPower qLo qHi (1071/4000:ℚ) (1238718674002,1238718674023) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (1929/4000:ℚ) (3147736511716,3147736511743) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (4071/4000:ℚ) (10282787820590,10282787820595) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (929/4000:ℚ) (988697865656,988697865674) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw27,pw28,pw29,pw30]⟩

private def pw31 := cornerPower qLo qHi (1209/4000:ℚ) (1501067031535,1501067031557) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1791/4000:ℚ) (2798365920858,2798365920885) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2209/4000:ℚ) (3902067637912,3902067637940) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (2791/4000:ℚ) (5652884548120,5652884548145) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw31,pw32,pw33,pw34]⟩

private def pw35 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw36 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw36.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt7 pt3 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def pw37 := cornerPower qLo qHi (107/250:ℚ) (2605266736191,2605266736217) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (143/250:ℚ) (4125549507491,4125549507518) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw37,pw38,pw37,pw38]⟩

private def gap4Cap : ℚ := pw35.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111 : CornerCheck form profiles criticalQ box_00111 :=
  cornerCheck_leaf box_00111 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt6 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011 : CornerCheck form profiles criticalQ box_0011 :=
  cornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : CornerCheck form profiles criticalQ box_001 :=
  cornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : CornerCheck form profiles criticalQ box_00 :=
  cornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def box_010 : RayRectangle := box_01.half true false

private def pw39 := cornerPower qLo qHi (3/500:ℚ) (3009213832,3009213835) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1003/500:ℚ) (30142771737347,30142771737574) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw39,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (491/2000:ℚ) (1079579165200,1079579165220) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (509/2000:ℚ) (1142976834017,1142976834036) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3509/2000:ℚ) (24376645405525,24376645405674) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw41,pw42,pw42,pw43]⟩

private def gap5Cap : ℚ := pw3.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw44 := cornerPower qLo qHi (211/1000:ℚ) (849205954219,849205954236) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (289/1000:ℚ) (1398116292684,1398116292706) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (1289/1000:ℚ) (14953633752111,14953633752155) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw44,pw45,pw44,pw46]⟩

private def pw47 := cornerPower qLo qHi (1347/4000:ℚ) (1781559283490,1781559283514) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (1653/4000:ℚ) (2464403281418,2464403281444) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (347/4000:ℚ) (207585467003,207585467012) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (4653/4000:ℚ) (12708355036467,12708355036490) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw47,pw48,pw49,pw50]⟩

private def gap6Cap : ℚ := pw15.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt8 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def pw51 := cornerPower qLo qHi (37/80:ℚ) (2945877350429,2945877350456) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (43/80:ℚ) (3738178052368,3738178052396) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (3/80:ℚ) (54940553717,54940553722) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (83/80:ℚ) (10600846536843,10600846536851) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw51,pw52,pw53,pw54]⟩

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_leaf box_01101 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw55 := cornerPower qLo qHi (497/1000:ℚ) (3301689758208,3301689758236) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (503/1000:ℚ) (3365088165885,3365088165912) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1503/1000:ℚ) (19075386593476,19075386593562) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw55,pw56,pw56,pw57]⟩

private def gap7Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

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

private def box_10000 : RayRectangle := box_1000.half true false

private def pw58 := cornerPower qLo qHi (1939/4000:ℚ) (3173639069876,3173639069903) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (3061/4000:ℚ) (6543839643819,6543839643840) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (4939/4000:ℚ) (13968485974342,13968485974376) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw58,pw59,pw60,pw58]⟩

private def pw61 := cornerPower qLo qHi (2077/4000:ℚ) (3539015248902,3539015248930) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (2923/4000:ℚ) (6082452060216,6082452060239) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (3077/4000:ℚ) (6598136072249,6598136072271) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (77/4000:ℚ) (19093565955,19093565958) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw61,pw62,pw63,pw64]⟩

private def gap8Cap : ℚ := pw35.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw35 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt16 pt6 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw65 := cornerPower qLo qHi (1221/2000:ℚ) (4574249200665,4574249200692) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1779/2000:ℚ) (8306120773178,8306120773191) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (2221/2000:ℚ) (11807153660288,11807153660304) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw65,pw66,pw67,pw65]⟩

private def pw68 := cornerPower qLo qHi (129/200:ℚ) (4990675001955,4990675001981) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (171/200:ℚ) (7801333483266,7801333483282) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (29/200:ℚ) (468597245748,468597245760) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw68,pw69,pw68,pw70]⟩

private def gap9Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw36.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt18 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw71 := cornerPower qLo qHi (1643/4000:ℚ) (2440815442632,2440815442658) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (2357/4000:ℚ) (4324475745536,4324475745563) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (2643/4000:ℚ) (5185201831811,5185201831837) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (1357/4000:ℚ) (1802567669800,1802567669824) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw71,pw72,pw73,pw74]⟩

private def pw75 := cornerPower qLo qHi (1073/2000:ℚ) (3727161034363,3727161034391) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1427/2000:ℚ) (5856456905282,5856456905306) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (427/2000:ℚ) (865208516912,865208516929) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw75,pw76,pw75,pw77]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt17 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def pw78 := cornerPower qLo qHi (3789/8000:ℚ) (3058975797987,3058975798014) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (5211/8000:ℚ) (5069081254655,5069081254681) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (4789/8000:ℚ) (4434031701972,4434031702000) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (2211/8000:ℚ) (1302556201747,1302556201768) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (3927/8000:ℚ) (3237430750381,3237430750409) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (5073/8000:ℚ) (4857967395513,4857967395540) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (2927/8000:ℚ) (2031883297649,2031883297674) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (4073/8000:ℚ) (3430265255642,3430265255670) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw7,pw35,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap10Cap : ℚ := pw86.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_leaf box_1001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt22 pt9 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1001011 : RayRectangle := box_100101.half true true

private def pw87 := cornerPower qLo qHi (443/800:ℚ) (3918879432217,3918879432244) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (557/800:ℚ) (5633635587497,5633635587522) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (243/800:ℚ) (1512891279429,1512891279452) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (357/800:ℚ) (2783521843281,2783521843308) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw91.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_leaf box_1001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt21 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw92 := cornerPower qLo qHi (2649/4000:ℚ) (5203871083874,5203871083900) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (3351/4000:ℚ) (7553344015790,7553344015807) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (1649/4000:ℚ) (2454958099650,2454958099677) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (351/4000:ℚ) (211390916081,211390916089) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw92,pw93,pw94,pw95]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt19 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw96 := cornerPower qLo qHi (4361/8000:ℚ) (3822576619998,3822576620025) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (5639/8000:ℚ) (5744647517610,5744647517635) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (3361/8000:ℚ) (2529700379560,2529700379586) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (2639/8000:ℚ) (1724256475481,1724256475504) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (5367/8000:ℚ) (5311698917199,5311698917224) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (6633/8000:ℚ) (7430461153478,7430461153496) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (2367/8000:ℚ) (1451197235828,1451197235850) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (1633/8000:ℚ) (805770478472,805770478488) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw100,pw101,pw102,pw103]⟩

private def gap12Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw91.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw91 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt25 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def pw104 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (76/125:ℚ) (4544595944736,4544595944763) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (767/1000:ℚ) (6567573955544,6567573955566) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (267/1000:ℚ) (1233223678143,1233223678164) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw35,pw104,![pw105,pw106,pw21,pw107]⟩

private def pw108 := cornerPower qLo qHi (4933/8000:ℚ) (4647199991580,4647199991607) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (6067/8000:ℚ) (6450905157656,6450905157678) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1933/8000:ℚ) (1052696044278,1052696044297) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3067/8000:ℚ) (2188060466053,2188060466078) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw7,pw104,![pw108,pw109,pw110,pw111]⟩

private def gap13Cap : ℚ := pw86.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_uniform pw86 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw36.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw36 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_leaf box_10011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt28 pt24 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw112 := cornerPower qLo qHi (1359/2000:ℚ) (5420340740341,5420340740366) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (1641/2000:ℚ) (7308323783656,7308323783675) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (359/2000:ℚ) (657234162935,657234162950) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (641/2000:ℚ) (1647236529574,1647236529597) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw116.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw116 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt27 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 true check_10011110 check_10011111

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def pw117 := cornerPower qLo qHi (431/500:ℚ) (7902808071886,7902808071901) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (569/500:ℚ) (12273922594231,12273922594251) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw117,pw118,pw117,pw117]⟩

private def pw119 := cornerPower qLo qHi (1793/2000:ℚ) (8409961258222,8409961258235) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2207/2000:ℚ) (11689408908483,11689408908499) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (793/2000:ℚ) (2307971939664,2307971939690) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw119,pw120,pw121,pw121]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt31 pt19 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw122 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (3083/4000:ℚ) (6618539896058,6618539896079) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3917/4000:ℚ) (9673122019749,9673122019754) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (2083/4000:ℚ) (3555232708316,3555232708343) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1083/4000:ℚ) (1260788665258,1260788665279) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (197/250:ℚ) (6854849669375,6854849669396) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (481/500:ℚ) (9404443899849,9404443899856) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (36/125:ℚ) (1390456368236,1390456368257) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (19/500:ℚ) (56106122773,56106122778) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw122,![pw127,pw128,pw129,pw130]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt33 pt25 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw131 := cornerPower qLo qHi (731/800:ℚ) (8667879836691,8667879836702) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (869/800:ℚ) (11401116119386,11401116119399) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (131/800:ℚ) (568207343014,568207343028) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw131,pw132,pw133,pw133]⟩

private def pw134 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw134.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw135 := cornerPower qLo qHi (6373/8000:ℚ) (6974148400078,6974148400098) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (7627/8000:ℚ) (9271154879158,9271154879166) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1373/8000:ℚ) (612123249142,612123249156) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (627/8000:ℚ) (176731063294,176731063301) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw35,pw122,![pw135,pw136,pw137,pw138]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt34 pt27 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def pw139 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (587/800:ℚ) (6122077216233,6122077216256) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (713/800:ℚ) (8332036243459,8332036243472) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (187/800:ℚ) (998837843499,998837843517) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (113/800:ℚ) (449535069942,449535069955) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw35,pw139,![pw140,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (5939/8000:ℚ) (6236527514439,6236527514462) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (7061/8000:ℚ) (8204598800431,8204598800445) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (939/8000:ℚ) (335206340339,335206340350) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2061/8000:ℚ) (1165300881856,1165300881876) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw139,![pw144,pw145,pw146,pw147]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_leaf box_10111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt37 pt30 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10111011 : RayRectangle := box_1011101.half true true

private def pw148 := cornerPower qLo qHi (3221/4000:ℚ) (7094205099072,7094205099092) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (3779/4000:ℚ) (9138569373339,9138569373347) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (221/4000:ℚ) (101541559510,101541559516) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (779/4000:ℚ) (747908429768,747908429784) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw7,pw122,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw152.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw152 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_leaf box_10111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt36 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw153 := cornerPower qLo qHi (7379/8000:ℚ) (8797914568099,8797914568109) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (8621/8000:ℚ) (11257968277430,11257968277442) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (379/8000:ℚ) (79578396586,79578396591) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw153,pw154,pw155,pw155]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt36 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def pw156 := cornerPower qLo qHi (931/1000:ℚ) (8928662533079,8928662533089) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (1069/1000:ℚ) (11115489073838,11115489073849) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (69/1000:ℚ) (144417343194,144417343201) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw156,pw157,pw158,pw158]⟩

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_leaf box_1011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt40 pt39 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_101111 : CornerCheck form profiles criticalQ box_101111 :=
  cornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : CornerCheck form profiles criticalQ box_1011 :=
  cornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : CornerCheck form profiles criticalQ box_10 :=
  cornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def pw159 := cornerPower qLo qHi (1781/4000:ℚ) (2773641988321,2773641988347) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2219/4000:ℚ) (3930102108182,3930102108209) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (781/4000:ℚ) (750954120753,750954120769) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (3219/4000:ℚ) (7087224653957,7087224653976) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (813/1600:ℚ) (3419592596470,3419592596498) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (987/1600:ℚ) (4650186616797,4650186616824) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (213/1600:ℚ) (409245901332,409245901343) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (1187/1600:ℚ) (6229871367019,6229871367042) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw15,pw35,![pw163,pw164,pw165,pw166]⟩

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_leaf box_1100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt23 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100001 : RayRectangle := box_110000.half true true

private def pw167 := cornerPower qLo qHi (571/1000:ℚ) (4114123813533,4114123813561) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (679/1000:ℚ) (5414020513938,5414020513964) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (71/1000:ℚ) (151108035565,151108035572) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw167,pw168,pw169,pw168]⟩

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_leaf box_1100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt24 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw170 := cornerPower qLo qHi (2353/4000:ℚ) (4312849561467,4312849561494) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (2647/4000:ℚ) (5197645248469,5197645248495) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (647/4000:ℚ) (557247163321,557247163335) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3647/4000:ℚ) (8637829019938,8637829019949) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw170,pw171,pw172,pw173]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt44 pt14 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def pw174 := cornerPower qLo qHi (4499/8000:ℚ) (4016063708894,4016063708922) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (5501/8000:ℚ) (5523425200377,5523425200402) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (1499/8000:ℚ) (703518028881,703518028897) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (4501/8000:ℚ) (4018893732432,4018893732460) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw35,pw15,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (2501/4000:ℚ) (4750647020790,4750647020817) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (2999/4000:ℚ) (6335009967168,6335009967191) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (501/4000:ℚ) (371545103248,371545103260) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (1999/4000:ℚ) (3330692115499,3330692115527) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw35,pw104,![pw178,pw179,pw180,pw181]⟩

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_leaf box_11001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw182 := cornerPower qLo qHi (1101/1600:ℚ) (5529792248897,5529792248922) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1299/1600:ℚ) (7186935148918,7186935148937) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (101/1600:ℚ) (125419249169,125419249176) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (699/1600:ℚ) (2691408609873,2691408609900) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw35,pw3,![pw182,pw183,pw184,pw185]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw186 := cornerPower qLo qHi (2787/4000:ℚ) (5640049215098,5640049215123) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (3213/4000:ℚ) (7066298540452,7066298540472) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (213/4000:ℚ) (95777687556,95777687562) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (2213/4000:ℚ) (3913272537052,3913272537079) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw186,pw187,pw188,pw189]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw190 := cornerPower qLo qHi (357/500:ℚ) (5862962978802,5862962978826) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (393/500:ℚ) (6827294817668,6827294817688) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (143/500:ℚ) (1375183169162,1375183169184) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw190,pw191,pw192,pw191]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt49 pt45 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw193 := cornerPower qLo qHi (2491/4000:ℚ) (4720575901388,4720575901415) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2509/4000:ℚ) (4774754621595,4774754621622) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (5509/4000:ℚ) (16608486012698,16608486012758) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw193,pw194,pw194,pw195]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt45 pt15 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw196 := cornerPower qLo qHi (1497/2000:ℚ) (6318277963293,6318277963316) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (1503/2000:ℚ) (6358462197850,6358462197872) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2503/2000:ℚ) (14270009095040,14270009095077) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw196,pw197,pw197,pw198]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half true false

private def pw199 := cornerPower qLo qHi (751/1000:ℚ) (6351758297106,6351758297128) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (437/500:ℚ) (8077887751248,8077887751263) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (1/1000:ℚ) (175837902,175837905) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (187/500:ℚ) (2103863245189,2103863245215) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw35,pw139,![pw199,pw200,pw201,pw202]⟩

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_leaf box_11100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt38 pt48 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11100001 : RayRectangle := box_1110000.half true true

private def pw203 := cornerPower qLo qHi (6511/8000:ℚ) (7215016386141,7215016386160) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (7489/8000:ℚ) (9006690041008,9006690041017) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (489/8000:ℚ) (119179738517,119179738524) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (2489/8000:ℚ) (1571523379250,1571523379273) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw35,pw122,![pw203,pw204,pw205,pw206]⟩

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_leaf box_11100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt39 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw207 := cornerPower qLo qHi (329/400:ℚ) (7336578931915,7336578931934) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (371/400:ℚ) (8875519575351,8875519575361) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (71/400:ℚ) (645665454982,645665454997) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (171/400:ℚ) (2600444494420,2600444494447) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw122,![pw207,pw208,pw209,pw210]⟩

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_leaf box_1110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt54 pt49 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def pw211 := cornerPower qLo qHi (7517/8000:ℚ) (9060120981722,9060120981731) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (8483/8000:ℚ) (10973680742415,10973680742424) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (1483/8000:ℚ) (691653442018,691653442034) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw35,pw0,![pw211,pw212,pw213,pw213]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_leaf box_1110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt41 pt54 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw214 := cornerPower qLo qHi (3793/4000:ℚ) (9192287199936,9192287199945) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (4207/4000:ℚ) (10832545542612,10832545542621) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (1207/4000:ℚ) (1497133229100,1497133229122) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw214,pw215,pw216,pw216]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_leaf box_1110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw217 := cornerPower qLo qHi (6077/8000:ℚ) (6467765831304,6467765831326) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (6923/8000:ℚ) (7951906062572,7951906062588) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (923/8000:ℚ) (326198708234,326198708244) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3923/8000:ℚ) (3232205716062,3232205716090) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw15,pw139,![pw217,pw218,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (1243/1600:ℚ) (6702096521846,6702096521867) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (1357/1600:ℚ) (7702142843011,7702142843027) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (557/1600:ℚ) (1877878529164,1877878529188) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (1157/1600:ℚ) (5982166284606,5982166284630) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw139,![pw221,pw222,pw223,pw224]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt58 pt50 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw225 := cornerPower qLo qHi (3359/4000:ℚ) (7581944728648,7581944728666) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (3641/4000:ℚ) (8615316194326,8615316194338) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1641/4000:ℚ) (2436107927884,2436107927910) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2641/4000:ℚ) (5178984252285,5178984252311) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw3,pw122,![pw225,pw226,pw227,pw228]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt55 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def pw229 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (7083/8000:ℚ) (8245152289562,8245152289576) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (7917/8000:ℚ) (9836059851010,9836059851014) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (1917/8000:ℚ) (1038918994744,1038918994763) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2917/8000:ℚ) (2020891704695,2020891704720) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw15,pw229,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (6649/8000:ℚ) (7458889456584,7458889456602) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (7351/8000:ℚ) (8745060704899,8745060704910) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (2351/8000:ℚ) (1435680267406,1435680267428) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (4351/8000:ℚ) (3808693162232,3808693162260) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw104,pw122,![pw234,pw235,pw236,pw237]⟩

private def pw238 := cornerPower qLo qHi (447/500:ℚ) (8372820719331,8372820719344) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (981/1000:ℚ) (9700535047849,9700535047854) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (89/250:ℚ) (1945651562182,1945651562206) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (481/1000:ℚ) (3134814633281,3134814633308) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw104,pw229,![pw238,pw239,pw240,pw241]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw134.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_leaf box_11101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt61 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11101101 : RayRectangle := box_1110110.half false true

private def pw242 := cornerPower qLo qHi (7221/8000:ℚ) (8501211692533,8501211692545) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (7779/8000:ℚ) (9565705468347,9565705468353) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (3779/8000:ℚ) (3046189791111,3046189791138) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (4779/8000:ℚ) (4419365841412,4419365841439) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw3,pw229,![pw242,pw243,pw244,pw245]⟩

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_leaf box_11101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt63 pt60 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw246 := cornerPower qLo qHi (1531/1600:ℚ) (9325158508655,9325158508662) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (1669/1600:ℚ) (10692085760042,10692085760050) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (669/1600:ℚ) (2510639890691,2510639890717) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw104,pw0,![pw246,pw247,pw248,pw248]⟩

private def pw249 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw249.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw249 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_leaf box_11101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt57 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw250 := cornerPower qLo qHi (1931/2000:ℚ) (9458732263074,9458732263080) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (2069/2000:ℚ) (10552303706994,10552303707001) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (1069/2000:ℚ) (3705163024613,3705163024641) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw250,pw251,pw252,pw252]⟩

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_leaf box_11101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt65 pt64 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw253 := cornerPower qLo qHi (117/160:ℚ) (6089049656885,6089049656909) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (123/160:ℚ) (6591339965679,6591339965700) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (83/160:ℚ) (3533615512280,3533615512308) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (163/160:ℚ) (10298806013798,10298806013803) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw122,pw3,![pw253,pw254,pw255,pw256]⟩

private def pw257 := cornerPower qLo qHi (6353/8000:ℚ) (6939490897200,6939490897220) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6647/8000:ℚ) (7455333727913,7455333727931) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (4647/8000:ℚ) (4227463856720,4227463856748) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (7647/8000:ℚ) (9309717089254,9309717089261) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw122,pw139,![pw257,pw258,pw259,pw260]⟩

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt59 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw261 := cornerPower qLo qHi (857/1000:ℚ) (7830276823359,7830276823375) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (893/1000:ℚ) (8357981497207,8357981497220) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (643/1000:ℚ) (4966170022436,4966170022463) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw122,pw122,![pw261,pw262,pw263,pw262]⟩

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt60 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw264 := cornerPower qLo qHi (6491/8000:ℚ) (7179921156185,7179921156204) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6509/8000:ℚ) (7211504021534,7211504021553) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (9509/8000:ℚ) (13150531007059,13150531007086) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw139,![pw264,pw265,pw265,pw266]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt68 pt52 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw267 := cornerPower qLo qHi (3497/4000:ℚ) (8081550285648,8081550285662) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (3503/4000:ℚ) (8103538356278,8103538356293) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (4503/4000:ℚ) (12065173474977,12065173474995) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw0,pw122,![pw267,pw268,pw268,pw269]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw270 := cornerPower qLo qHi (6787/8000:ℚ) (7705741563720,7705741563736) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (7213/8000:ℚ) (8486288845275,8486288845287) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (4213/8000:ℚ) (3619014113884,3619014113912) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (6213/8000:ℚ) (6698678477820,6698678477841) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw139,pw122,![pw270,pw271,pw272,pw273]⟩

private def pw274 := cornerPower qLo qHi (729/800:ℚ) (8630322335539,8630322335550) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (771/800:ℚ) (9431573665335,9431573665342) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (471/800:ℚ) (4318661209577,4318661209605) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (571/800:ℚ) (5859709608784,5859709608808) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw139,pw229,![pw274,pw275,pw276,pw277]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt64 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def box_111110010 : RayRectangle := box_11111001.half true false

private def pw278 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (14077/16000:ℚ) (8163200022727,8163200022741) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (14923/16000:ℚ) (8954326844692,8954326844702) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (8923/16000:ℚ) (3963137159656,3963137159683) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (11923/16000:ℚ) (6274017194812,6274017194835) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw139,pw278,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (2843/3200:ℚ) (8290400921647,8290400921661) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (2957/3200:ℚ) (8823439656793,8823439656804) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (2157/3200:ℚ) (5351754562362,5351754562387) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (2757/3200:ℚ) (7896451737453,7896451737468) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw122,pw278,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap22Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw134.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110010 : CornerCheck form profiles criticalQ box_111110010 :=
  cornerCheck_leaf box_111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt74 pt69 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111110011 : RayRectangle := box_11111001.half true true

private def pw288 := cornerPower qLo qHi (7359/8000:ℚ) (8760149813316,8760149813327) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (7641/8000:ℚ) (9298142223892,9298142223900) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (5641/8000:ℚ) (5747877166613,5747877166637) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (6641/8000:ℚ) (7444670296902,7444670296919) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw122,pw229,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw292.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw292 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110011 : CornerCheck form profiles criticalQ box_111110011 :=
  cornerCheck_leaf box_111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_split box_11111001 true check_111110010 check_111110011

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def pw293 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (2989/3200:ℚ) (8975258600480,8975258600490) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3211/3200:ℚ) (10054537837471,10054537837474) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (1611/3200:ℚ) (3369728358045,3369728358073) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (1811/3200:ℚ) (4056460945961,4056460945988) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw293,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (15083/16000:ℚ) (9106968667539,9106968667548) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (15917/16000:ℚ) (9917904907865,9917904907869) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (9917/16000:ℚ) (4685332473341,4685332473368) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (10917/16000:ℚ) (5455942690619,5455942690644) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw139,pw293,![pw298,pw299,pw300,pw301]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw249.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw249 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_leaf box_111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt77 pt73 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw302 := cornerPower qLo qHi (7793/8000:ℚ) (9593005851911,9593005851917) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (8207/8000:ℚ) (10413201722972,10413201722977) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (5207/8000:ℚ) (5062915451758,5062915451784) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw139,pw0,![pw302,pw303,pw304,pw304]⟩

private def pw305 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw305.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_leaf box_111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt66 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def box_1111101100 : RayRectangle := box_111110110.half false false

private def pw306 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (14649/16000:ℚ) (8695146645787,8695146645798) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (15351/16000:ℚ) (9364770236572,9364770236579) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (10351/16000:ℚ) (5014456626189,5014456626215) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (12351/16000:ℚ) (6634709407090,6634709407111) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw306,pw229,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (947/1000:ℚ) (9173088923927,9173088923935) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (1981/2000:ℚ) (9849847487711,9849847487715) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (339/500:ℚ) (5401388227576,5401388227602) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1481/2000:ℚ) (6211580491979,6211580492002) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw306,pw293,![pw311,pw312,pw313,pw314]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw152.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw152 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101100 : CornerCheck form profiles criticalQ box_1111101100 :=
  cornerCheck_leaf box_1111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt78 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111101101 : RayRectangle := box_111110110.half false true

private def pw315 := cornerPower qLo qHi (15221/16000:ℚ) (9239385548936,9239385548943) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (15779/16000:ℚ) (9781963179161,9781963179166) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (11779/16000:ℚ) (6154342528570,6154342528593) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (12779/16000:ℚ) (7002788783520,7002788783540) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw122,pw293,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw319.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw319 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101101 : CornerCheck form profiles criticalQ box_1111101101 :=
  cornerCheck_leaf box_1111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt76 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_split box_111110110 false check_1111101100 check_1111101101

private def box_111110111 : RayRectangle := box_11111011.half true true

private def box_1111101110 : RayRectangle := box_111110111.half false false

private def pw320 := cornerPower qLo qHi (3131/3200:ℚ) (9660404277201,9660404277206) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (3269/3200:ℚ) (10343906495517,10343906495522) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (2269/3200:ℚ) (5798832437033,5798832437057) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw306,pw0,![pw320,pw321,pw322,pw322]⟩

private theorem check_1111101110 : CornerCheck form profiles criticalQ box_1111101110 :=
  cornerCheck_leaf box_1111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt79 pt81 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_1111101111 : RayRectangle := box_111110111.half false true

private def pw323 := cornerPower qLo qHi (3931/4000:ℚ) (9727976696689,9727976696694) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (4069/4000:ℚ) (10274782175244,10274782175249) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (3069/4000:ℚ) (6570967159830,6570967159852) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw122,pw0,![pw323,pw324,pw325,pw325]⟩

private theorem check_1111101111 : CornerCheck form profiles criticalQ box_1111101111 :=
  cornerCheck_leaf box_1111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt83 pt82 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_split box_111110111 false check_1111101110 check_1111101111

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw326 := cornerPower qLo qHi (277/320:ℚ) (7955547413956,7955547413971) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (283/320:ℚ) (8230397028285,8230397028299) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (243/320:ℚ) (6464392397209,6464392397231) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (323/320:ℚ) (10148997143908,10148997143912) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw229,pw122,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (14353/16000:ℚ) (8418326238178,8418326238191) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (14647/16000:ℚ) (8693265161585,8693265161596) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (12647/16000:ℚ) (6888487494218,6888487494239) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (15647/16000:ℚ) (9652581043796,9652581043802) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw229,pw278,![pw330,pw331,pw332,pw333]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt75 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw334 := cornerPower qLo qHi (1857/2000:ℚ) (8890691328553,8890691328563) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (1893/2000:ℚ) (9165413762043,9165413762051) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (1643/2000:ℚ) (7322446327900,7322446327918) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw229,pw229,![pw334,pw335,pw336,pw335]⟩

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw337 := cornerPower qLo qHi (14491/16000:ℚ) (8546973073320,8546973073332) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (14509/16000:ℚ) (8563806138374,8563806138386) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (17509/16000:ℚ) (11535530928352,11535530928366) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw278,![pw337,pw338,pw338,pw339]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt86 pt71 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw340 := cornerPower qLo qHi (7497/8000:ℚ) (9021944120805,9021944120815) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (7503/8000:ℚ) (9033390931481,9033390931490) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (8503/8000:ℚ) (11014715428661,11014715428671) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw229,![pw340,pw341,pw341,pw342]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw343 := cornerPower qLo qHi (14787/16000:ℚ) (8825331489634,8825331489645) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (15213/16000:ℚ) (9231689955585,9231689955593) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (12213/16000:ℚ) (6517599381188,6517599381210) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (14213/16000:ℚ) (8288552249985,8288552249998) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw278,pw229,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (1529/1600:ℚ) (9305858210294,9305858210301) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1571/1600:ℚ) (9714252296001,9714252296006) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1271/1600:ℚ) (6942953779472,6942953779492) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1371/1600:ℚ) (7828466705845,7828466705861) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw278,pw293,![pw347,pw348,pw349,pw350]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_leaf box_1111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt82 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def box_11111110010 : RayRectangle := box_1111111001.half true false

private def pw351 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (30077/32000:ℚ) (9064419600919,9064419600928) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (30923/32000:ℚ) (9471836882395,9471836882402) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (24923/32000:ℚ) (6729036098304,6729036098325) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (27923/32000:ℚ) (8057297415087,8057297415102) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw278,pw351,![pw352,pw353,pw354,pw355]⟩

private def pw356 := cornerPower qLo qHi (6043/6400:ℚ) (9130425935076,9130425935084) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (6157/6400:ℚ) (9404928106987,9404928106994) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (5357/6400:ℚ) (7543075381870,7543075381888) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (5957/6400:ℚ) (8925337668714,8925337668724) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw229,pw351,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (29/32:ℚ) pw249.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw249 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110010 : CornerCheck form profiles criticalQ box_11111110010 :=
  cornerCheck_leaf box_11111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt92 pt87 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111110011 : RayRectangle := box_1111111001.half true true

private def pw361 := cornerPower qLo qHi (15359/16000:ℚ) (9372506577855,9372506577862) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (15641/16000:ℚ) (9646715153961,9646715153966) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (13641/16000:ℚ) (7766112301541,7766112301557) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (14641/16000:ℚ) (8687621610674,8687621610685) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw229,pw293,![pw361,pw362,pw363,pw364]⟩

private def pw365 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (15/16:ℚ) pw365.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw365 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110011 : CornerCheck form profiles criticalQ box_11111110011 :=
  cornerCheck_leaf box_11111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt91 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_split box_1111111001 true check_11111110010 check_11111110011

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def box_1111111010 : RayRectangle := box_111111101.half false false

private def box_11111110100 : RayRectangle := box_1111111010.half true false

private def pw366 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (6189/6400:ℚ) (9482519670490,9482519670496) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (6411/6400:ℚ) (10027255234107,10027255234111) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (4811/6400:ℚ) (6361395975078,6361395975101) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (5011/6400:ℚ) (6785610139849,6785610139870) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw122,pw366,![pw367,pw368,pw369,pw370]⟩

private def pw371 := cornerPower qLo qHi (31083/32000:ℚ) (9549631192435,9549631192441) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (31917/32000:ℚ) (9958921233312,9958921233315) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (25917/32000:ℚ) (7159332174427,7159332174446) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (26917/32000:ℚ) (7602078481849,7602078481866) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw278,pw366,![pw371,pw372,pw373,pw374]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (31/32:ℚ) pw305.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110100 : CornerCheck form profiles criticalQ box_11111110100 :=
  cornerCheck_leaf box_11111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt95 pt91 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111110101 : RayRectangle := box_1111111010.half true true

private def pw375 := cornerPower qLo qHi (15793/16000:ℚ) (9795722793078,9795722793082) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (16207/16000:ℚ) (10205829062494,10205829062499) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (13207/16000:ℚ) (7378151585618,7378151585636) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw278,pw0,![pw375,pw376,pw377,pw377]⟩

private def pw378 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (1:ℚ) pw378.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw378 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110101 : CornerCheck form profiles criticalQ box_11111110101 :=
  cornerCheck_leaf box_11111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt84 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1111111010 : CornerCheck form profiles criticalQ box_1111111010 :=
  cornerCheck_split box_1111111010 true check_11111110100 check_11111110101

private def box_1111111011 : RayRectangle := box_111111101.half false true

private def box_11111110110 : RayRectangle := box_1111111011.half true false

private def box_111111101100 : RayRectangle := box_11111110110.half false false

private def pw379 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (30649/32000:ℚ) (9339160451351,9339160451358) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (31351/32000:ℚ) (9680461987531,9680461987536) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (26351/32000:ℚ) (7350279480394,7350279480413) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (28351/32000:ℚ) (8253917840317,8253917840331) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw379,pw293,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower qLo qHi (1947/2000:ℚ) (9583252418664,9583252418670) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (3981/4000:ℚ) (9924818943453,9924818943457) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (839/1000:ℚ) (7571214786497,7571214786514) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3481/4000:ℚ) (8023023309213,8023023309228) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw379,pw366,![pw384,pw385,pw386,pw387]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (27/32:ℚ) pw292.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw292 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101100 : CornerCheck form profiles criticalQ box_111111101100 :=
  cornerCheck_leaf box_111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt96 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111101101 : RayRectangle := box_11111110110.half false true

private def pw388 := cornerPower qLo qHi (31221/32000:ℚ) (9616917234842,9616917234848) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (31779/32000:ℚ) (9890759845619,9890759845623) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (27779/32000:ℚ) (7991538782131,7991538782146) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (28779/32000:ℚ) (8452282330993,8452282331006) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw229,pw366,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (27/32:ℚ) (7/8:ℚ) pw392.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw392 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101101 : CornerCheck form profiles criticalQ box_111111101101 :=
  cornerCheck_leaf box_111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt94 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11111110110 : CornerCheck form profiles criticalQ box_11111110110 :=
  cornerCheck_split box_11111110110 false check_111111101100 check_111111101101

private def box_11111110111 : RayRectangle := box_1111111011.half true true

private def box_111111101110 : RayRectangle := box_11111110111.half false false

private def pw393 := cornerPower qLo qHi (6331/6400:ℚ) (9829660871492,9829660871496) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (6469/6400:ℚ) (10171416803290,10171416803294) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (5469/6400:ℚ) (7794555611469,7794555611485) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw379,pw0,![pw393,pw394,pw395,pw395]⟩

private theorem check_111111101110 : CornerCheck form profiles criticalQ box_111111101110 :=
  cornerCheck_leaf box_111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111101111 : RayRectangle := box_11111110111.half false true

private def pw396 := cornerPower qLo qHi (7931/8000:ℚ) (9863642251033,9863642251037) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (8069/8000:ℚ) (10137047459414,10137047459418) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (7069/8000:ℚ) (8219336984792,8219336984806) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw229,pw0,![pw396,pw397,pw398,pw398]⟩

private theorem check_111111101111 : CornerCheck form profiles criticalQ box_111111101111 :=
  cornerCheck_leaf box_111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt100 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11111110111 : CornerCheck form profiles criticalQ box_11111110111 :=
  cornerCheck_split box_11111110111 false check_111111101110 check_111111101111

private theorem check_1111111011 : CornerCheck form profiles criticalQ box_1111111011 :=
  cornerCheck_split box_1111111011 true check_11111110110 check_11111110111

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_split box_111111101 false check_1111111010 check_1111111011

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def pw399 := cornerPower qLo qHi (597/640:ℚ) (8956228986162,8956228986172) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (603/640:ℚ) (9099313975784,9099313975793) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (563/640:ℚ) (8161361871378,8161361871393) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (643/640:ℚ) (10074396910315,10074396910318) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw293,pw229,![pw399,pw400,pw401,pw402]⟩

private def pw403 := cornerPower qLo qHi (30353/32000:ℚ) (9196608853283,9196608853291) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (30647/32000:ℚ) (9338194551218,9338194551225) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (28647/32000:ℚ) (8390919153029,8390919153042) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (31647/32000:ℚ) (9825723801903,9825723801907) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw293,pw351,![pw403,pw404,pw405,pw406]⟩

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_leaf box_11111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt93 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def pw407 := cornerPower qLo qHi (3857/4000:ℚ) (9439330323573,9439330323579) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (3893/4000:ℚ) (9579352070741,9579352070747) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (3643/4000:ℚ) (8622818060152,8622818060164) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw293,pw293,![pw407,pw408,pw409,pw408]⟩

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_leaf box_11111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt94 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def box_11111111010 : RayRectangle := box_1111111101.half true false

private def pw410 := cornerPower qLo qHi (30491/32000:ℚ) (9262968021886,9262968021894) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (30509/32000:ℚ) (9271636542122,9271636542129) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (33509/32000:ℚ) (10757651226563,10757651226572) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw351,![pw410,pw411,pw411,pw412]⟩

private theorem check_11111111010 : CornerCheck form profiles criticalQ box_11111111010 :=
  cornerCheck_leaf box_11111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt104 pt89 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111011 : RayRectangle := box_1111111101.half true true

private def pw413 := cornerPower qLo qHi (15497/16000:ℚ) (9506329121480,9506329121487) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (15503/16000:ℚ) (9512163366031,9512163366037) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (16503/16000:ℚ) (10502834434432,10502834434439) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw0,pw293,![pw413,pw414,pw414,pw415]⟩

private theorem check_11111111011 : CornerCheck form profiles criticalQ box_11111111011 :=
  cornerCheck_leaf box_11111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt105 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_split box_1111111101 true check_11111111010 check_11111111011

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw416 := cornerPower qLo qHi (30787/32000:ℚ) (9405896548866,9405896548872) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (31213/32000:ℚ) (9613011835064,9613011835070) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (28213/32000:ℚ) (8190330495884,8190330495898) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (30213/32000:ℚ) (9129468059679,9129468059688) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw351,pw293,![pw416,pw417,pw418,pw419]⟩

private def pw420 := cornerPower qLo qHi (3129/3200:ℚ) (9650625600960,9650625600966) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (3171/3200:ℚ) (9856743978707,9856743978711) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (2871/3200:ℚ) (8420185539395,8420185539408) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (2971/3200:ℚ) (8889742813816,8889742813826) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw351,pw366,![pw420,pw421,pw422,pw423]⟩

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_leaf box_111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt100 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def box_1111111110010 : RayRectangle := box_111111111001.half true false

private def pw424 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (62077/64000:ℚ) (9527971077999,9527971078005) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (62923/64000:ℚ) (9734596373286,9734596373291) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (56923/64000:ℚ) (8304964527415,8304964527428) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (59923/64000:ℚ) (9009311157944,9009311157954) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw351,pw424,![pw425,pw426,pw427,pw428]⟩

private def pw429 := cornerPower qLo qHi (12443/12800:ℚ) (9561564170588,9561564170594) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (12557/12800:ℚ) (9700779935972,9700779935977) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (11757/12800:ℚ) (8739640401936,8739640401947) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (12357/12800:ℚ) (9457034006431,9457034006437) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw293,pw424,![pw429,pw430,pw431,pw432]⟩

private def pw433 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap34Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (61/64:ℚ) pw305.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw305 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110010 : CornerCheck form profiles criticalQ box_1111111110010 :=
  cornerCheck_leaf box_1111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt110 pt105 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111110011 : RayRectangle := box_111111111001.half true true

private def pw434 := cornerPower qLo qHi (31359/32000:ℚ) (9684377477135,9684377477140) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (31641/32000:ℚ) (9822771381736,9822771381740) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (29641/32000:ℚ) (8857041934758,8857041934769) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (30641/32000:ℚ) (9335297072054,9335297072061) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw293,pw366,![pw434,pw435,pw436,pw437]⟩

private def pw438 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (31/32:ℚ) pw438.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw438 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110011 : CornerCheck form profiles criticalQ box_1111111110011 :=
  cornerCheck_leaf box_1111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt109 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_split box_111111111001 true check_1111111110010 check_1111111110011

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def box_111111111010 : RayRectangle := box_11111111101.half false false

private def box_1111111110100 : RayRectangle := box_111111111010.half true false

private def pw439 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (12589/12800:ℚ) (9739991412529,9739991412533) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (12811/12800:ℚ) (10013624194678,10013624194681) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (11211/12800:ℚ) (8105142515482,8105142515496) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (11411/12800:ℚ) (8335509327443,8335509327456) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw229,pw439,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (63083/64000:ℚ) (9773858178321,9773858178326) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (63917/64000:ℚ) (9979452815710,9979452815714) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (57917/64000:ℚ) (8535991417776,8535991417788) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (58917/64000:ℚ) (8770765090046,8770765090056) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw351,pw439,![pw444,pw445,pw446,pw447]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (63/64:ℚ) pw378.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw378 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110100 : CornerCheck form profiles criticalQ box_1111111110100 :=
  cornerCheck_leaf box_1111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt113 pt109 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111111110101 : RayRectangle := box_111111111010.half true true

private def pw448 := cornerPower qLo qHi (31793/32000:ℚ) (9897666892587,9897666892591) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (32207/32000:ℚ) (10102721068919,10102721068923) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (29207/32000:ℚ) (8652380074245,8652380074256) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw351,pw0,![pw448,pw449,pw450,pw450]⟩

private def pw451 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (1:ℚ) pw451.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw451 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110101 : CornerCheck form profiles criticalQ box_1111111110101 :=
  cornerCheck_leaf box_1111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt102 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111111111010 : CornerCheck form profiles criticalQ box_111111111010 :=
  cornerCheck_split box_111111111010 true check_1111111110100 check_1111111110101

private def box_111111111011 : RayRectangle := box_11111111101.half false true

private def box_1111111110110 : RayRectangle := box_111111111011.half true false

private def box_11111111101100 : RayRectangle := box_1111111110110.half false false

private def pw452 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (62649/64000:ℚ) (9667496102778,9667496102783) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (63351/64000:ℚ) (9839752269036,9839752269040) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (58351/64000:ℚ) (8637594399591,8637594399602) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (60351/64000:ℚ) (9111514764681,9111514764689) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw452,pw366,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (3947/4000:ℚ) (9790807825826,9790807825830) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7981/8000:ℚ) (9962383297553,9962383297556) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (1839/2000:ℚ) (8754490272609,8754490272620) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (7481/8000:ℚ) (8991445490149,8991445490159) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw452,pw439,![pw457,pw458,pw459,pw460]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (29/32:ℚ) (59/64:ℚ) pw365.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw365 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101100 : CornerCheck form profiles criticalQ box_11111111101100 :=
  cornerCheck_leaf box_11111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt114 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111101101 : RayRectangle := box_1111111110110.half false true

private def pw461 := cornerPower qLo qHi (63221/64000:ℚ) (9807768309843,9807768309847) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (63779/64000:ℚ) (9945324566723,9945324566726) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (59779/64000:ℚ) (8975020638307,8975020638317) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (60779/64000:ℚ) (9214143242591,9214143242599) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw293,pw439,![pw461,pw462,pw463,pw464]⟩

private def pw465 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (59/64:ℚ) (15/16:ℚ) pw465.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw465 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101101 : CornerCheck form profiles criticalQ box_11111111101101 :=
  cornerCheck_leaf box_11111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt112 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111111110110 : CornerCheck form profiles criticalQ box_1111111110110 :=
  cornerCheck_split box_1111111110110 false check_11111111101100 check_11111111101101

private def box_1111111110111 : RayRectangle := box_111111111011.half true true

private def box_11111111101110 : RayRectangle := box_1111111110111.half false false

private def pw466 := cornerPower qLo qHi (12731/12800:ℚ) (9914695424430,9914695424433) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (12869/12800:ℚ) (10085573993114,10085573993117) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (11869/12800:ℚ) (8871965079234,8871965079245) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw452,pw0,![pw466,pw467,pw468,pw468]⟩

private theorem check_11111111101110 : CornerCheck form profiles criticalQ box_11111111101110 :=
  cornerCheck_leaf box_11111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11111111101111 : RayRectangle := box_1111111110111.half false true

private def pw469 := cornerPower qLo qHi (15931/16000:ℚ) (9931734757162,9931734757166) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (16069/16000:ℚ) (10068437669976,10068437669979) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (15069/16000:ℚ) (9093574516098,9093574516107) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw293,pw0,![pw469,pw470,pw471,pw471]⟩

private theorem check_11111111101111 : CornerCheck form profiles criticalQ box_11111111101111 :=
  cornerCheck_leaf box_11111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt119 pt118 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1111111110111 : CornerCheck form profiles criticalQ box_1111111110111 :=
  cornerCheck_split box_1111111110111 false check_11111111101110 check_11111111101111

private theorem check_111111111011 : CornerCheck form profiles criticalQ box_111111111011 :=
  cornerCheck_split box_111111111011 true check_1111111110110 check_1111111110111

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_split box_11111111101 false check_111111111010 check_111111111011

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def pw472 := cornerPower qLo qHi (1237/1280:ℚ) (9472807861295,9472807861301) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (1243/1280:ℚ) (9545735901013,9545735901019) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (1203/1280:ℚ) (9063464287175,9063464287184) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (1283/1280:ℚ) (10037173015119,10037173015122) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw366,pw293,![pw472,pw473,pw474,pw475]⟩

private def pw476 := cornerPower qLo qHi (62353/64000:ℚ) (9595200878996,9595200879002) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (62647/64000:ℚ) (9667006949696,9667006949701) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (60647/64000:ℚ) (9182446232921,9182446232929) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (63647/64000:ℚ) (9912720548262,9912720548265) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw366,pw424,![pw476,pw477,pw478,pw479]⟩

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_leaf box_1111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt111 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def pw480 := cornerPower qLo qHi (7857/8000:ℚ) (9718172823605,9718172823610) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (7893/8000:ℚ) (9788842093842,9788842093846) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (7643/8000:ℚ) (9301999921819,9301999921826) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw366,pw366,![pw480,pw481,pw482,pw481]⟩

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_leaf box_1111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt112 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def box_1111111111010 : RayRectangle := box_111111111101.half true false

private def pw483 := cornerPower qLo qHi (62491/64000:ℚ) (9628881163133,9628881163139) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (62509/64000:ℚ) (9633277454157,9633277454162) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (65509/64000:ℚ) (10376273227947,10376273227953) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw424,![pw483,pw484,pw484,pw485]⟩

private theorem check_1111111111010 : CornerCheck form profiles criticalQ box_1111111111010 :=
  cornerCheck_leaf box_1111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt122 pt107 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111011 : RayRectangle := box_111111111101.half true true

private def pw486 := cornerPower qLo qHi (31497/32000:ℚ) (9752011600736,9752011600741) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (31503/32000:ℚ) (9754956154284,9754956154289) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (32503/32000:ℚ) (10250279205108,10250279205113) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw0,pw366,![pw486,pw487,pw487,pw488]⟩

private theorem check_1111111111011 : CornerCheck form profiles criticalQ box_1111111111011 :=
  cornerCheck_leaf box_1111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_split box_111111111101 true check_1111111111010 check_1111111111011

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw489 := cornerPower qLo qHi (62787/64000:ℚ) (9701269719063,9701269719068) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (63213/64000:ℚ) (9805801321703,9805801321707) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (60213/64000:ℚ) (9078514794486,9078514794495) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (62213/64000:ℚ) (9561077002601,9561077002607) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw424,pw366,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (6329/6400:ℚ) (9824739625462,9824739625466) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (6371/6400:ℚ) (9928276628063,9928276628066) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (6071/6400:ℚ) (9197569322500,9197569322508) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (6171/6400:ℚ) (9438845463488,9438845463494) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw424,pw439,![pw493,pw494,pw495,pw496]⟩

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_leaf box_11111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt118 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def box_111111111110010 : RayRectangle := box_11111111111001.half true false

private def pw497 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (126077/128000:ℚ) (9762932634222,9762932634227) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (126923/128000:ℚ) (9866968840138,9866968840141) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (120923/128000:ℚ) (9137970499852,9137970499860) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (123923/128000:ℚ) (9499888677931,9499888677938) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw424,pw497,![pw498,pw499,pw500,pw501]⟩

private def pw502 := cornerPower qLo qHi (25243/25600:ℚ) (9779875290353,9779875290358) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (25357/25600:ℚ) (9849970623713,9849970623717) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (24557/25600:ℚ) (9361990564877,9361990564884) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (25157/25600:ℚ) (9727118712149,9727118712154) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw366,pw497,![pw502,pw503,pw504,pw505]⟩

private def pw506 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap40Cap : ℚ := cornerSeparatedError qHi (31/32:ℚ) (125/128:ℚ) pw378.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw378 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110010 : CornerCheck form profiles criticalQ box_111111111110010 :=
  cornerCheck_leaf box_111111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt128 pt123 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111110011 : RayRectangle := box_11111111111001.half true true

private def pw507 := cornerPower qLo qHi (63359/64000:ℚ) (9841721767781,9841721767785) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (63641/64000:ℚ) (9911239486422,9911239486426) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (61641/64000:ℚ) (9422123420417,9422123420423) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (62641/64000:ℚ) (9665539545258,9665539545263) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw366,pw439,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (63/64:ℚ) pw511.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw511 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110011 : CornerCheck form profiles criticalQ box_111111111110011 :=
  cornerCheck_leaf box_111111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt128 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_split box_11111111111001 true check_111111111110010 check_111111111110011

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def box_11111111111010 : RayRectangle := box_1111111111101.half false false

private def box_111111111110100 : RayRectangle := box_11111111111010.half true false

private def pw512 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (25389/25600:ℚ) (9869679700307,9869679700311) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (25611/25600:ℚ) (10006811241592,10006811241595) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (24011/25600:ℚ) (9034225804285,9034225804294) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (24211/25600:ℚ) (9153785615681,9153785615689) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw293,pw512,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (127083/128000:ℚ) (9886690454886,9886690454889) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (127917/128000:ℚ) (9989724458144,9989724458147) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (121917/128000:ℚ) (9257311019004,9257311019011) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (122917/128000:ℚ) (9377947604431,9377947604438) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw424,pw512,![pw517,pw518,pw519,pw520]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (127/128:ℚ) pw451.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw451 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110100 : CornerCheck form profiles criticalQ box_111111111110100 :=
  cornerCheck_leaf box_111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt131 pt127 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111111111110101 : RayRectangle := box_11111111111010.half true true

private def pw521 := cornerPower qLo qHi (63793/64000:ℚ) (9948784885930,9948784885933) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (64207/64000:ℚ) (10051312104295,10051312104299) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (61207/64000:ℚ) (9317195347342,9317195347349) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw424,pw0,![pw521,pw522,pw523,pw523]⟩

private def pw524 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (1:ℚ) pw524.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw524 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110101 : CornerCheck form profiles criticalQ box_111111111110101 :=
  cornerCheck_leaf box_111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt120 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111111111010 : CornerCheck form profiles criticalQ box_11111111111010 :=
  cornerCheck_split box_11111111111010 true check_111111111110100 check_111111111110101

private def box_11111111111011 : RayRectangle := box_1111111111101.half false true

private def box_111111111110110 : RayRectangle := box_11111111111011.half true false

private def box_1111111111101100 : RayRectangle := box_111111111110110.half false false

private def pw525 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (126649/128000:ℚ) (9833229343590,9833229343594) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (127351/128000:ℚ) (9919756707312,9919756707315) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (122351/128000:ℚ) (9309596490349,9309596490356) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (124351/128000:ℚ) (9551944299220,9551944299226) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw525,pw439,![pw526,pw527,pw528,pw529]⟩

private def pw530 := cornerPower qLo qHi (7947/8000:ℚ) (9895199885814,9895199885818) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (15981/16000:ℚ) (9981185108464,9981185108467) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (3839/4000:ℚ) (9369605173573,9369605173581) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (15481/16000:ℚ) (9490777595768,9490777595774) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw525,pw512,![pw530,pw531,pw532,pw533]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (61/64:ℚ) (123/128:ℚ) pw438.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw438 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101100 : CornerCheck form profiles criticalQ box_1111111111101100 :=
  cornerCheck_leaf box_1111111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt132 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111101101 : RayRectangle := box_111111111110110.half false true

private def pw534 := cornerPower qLo qHi (127221/128000:ℚ) (9903712018357,9903712018361) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (127779/128000:ℚ) (9972648454284,9972648454288) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (123779/128000:ℚ) (9482398250207,9482398250214) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (124779/128000:ℚ) (9604104833200,9604104833206) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw366,pw512,![pw534,pw535,pw536,pw537]⟩

private def pw538 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (123/128:ℚ) (31/32:ℚ) pw538.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw538 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101101 : CornerCheck form profiles criticalQ box_1111111111101101 :=
  cornerCheck_leaf box_1111111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt135 pt130 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_111111111110110 : CornerCheck form profiles criticalQ box_111111111110110 :=
  cornerCheck_split box_111111111110110 false check_1111111111101100 check_1111111111101101

private def box_111111111110111 : RayRectangle := box_11111111111011.half true true

private def box_1111111111101110 : RayRectangle := box_111111111110111.half false false

private def pw539 := cornerPower qLo qHi (25531/25600:ℚ) (9957313997311,9957313997315) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (25669/25600:ℚ) (10042753357000,10042753357003) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (24669/25600:ℚ) (9429756039006,9429756039013) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw525,pw0,![pw539,pw540,pw541,pw541]⟩

private theorem check_1111111111101110 : CornerCheck form profiles criticalQ box_1111111111101110 :=
  cornerCheck_leaf box_1111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt133 pt135 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap44Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1111111111101111 : RayRectangle := box_111111111110111.half false true

private def pw542 := cornerPower qLo qHi (31931/32000:ℚ) (9965845805884,9965845805887) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (32069/32000:ℚ) (10034197300869,10034197300872) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (31069/32000:ℚ) (9542814817375,9542814817381) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw366,pw0,![pw542,pw543,pw544,pw544]⟩

private theorem check_1111111111101111 : CornerCheck form profiles criticalQ box_1111111111101111 :=
  cornerCheck_leaf box_1111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt137 pt136 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_111111111110111 : CornerCheck form profiles criticalQ box_111111111110111 :=
  cornerCheck_split box_111111111110111 false check_1111111111101110 check_1111111111101111

private theorem check_11111111111011 : CornerCheck form profiles criticalQ box_11111111111011 :=
  cornerCheck_split box_11111111111011 true check_111111111110110 check_111111111110111

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_split box_1111111111101 false check_11111111111010 check_11111111111011

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def pw545 := cornerPower qLo qHi (2517/2560:ℚ) (9735086785811,9735086785815) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (2523/2560:ℚ) (9771893703062,9771893703067) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (2483/2560:ℚ) (9527484542420,9527484542426) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (2563/2560:ℚ) (10018580144462,10018580144465) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw439,pw366,![pw545,pw546,pw547,pw548]⟩

private def pw549 := cornerPower qLo qHi (126353/128000:ℚ) (9796828786168,9796828786172) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (126647/128000:ℚ) (9832983226719,9832983226723) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (124647/128000:ℚ) (9588006759937,9588006759943) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (127647/128000:ℚ) (9956324976591,9956324976594) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw439,pw497,![pw549,pw550,pw551,pw552]⟩

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_leaf box_111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt129 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def pw553 := cornerPower qLo qHi (15857/16000:ℚ) (9858714731904,9858714731908) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (15893/16000:ℚ) (9894213146658,9894213146662) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (15643/16000:ℚ) (9648670304346,9648670304351) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw439,pw439,![pw553,pw554,pw555,pw554]⟩

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_leaf box_111111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt130 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def box_111111111111010 : RayRectangle := box_11111111111101.half true false

private def pw556 := cornerPower qLo qHi (126491/128000:ℚ) (9813793116750,9813793116754) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (126509/128000:ℚ) (9816006654047,9816006654051) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (129509/128000:ℚ) (10187495454718,10187495454722) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw0,pw497,![pw556,pw557,pw557,pw558]⟩

private theorem check_111111111111010 : CornerCheck form profiles criticalQ box_111111111111010 :=
  cornerCheck_leaf box_111111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt140 pt125 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_111111111111011 : RayRectangle := box_11111111111101.half true true

private def pw559 := cornerPower qLo qHi (63497/64000:ℚ) (9875718512943,9875718512947) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (63503/64000:ℚ) (9877197613635,9877197613639) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (64503/64000:ℚ) (10124854183321,10124854183324) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw0,pw439,![pw559,pw560,pw560,pw561]⟩

private theorem check_111111111111011 : CornerCheck form profiles criticalQ box_111111111111011 :=
  cornerCheck_leaf box_111111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_split box_11111111111101 true check_111111111111010 check_111111111111011

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def box_111111111111100 : RayRectangle := box_11111111111110.half true false

private def box_1111111111111000 : RayRectangle := box_111111111111100.half false false

private def pw562 := cornerPower qLo qHi (126787/128000:ℚ) (9850216897422,9850216897426) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (127213/128000:ℚ) (9902724966002,9902724966006) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (124213/128000:ℚ) (9535148542816,9535148542822) (by decide +kernel)

private def pw565 := cornerPower qLo qHi (126213/128000:ℚ) (9779629667190,9779629667195) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw497,pw439,![pw562,pw563,pw564,pw565]⟩

private def pw566 := cornerPower qLo qHi (12729/12800:ℚ) (9912226851907,9912226851910) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (12771/12800:ℚ) (9964114496210,9964114496213) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (12471/12800:ℚ) (9595688687963,9595688687969) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (12571/12800:ℚ) (9717927773525,9717927773530) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw497,pw512,![pw566,pw567,pw568,pw569]⟩

private theorem check_1111111111111000 : CornerCheck form profiles criticalQ box_1111111111111000 :=
  cornerCheck_leaf box_1111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt136 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111111001 : RayRectangle := box_111111111111100.half false true

private def box_11111111111110010 : RayRectangle := box_1111111111111001.half true false

private def pw570 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (254077/256000:ℚ) (9881203921863,9881203921867) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (254923/256000:ℚ) (9933402228212,9933402228215) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (248923/256000:ℚ) (9565400938616,9565400938621) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (251923/256000:ℚ) (9748760704006,9748760704011) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw497,pw570,![pw571,pw572,pw573,pw574]⟩

private def pw575 := cornerPower qLo qHi (50843/51200:ℚ) (9889711610123,9889711610127) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (50957/51200:ℚ) (9924880683923,9924880683927) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (50157/51200:ℚ) (9679055001201,9679055001207) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (50757/51200:ℚ) (9863211056831,9863211056835) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw439,pw570,![pw575,pw576,pw577,pw578]⟩

private def pw579 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap46Cap : ℚ := cornerSeparatedError qHi (63/64:ℚ) (253/256:ℚ) pw451.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw451 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110010 : CornerCheck form profiles criticalQ box_11111111111110010 :=
  cornerCheck_leaf box_11111111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt146 pt141 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111111111110011 : RayRectangle := box_1111111111111001.half true true

private def pw580 := cornerPower qLo qHi (127359/128000:ℚ) (9920744385855,9920744385858) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (127641/128000:ℚ) (9955583234844,9955583234847) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (125641/128000:ℚ) (9709474942425,9709474942430) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (126641/128000:ℚ) (9832244889748,9832244889752) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw439,pw512,![pw580,pw581,pw582,pw583]⟩

private def pw584 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (127/128:ℚ) pw584.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw584 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110011 : CornerCheck form profiles criticalQ box_11111111111110011 :=
  cornerCheck_leaf box_11111111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt145 pt147 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111111111111001 : CornerCheck form profiles criticalQ box_1111111111111001 :=
  cornerCheck_split box_1111111111111001 true check_11111111111110010 check_11111111111110011

private theorem check_111111111111100 : CornerCheck form profiles criticalQ box_111111111111100 :=
  cornerCheck_split box_111111111111100 false check_1111111111111000 check_1111111111111001

private def box_111111111111101 : RayRectangle := box_11111111111110.half true true

private def box_1111111111111010 : RayRectangle := box_111111111111101.half false false

private def box_11111111111110100 : RayRectangle := box_1111111111111010.half true false

private def pw585 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (50989/51200:ℚ) (9934760984713,9934760984716) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (51211/51200:ℚ) (10003405406839,10003405406843) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (49611/51200:ℚ) (9512588831371,9512588831377) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (49811/51200:ℚ) (9573441723117,9573441723123) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw366,pw585,![pw586,pw587,pw588,pw589]⟩

private def pw590 := cornerPower qLo qHi (255083/256000:ℚ) (9943285658093,9943285658097) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (255917/256000:ℚ) (9994861741709,9994861741712) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (249917/256000:ℚ) (9626011761604,9626011761609) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (250917/256000:ℚ) (9687130905649,9687130905654) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw497,pw585,![pw590,pw591,pw592,pw593]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (255/256:ℚ) pw524.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw524 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110100 : CornerCheck form profiles criticalQ box_11111111111110100 :=
  cornerCheck_leaf box_11111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt149 pt145 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_11111111111110101 : RayRectangle := box_1111111111111010.half true true

private def pw594 := cornerPower qLo qHi (127793/128000:ℚ) (9974380311044,9974380311047) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (128207/128000:ℚ) (10025643936501,10025643936504) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (125207/128000:ℚ) (9656370130365,9656370130370) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw497,pw0,![pw594,pw595,pw596,pw596]⟩

private def pw597 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (1:ℚ) pw597.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw597 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110101 : CornerCheck form profiles criticalQ box_11111111111110101 :=
  cornerCheck_leaf box_11111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt138 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111111111111010 : CornerCheck form profiles criticalQ box_1111111111111010 :=
  cornerCheck_split box_1111111111111010 true check_11111111111110100 check_11111111111110101

private def box_1111111111111011 : RayRectangle := box_111111111111101.half false true

private def box_11111111111110110 : RayRectangle := box_1111111111111011.half true false

private def box_111111111111101100 : RayRectangle := box_11111111111110110.half false false

private def pw598 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (254649/256000:ℚ) (9916485281369,9916485281373) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (255351/256000:ℚ) (9959848528400,9959848528404) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (250351/256000:ℚ) (9652519933994,9652519934000) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (252351/256000:ℚ) (9775024654461,9775024654466) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw598,pw512,![pw599,pw600,pw601,pw602]⟩

private def pw603 := cornerPower qLo qHi (15947/16000:ℚ) (9947549006642,9947549006645) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (31981/32000:ℚ) (9990590919556,9990590919560) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (7839/8000:ℚ) (9682909100051,9682909100056) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (31481/32000:ℚ) (9744161062053,9744161062058) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw598,pw585,![pw603,pw604,pw605,pw606]⟩

private def gap50Cap : ℚ := cornerSeparatedError qHi (125/128:ℚ) (251/256:ℚ) pw511.cert.values.hi

private theorem gap50 : MomentGapBound criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentGapBound_rational_separated pw511 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101100 : CornerCheck form profiles criticalQ box_111111111111101100 :=
  cornerCheck_leaf box_111111111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt145 pt150 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111111101101 : RayRectangle := box_11111111111110110.half false true

private def pw607 := cornerPower qLo qHi (255221/256000:ℚ) (9951813029661,9951813029664) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (255779/256000:ℚ) (9986320771113,9986320771116) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (251779/256000:ℚ) (9739930099068,9739930099072) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (252779/256000:ℚ) (9801314675000,9801314675004) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw439,pw585,![pw607,pw608,pw609,pw610]⟩

private def pw611 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap51Cap : ℚ := cornerSeparatedError qHi (251/256:ℚ) (63/64:ℚ) pw611.cert.values.hi

private theorem gap51 : MomentGapBound criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentGapBound_rational_separated pw611 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101101 : CornerCheck form profiles criticalQ box_111111111111101101 :=
  cornerCheck_leaf box_111111111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt148 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_11111111111110110 : CornerCheck form profiles criticalQ box_11111111111110110 :=
  cornerCheck_split box_11111111111110110 false check_111111111111101100 check_111111111111101101

private def box_11111111111110111 : RayRectangle := box_1111111111111011.half true true

private def box_111111111111101110 : RayRectangle := box_11111111111110111.half false false

private def pw612 := cornerPower qLo qHi (51131/51200:ℚ) (9978648574654,9978648574657) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (51269/51200:ℚ) (10021368263917,10021368263920) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (50269/51200:ℚ) (9713333506801,9713333506806) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw598,pw0,![pw612,pw613,pw614,pw614]⟩

private theorem check_111111111111101110 : CornerCheck form profiles criticalQ box_111111111111101110 :=
  cornerCheck_leaf box_111111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt151 pt153 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap50Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_111111111111101111 : RayRectangle := box_11111111111110111.half false true

private def pw615 := cornerPower qLo qHi (63931/64000:ℚ) (9982917512185,9982917512188) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (64069/64000:ℚ) (10017093264499,10017093264502) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (63069/64000:ℚ) (9770420442262,9770420442267) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw439,pw0,![pw615,pw616,pw617,pw617]⟩

private theorem check_111111111111101111 : CornerCheck form profiles criticalQ box_111111111111101111 :=
  cornerCheck_leaf box_111111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt155 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap51Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11111111111110111 : CornerCheck form profiles criticalQ box_11111111111110111 :=
  cornerCheck_split box_11111111111110111 false check_111111111111101110 check_111111111111101111

private theorem check_1111111111111011 : CornerCheck form profiles criticalQ box_1111111111111011 :=
  cornerCheck_split box_1111111111111011 true check_11111111111110110 check_11111111111110111

private theorem check_111111111111101 : CornerCheck form profiles criticalQ box_111111111111101 :=
  cornerCheck_split box_111111111111101 false check_1111111111111010 check_1111111111111011

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_split box_11111111111110 true check_111111111111100 check_111111111111101

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def pw618 := cornerPower qLo qHi (5077/5120:ℚ) (9867215270614,9867215270618) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (5083/5120:ℚ) (9885704029000,9885704029003) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (5043/5120:ℚ) (9762687168192,9762687168197) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (5123/5120:ℚ) (10009288481070,10009288481073) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw512,pw439,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (254353/256000:ℚ) (9898222000390,9898222000394) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (254647/256000:ℚ) (9916361839131,9916361839135) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (252647/256000:ℚ) (9793203758635,9793203758639) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (255647/256000:ℚ) (9978153668971,9978153668974) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw512,pw570,![pw622,pw623,pw624,pw625]⟩

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_leaf box_11111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt147 pt157 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def pw626 := cornerPower qLo qHi (31857/32000:ℚ) (9929264619594,9929264619598) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (31893/32000:ℚ) (9947054670793,9947054670796) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (31643/32000:ℚ) (9823755485406,9823755485410) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw512,pw512,![pw626,pw627,pw628,pw627]⟩

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_leaf box_11111111111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt148 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def box_11111111111111010 : RayRectangle := box_1111111111111101.half true false

private def pw629 := cornerPower qLo qHi (254491/256000:ℚ) (9906735092056,9906735092060) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (254509/256000:ℚ) (9907845694443,9907845694446) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (257509/256000:ℚ) (10093587049165,10093587049169) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw0,pw570,![pw629,pw630,pw630,pw631]⟩

private theorem check_11111111111111010 : CornerCheck form profiles criticalQ box_11111111111111010 :=
  cornerCheck_leaf box_11111111111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt158 pt143 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_11111111111111011 : RayRectangle := box_1111111111111101.half true true

private def pw632 := cornerPower qLo qHi (127497/128000:ℚ) (9937787552518,9937787552521) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (127503/128000:ℚ) (9938528804661,9938528804664) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (128503/128000:ℚ) (10062355621221,10062355621225) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw0,pw512,![pw632,pw633,pw633,pw634]⟩

private theorem check_11111111111111011 : CornerCheck form profiles criticalQ box_11111111111111011 :=
  cornerCheck_leaf box_11111111111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt159 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap43Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_split box_1111111111111101 true check_11111111111111010 check_11111111111111011

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def box_11111111111111100 : RayRectangle := box_1111111111111110.half true false

private def box_111111111111111000 : RayRectangle := box_11111111111111100.half false false

private def pw635 := cornerPower qLo qHi (254787/256000:ℚ) (9925004165289,9925004165292) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (255213/256000:ℚ) (9951318615616,9951318615620) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (252213/256000:ℚ) (9766553522736,9766553522741) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (254213/256000:ℚ) (9889588290996,9889588290999) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw570,pw512,![pw635,pw636,pw637,pw638]⟩

private def pw639 := cornerPower qLo qHi (25529/25600:ℚ) (9956077727076,9956077727079) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (25571/25600:ℚ) (9982051296454,9982051296457) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (25271/25600:ℚ) (9797074568668,9797074568672) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (25371/25600:ℚ) (9858591555569,9858591555573) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw570,pw585,![pw639,pw640,pw641,pw642]⟩

private theorem check_111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111000 :=
  cornerCheck_leaf box_111111111111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt154 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111111111111111001 : RayRectangle := box_11111111111111100.half false true

private def box_1111111111111110010 : RayRectangle := box_111111111111111001.half true false

private def pw643 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (510077/512000:ℚ) (9940536465013,9940536465016) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (510923/512000:ℚ) (9966680584143,9966680584146) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (504923/512000:ℚ) (9781809652323,9781809652327) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (507923/512000:ℚ) (9874085434235,9874085434239) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw570,pw643,![pw644,pw645,pw646,pw647]⟩

private def pw648 := cornerPower qLo qHi (102043/102400:ℚ) (9944799378536,9944799378539) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (102157/102400:ℚ) (9962414210841,9962414210844) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (101357/102400:ℚ) (9839044515959,9839044515963) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (101957/102400:ℚ) (9931518611072,9931518611076) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw512,pw643,![pw648,pw649,pw650,pw651]⟩

private def pw652 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap52Cap : ℚ := cornerSeparatedError qHi (127/128:ℚ) (509/512:ℚ) pw524.cert.values.hi

private theorem gap52 : MomentGapBound criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentGapBound_rational_separated pw524 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111110010 :=
  cornerCheck_leaf box_1111111111111110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt164 pt159 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap52Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_1111111111111110011 : RayRectangle := box_111111111111111001.half true true

private def pw653 := cornerPower qLo qHi (255359/256000:ℚ) (9960343098810,9960343098813) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (255641/256000:ℚ) (9977782495654,9977782495657) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (253641/256000:ℚ) (9854342319858,9854342319862) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (254641/256000:ℚ) (9915991515821,9915991515824) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw512,pw585,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap53Cap : ℚ := cornerSeparatedError qHi (509/512:ℚ) (255/256:ℚ) pw657.cert.values.hi

private theorem gap53 : MomentGapBound criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentGapBound_rational_separated pw657 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111110011 :=
  cornerCheck_leaf box_1111111111111110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt163 pt165 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap53Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private theorem check_111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111001 :=
  cornerCheck_split box_111111111111111001 true check_1111111111111110010 check_1111111111111110011

private theorem check_11111111111111100 : CornerCheck form profiles criticalQ box_11111111111111100 :=
  cornerCheck_split box_11111111111111100 false check_111111111111111000 check_111111111111111001

private def box_11111111111111101 : RayRectangle := box_1111111111111110.half true true

private def box_111111111111111010 : RayRectangle := box_11111111111111101.half false false

private def box_1111111111111110100 : RayRectangle := box_111111111111111010.half true false

private def pw658 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (102189/102400:ℚ) (9967360792915,9967360792918) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (102411/102400:ℚ) (10001702649928,10001702649931) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (100811/102400:ℚ) (9755170874147,9755170874152) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (101011/102400:ℚ) (9785863059022,9785863059026) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw439,pw658,![pw659,pw660,pw661,pw662]⟩

private def pw663 := cornerPower qLo qHi (511083/512000:ℚ) (9971627947811,9971627947815) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (511917/512000:ℚ) (9997430749021,9997430749024) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (505917/512000:ℚ) (9812348268185,9812348268190) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (506917/512000:ℚ) (9843106658688,9843106658693) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw570,pw658,![pw663,pw664,pw665,pw666]⟩

private def gap54Cap : ℚ := cornerSeparatedError qHi (255/256:ℚ) (511/512:ℚ) pw597.cert.values.hi

private theorem gap54 : MomentGapBound criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentGapBound_rational_separated pw597 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110100 : CornerCheck form profiles criticalQ box_1111111111111110100 :=
  cornerCheck_leaf box_1111111111111110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt167 pt163 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_1111111111111110101 : RayRectangle := box_111111111111111010.half true true

private def pw667 := cornerPower qLo qHi (255793/256000:ℚ) (9987187123560,9987187123563) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (256207/256000:ℚ) (10012818938323,10012818938326) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (253207/256000:ℚ) (9827630747292,9827630747297) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw570,pw0,![pw667,pw668,pw669,pw669]⟩

private def pw670 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap55Cap : ℚ := cornerSeparatedError qHi (511/512:ℚ) (1:ℚ) pw670.cert.values.hi

private theorem gap55 : MomentGapBound criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentGapBound_rational_separated pw670 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110101 : CornerCheck form profiles criticalQ box_1111111111111110101 :=
  cornerCheck_leaf box_1111111111111110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt156 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_111111111111111010 : CornerCheck form profiles criticalQ box_111111111111111010 :=
  cornerCheck_split box_111111111111111010 true check_1111111111111110100 check_1111111111111110101

private def box_111111111111111011 : RayRectangle := box_11111111111111101.half false true

private def box_1111111111111110110 : RayRectangle := box_111111111111111011.half true false

private def box_11111111111111101100 : RayRectangle := box_1111111111111110110.half false false

private def pw671 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (510649/512000:ℚ) (9958210328658,9958210328661) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (511351/512000:ℚ) (9979916811817,9979916811820) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (506351/512000:ℚ) (9825693045838,9825693045842) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (508351/512000:ℚ) (9887276162442,9887276162446) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw671,pw585,![pw672,pw673,pw674,pw675]⟩

private def pw676 := cornerPower qLo qHi (31947/32000:ℚ) (9973761778031,9973761778034) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (63981/64000:ℚ) (9995295051159,9995295051162) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (15839/16000:ℚ) (9840983188703,9840983188707) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (63481/64000:ℚ) (9871774644130,9871774644134) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw671,pw658,![pw676,pw677,pw678,pw679]⟩

private def gap56Cap : ℚ := cornerSeparatedError qHi (253/256:ℚ) (507/512:ℚ) pw584.cert.values.hi

private theorem gap56 : MomentGapBound criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentGapBound_rational_separated pw584 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111101100 : CornerCheck form profiles criticalQ box_11111111111111101100 :=
  cornerCheck_leaf box_11111111111111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt168 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_11111111111111101101 : RayRectangle := box_1111111111111110110.half false true

private def pw680 := cornerPower qLo qHi (511221/512000:ℚ) (9975895776753,9975895776756) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (511779/512000:ℚ) (9993159521703,9993159521706) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (507779/512000:ℚ) (9869648893534,9869648893538) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (508779/512000:ℚ) (9900473388712,9900473388715) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw512,pw658,![pw680,pw681,pw682,pw683]⟩

private def pw684 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap57Cap : ℚ := cornerSeparatedError qHi (507/512:ℚ) (127/128:ℚ) pw684.cert.values.hi

private theorem gap57 : MomentGapBound criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentGapBound_rational_separated pw684 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111101101 : CornerCheck form profiles criticalQ box_11111111111111101101 :=
  cornerCheck_leaf box_11111111111111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt171 pt166 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap54Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_1111111111111110110 : CornerCheck form profiles criticalQ box_1111111111111110110 :=
  cornerCheck_split box_1111111111111110110 false check_11111111111111101100 check_11111111111111101101

private def box_1111111111111110111 : RayRectangle := box_111111111111111011.half true true

private def box_11111111111111101110 : RayRectangle := box_1111111111111110111.half false false

private def pw685 := cornerPower qLo qHi (102331/102400:ℚ) (9989322181916,9989322181919) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (102469/102400:ℚ) (10010682027724,10010682027727) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (101469/102400:ℚ) (9856282104462,9856282104465) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw671,pw0,![pw685,pw686,pw687,pw687]⟩

private theorem check_11111111111111101110 : CornerCheck form profiles criticalQ box_11111111111111101110 :=
  cornerCheck_leaf box_11111111111111101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt169 pt171 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap56Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private def box_11111111111111101111 : RayRectangle := box_1111111111111110111.half false true

private def pw688 := cornerPower qLo qHi (127931/128000:ℚ) (9991457408704,9991457408707) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (128069/128000:ℚ) (10008545285464,10008545285467) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (127069/128000:ℚ) (9884964233424,9884964233428) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw512,pw0,![pw688,pw689,pw690,pw690]⟩

private theorem check_11111111111111101111 : CornerCheck form profiles criticalQ box_11111111111111101111 :=
  cornerCheck_leaf box_11111111111111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt173 pt172 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap57Cap) (ey:=gap55Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private theorem check_1111111111111110111 : CornerCheck form profiles criticalQ box_1111111111111110111 :=
  cornerCheck_split box_1111111111111110111 false check_11111111111111101110 check_11111111111111101111

private theorem check_111111111111111011 : CornerCheck form profiles criticalQ box_111111111111111011 :=
  cornerCheck_split box_111111111111111011 true check_1111111111111110110 check_1111111111111110111

private theorem check_11111111111111101 : CornerCheck form profiles criticalQ box_11111111111111101 :=
  cornerCheck_split box_11111111111111101 false check_111111111111111010 check_111111111111111011

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_split box_1111111111111110 true check_11111111111111100 check_11111111111111101

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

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

def weights : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]

def coeffs : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 6) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) (cornerShift 1 center x y) := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  have H := check_root x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfDirectBox11Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 6 → Fin 4 → ℚ := ![![(49/100:ℚ), (8/25:ℚ), (19/200:ℚ), (19/200:ℚ)], ![(49/100:ℚ), (8/25:ℚ), (3/25:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(1/2:ℚ), (8/25:ℚ), (11/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)]]
      let A : Fin 6 → Fin 3 → ℚ := ![![(9431/50000:ℚ), (10161/25000:ℚ), (20247/50000:ℚ)], ![(9431/50000:ℚ), (1192/3125:ℚ), (21497/50000:ℚ)], ![(6931/50000:ℚ), (5393/12500:ℚ), (21497/50000:ℚ)], ![(9/50:ℚ), (41/100:ℚ), (41/100:ℚ)], ![(9/50:ℚ), (39/100:ℚ), (43/100:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 6,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaHalfDirectBox11Chart1.center x y,?_⟩
  intro j
  have H := HlawkaHalfDirectBox11Chart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

