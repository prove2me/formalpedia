-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_00_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:14.456104+00:00
-- url     : https://prove2.me/submissions/bf60db58-0734-4aec-bc1f-9fba012ca413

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

namespace HlawkaCompactBox00Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(98973/524288:ℚ), (-245725/2097152:ℚ), (1508419/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)] ![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)] ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)],
  cornerProfileOf 0 ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)] ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)],
  cornerProfileOf 0 ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)] ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)] ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)] ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)] ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)],
  cornerProfileOf 0 ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)] ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]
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

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (3969119/8388608:ℚ) (3054174699651,3054174699679) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (12808097/8388608:ℚ) (19557246945648,19557246945739) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5252353/16777216:ℚ) (1587080004464,1587080004486) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (19913471/16777216:ℚ) (13120914786908,13120914786935) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (13640961/16777216:ℚ) (7203633487296,7203633487315) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (813121/4194304:ℚ) (742517554963,742517554979) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (5478335/4194304:ℚ) (15269953348332,15269953348379) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (2910273/4194304:ℚ) (5603056033037,5603056033062) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (566599/16777216:ℚ) (46538919058,46538919062) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (16210617/16777216:ℚ) (9470039780877,9470039780883) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (8955207/16777216:ℚ) (3697166940002,3697166940030) (by decide +kernel)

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

private def box_0001 : RayRectangle := box_000.half false true

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (716635/8388608:ℚ) (202599759642,202599759650) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (9105243/8388608:ℚ) (11387470503473,11387470503486) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (7671973/8388608:ℚ) (8680218583181,8680218583192) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (4119155/16777216:ℚ) (1079723935918,1079723935937) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (12507763/16777216:ℚ) (6278465072889,6278465072912) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (4269453/16777216:ℚ) (1142828989147,1142828989167) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (12658061/16777216:ℚ) (6398461190363,6398461190385) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw23 := cornerPower qLo qHi (7818821/33554432:ℚ) (993891687352,993891687371) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (34124219/33554432:ℚ) (10270475703889,10270475703893) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (32984645/33554432:ℚ) (9732197785323,9732197785328) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (1552687/33554432:ℚ) (76666295551,76666295556) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (26718511/33554432:ℚ) (6969274182674,6969274182694) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (23613137/33554432:ℚ) (5729816816488,5729816816513) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (15224529/33554432:ℚ) (2857796625341,2857796625368) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw26,pw27,pw28,pw29]⟩

private def pw30 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw31.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw32 := cornerPower qLo qHi (641617/4194304:ℚ) (510090070143,510090070156) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (3552687/4194304:ℚ) (7686338662728,7686338662745) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4835921/4194304:ℚ) (12530871059032,12530871059054) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (1059643/8388608:ℚ) (376585094500,376585094511) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5253947/8388608:ℚ) (4763530417023,4763530417050) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (7328965/8388608:ℚ) (8073211011499,8073211011514) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (3134661/8388608:ℚ) (2101017207370,2101017207395) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw35,pw36,pw37,pw38]⟩

private def gap3Cap : ℚ := pw30.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw39 := cornerPower qLo qHi (888139/8388608:ℚ) (284662572369,284662572379) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (7179595/8388608:ℚ) (7813982922737,7813982922753) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (3306165/8388608:ℚ) (2286104307911,2286104307937) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (5403317/8388608:ℚ) (4979955712781,4979955712808) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (6238441/33554432:ℚ) (694879334106,694879334121) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (23015657/33554432:ℚ) (5501734308649,5501734308674) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (18927383/33554432:ℚ) (4035378726992,4035378727020) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw46 := cornerPower qLo qHi (10924195/33554432:ℚ) (1688697910195,1688697910218) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (19312803/33554432:ℚ) (4166393022227,4166393022254) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (14241629/33554432:ℚ) (2570943026359,2570943026385) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (22630237/33554432:ℚ) (5356425433363,5356425433389) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw50 := cornerPower qLo qHi (5791259/67108864:ℚ) (205868056400,205868056409) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (47734299/67108864:ℚ) (5827816209373,5827816209398) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (52928997/67108864:ℚ) (6864552046273,6864552046294) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (27763173/67108864:ℚ) (2468691234235,2468691234261) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw50,pw51,pw52,pw53]⟩

private def pw54 := cornerPower qLo qHi (15162767/67108864:ℚ) (946481140327,946481140345) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (40328591/67108864:ℚ) (4461273563112,4461273563139) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (43557489/67108864:ℚ) (5040521974233,5040521974259) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (35168881/67108864:ℚ) (3591085156848,3591085156875) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw59.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def box_00111010 : RayRectangle := box_0011101.half true false

private def pw60 := cornerPower qLo qHi (14268403/134217728:ℚ) (286511986355,286511986365) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (89765875/134217728:ℚ) (5285781995389,5285781995415) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (111560717/134217728:ℚ) (7459844112123,7459844112141) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (52840461/134217728:ℚ) (2282120512446,2282120512472) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw58,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (33011419/134217728:ℚ) (1082746837433,1082746837452) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (74954459/134217728:ℚ) (3971776660920,3971776660948) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (92817701/134217728:ℚ) (5573425131157,5573425131182) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (67651877/134217728:ℚ) (3376183599825,3376183599853) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw64,pw65,pw66,pw67]⟩

private def pw68 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw69.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111010 : CornerCheck form profiles criticalQ box_00111010 :=
  cornerCheck_leaf box_00111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111011 : RayRectangle := box_0011101.half true true

private def pw70 := cornerPower qLo qHi (4462163/16777216:ℚ) (1225660080073,1225660080093) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (8656467/16777216:ℚ) (3503601597602,3503601597629) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (12315053/16777216:ℚ) (6125838071107,6125838071130) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (8120749/16777216:ℚ) (3166216299232,3166216299259) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw70,pw71,pw72,pw73]⟩

private def gap6Cap : ℚ := pw68.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111011 : CornerCheck form profiles criticalQ box_00111011 :=
  cornerCheck_leaf box_00111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt9 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_split box_0011101 true check_00111010 check_00111011

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw74 := cornerPower qLo qHi (4290659/16777216:ℚ) (1151838822991,1151838823010) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (10582115/16777216:ℚ) (4816968942100,4816968942127) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8292253/16777216:ℚ) (3272852431026,3272852431053) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (10389405/16777216:ℚ) (4678676219235,4678676219262) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw74,pw75,pw76,pw77]⟩

private def pw78 := cornerPower qLo qHi (19848521/67108864:ℚ) (1450350060085,1450350060107) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (36625737/67108864:ℚ) (3829703407477,3829703407504) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (38871735/67108864:ℚ) (4208550503538,4208550503566) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw78,pw79,pw80,pw80]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw81 := cornerPower qLo qHi (24534275/67108864:ℚ) (2029368121359,2029368121384) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (32922883/67108864:ℚ) (3234443598832,3234443598860) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (34185981/67108864:ℚ) (3433317900160,3433317900188) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (42574589/67108864:ℚ) (4861438267689,4861438267716) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw81,pw82,pw83,pw84]⟩

private def gap7Cap : ℚ := pw58.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt12 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def box_001111100 : RayRectangle := box_00111110.half true false

private def pw85 := cornerPower qLo qHi (42382927/134217728:ℚ) (1608932254189,1608932254211) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (67548751/134217728:ℚ) (3368030182787,3368030182815) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (83446193/134217728:ℚ) (4708238154197,4708238154224) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (75057585/134217728:ℚ) (3980441274640,3980441274667) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw85,pw86,pw87,pw88]⟩

private theorem check_001111100 : CornerCheck form profiles criticalQ box_001111100 :=
  cornerCheck_leaf box_001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt16 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_001111101 : RayRectangle := box_00111110.half true true

private def pw89 := cornerPower qLo qHi (11267203/33554432:ℚ) (1773506328974,1773506328998) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (15461507/33554432:ℚ) (2928621033441,2928621033468) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (22287229/33554432:ℚ) (5228317640528,5228317640554) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (18092925/33554432:ℚ) (3757058017465,3757058017493) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw89,pw90,pw91,pw92]⟩

private theorem check_001111101 : CornerCheck form profiles criticalQ box_001111101 :=
  cornerCheck_leaf box_001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_split box_00111110 true check_001111100 check_001111101

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def box_0011111100 : RayRectangle := box_001111110.half false false

private def pw93 := cornerPower qLo qHi (11095699/33554432:ℚ) (1730910413514,1730910413538) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (17387155/33554432:ℚ) (3527437616601,3527437616629) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (18264429/33554432:ℚ) (3813660201297,3813660201325) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (20361581/33554432:ℚ) (4530652764125,4530652764152) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (47068681/134217728:ℚ) (1899847166619,1899847166643) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (63845897/134217728:ℚ) (3080131296501,3080131296528) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (78760439/134217728:ℚ) (4296139746890,4296139746918) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw97,pw98,pw99,pw99]⟩

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt21 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half false true

private def pw100 := cornerPower qLo qHi (51754435/134217728:ℚ) (2208227206812,2208227206838) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (60143043/134217728:ℚ) (2801839569521,2801839569548) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (74074685/134217728:ℚ) (3898142129074,3898142129102) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (82463293/134217728:ℚ) (4620643218827,4620643218854) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw100,pw101,pw102,pw103]⟩

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt24 pt20 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 false check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw104 := cornerPower qLo qHi (24877283/67108864:ℚ) (2074520402856,2074520402881) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (29071587/67108864:ℚ) (2655617096701,2655617096728) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (42231581/67108864:ℚ) (4799506736224,4799506736251) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (38037277/67108864:ℚ) (4066259158044,4066259158071) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw104,pw105,pw106,pw107]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt22 pt24 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw108 := cornerPower qLo qHi (96823247/268435456:ℚ) (1986475134305,1986475134330) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (121989071/268435456:ℚ) (2864971467517,2864971467544) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (163223601/268435456:ℚ) (4545251072571,4545251072598) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (154834993/268435456:ℚ) (4180616275564,4180616275591) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw58,pw68,![pw108,pw109,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (106194755/268435456:ℚ) (2299732148937,2299732148963) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (114583363/268435456:ℚ) (2594241105657,2594241105684) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (153852093/268435456:ℚ) (4138631512551,4138631512579) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (162240701/268435456:ℚ) (4501946173738,4501946173765) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw68,![pw112,pw113,pw114,pw115]⟩

private def pw116 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw117.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt27 pt25 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw118 := cornerPower qLo qHi (101509001/268435456:ℚ) (2140988562851,2140988562876) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (118286217/268435456:ℚ) (2728366789522,2728366789549) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (158537847/268435456:ℚ) (4340183624930,4340183624957) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw118,pw119,pw120,pw120]⟩

private def pw121 := cornerPower qLo qHi (52097443/134217728:ℚ) (2231468468472,2231468468498) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (56291747/134217728:ℚ) (2522843896344,2522843896370) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (82120285/134217728:ℚ) (4590217838090,4590217838117) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (77925981/134217728:ℚ) (4224220707859,4224220707886) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw68,pw15,![pw121,pw122,pw123,pw124]⟩

private def gap9Cap : ℚ := pw116.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw116 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111111110 : CornerCheck form profiles criticalQ box_001111111110 :=
  cornerCheck_leaf box_001111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt26 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw125 := cornerPower qLo qHi (205703887/536870912:ℚ) (2186055744319,2186055744344) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (230869711/536870912:ℚ) (2624862892865,2624862892892) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (322778417/536870912:ℚ) (4464554694521,4464554694548) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (314389809/536870912:ℚ) (4282057286222,4282057286249) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw68,pw116,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (215075395/536870912:ℚ) (2345997001765,2345997001791) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (223464003/536870912:ℚ) (2492668519744,2492668519771) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (313406909/536870912:ℚ) (4260858311125,4260858311152) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (321795517/536870912:ℚ) (4443026141014,4443026141041) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw15,pw116,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap10Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw134.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111110 : CornerCheck form profiles criticalQ box_0011111111110 :=
  cornerCheck_leaf box_0011111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt31 pt28 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def pw135 := cornerPower qLo qHi (425315/1048576:ℚ) (2392601066552,2392601066578) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (623261/1048576:ℚ) (4384393082068,4384393082096) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw135,pw135,pw136,pw136]⟩

private def gap11Cap : ℚ := pw133.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111111111 : CornerCheck form profiles criticalQ box_0011111111111 :=
  cornerCheck_leaf box_0011111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt30 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_001111111111 : CornerCheck form profiles criticalQ box_001111111111 :=
  cornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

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

private def box_0100 : RayRectangle := box_010.half false false

private def pw137 := cornerPower qLo qHi (382439/1048576:ℚ) (2021746077718,2021746077742) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (906727/1048576:ℚ) (7942401422483,7942401422498) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1190425/1048576:ℚ) (12227419231943,12227419231963) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw137,pw138,pw137,pw139]⟩

private def pw140 := cornerPower qLo qHi (8804909/16777216:ℚ) (3599302817800,3599302817828) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (416301/16777216:ℚ) (28552226342,28552226346) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16360915/16777216:ℚ) (9609579890350,9609579890356) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw140,pw140,pw141,pw142]⟩

private def gap12Cap : ℚ := pw13.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw143 := cornerPower qLo qHi (5402389/8388608:ℚ) (4978600179502,4978600179529) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (11374827/8388608:ℚ) (16203881440203,16203881440259) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw143,pw143,pw143,pw144]⟩

private def pw145 := cornerPower qLo qHi (13490663/16777216:ℚ) (7078240032375,7078240032395) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (5102055/16777216:ℚ) (1515703982266,1515703982288) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (20063769/16777216:ℚ) (13278221045627,13278221045655) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw145,pw146,pw146,pw147]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw148 := cornerPower qLo qHi (403877/1048576:ℚ) (2204294074183,2204294074208) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (666021/1048576:ℚ) (4870627167431,4870627167457) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (120411/1048576:ℚ) (323772719370,323772719381) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (906843/1048576:ℚ) (7944011951358,7944011951374) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw148,pw149,pw150,pw151]⟩

private def pw152 := cornerPower qLo qHi (15609949/33554432:ℚ) (2973310311727,2973310311755) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (9555875/33554432:ℚ) (1365952370624,1365952370645) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (26333091/33554432:ℚ) (6810606442055,6810606442075) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw152,pw152,pw153,pw154]⟩

private def gap14Cap : ℚ := pw30.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw155 := cornerPower qLo qHi (20295703/33554432:ℚ) (4507441578240,4507441578267) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (11907095/33554432:ℚ) (1935777853371,1935777853395) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4870121/33554432:ℚ) (469319241721,469319241733) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (30035945/33554432:ℚ) (8389762888892,8389762888905) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw155,pw156,pw157,pw158]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def box_01101000 : RayRectangle := box_0110100.half false false

private def pw159 := cornerPower qLo qHi (103649/262144:ℚ) (2297735554613,2297735554639) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (136417/262144:ℚ) (3551333229705,3551333229733) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (92959/262144:ℚ) (1933628529244,1933628529268) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (191263/262144:ℚ) (6067425253529,6067425253553) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (29220029/67108864:ℚ) (2677140956475,2677140956502) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (29500227/67108864:ℚ) (2717943699654,2717943699681) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (46277443/67108864:ℚ) (5548433157956,5548433157981) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw163,pw163,pw164,pw165]⟩

private def gap16Cap : ℚ := pw58.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw58 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt20 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half false true

private def pw166 := cornerPower qLo qHi (33905783/67108864:ℚ) (3388823388952,3388823388980) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (25517175/67108864:ℚ) (2159729124280,2159729124305) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (24814473/67108864:ℚ) (2066224921125,2066224921150) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (49980297/67108864:ℚ) (6268372944353,6268372944376) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw166,pw167,pw168,pw169]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw59.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt39 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 false check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def box_0110101000 : RayRectangle := box_011010100.half false false

private def pw170 := cornerPower qLo qHi (839911/2097152:ℚ) (2344991257409,2344991257435) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (970983/2097152:ℚ) (2950934450100,2950934450127) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (995097/2097152:ℚ) (3067929822530,3067929822557) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1388313/2097152:ℚ) (5200748179973,5200748179999) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (56440189/134217728:ℚ) (2533396415531,2533396415557) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (69388931/134217728:ℚ) (3514609202446,3514609202474) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (86166147/134217728:ℚ) (4953785306607,4953785306634) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw174,pw174,pw175,pw176]⟩

private def gap18Cap : ℚ := pw68.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw68 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101000 : CornerCheck form profiles criticalQ box_0110101000 :=
  cornerCheck_leaf box_0110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt25 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101001 : RayRectangle := box_011010100.half false true

private def pw177 := cornerPower qLo qHi (61125943/134217728:ℚ) (2874760550496,2874760550523) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (52737335/134217728:ℚ) (2275065283701,2275065283727) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (64703177/134217728:ℚ) (3145939042881,3145939042909) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (89869001/134217728:ℚ) (5295409883259,5295409883284) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw177,pw178,pw179,pw180]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw69.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101001 : CornerCheck form profiles criticalQ box_0110101001 :=
  cornerCheck_leaf box_0110101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt45 pt42 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_split box_011010100 false check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw181 := cornerPower qLo qHi (115566263/268435456:ℚ) (2629600437956,2629600437983) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (107177655/268435456:ℚ) (2333560054491,2333560054516) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (144480585/268435456:ℚ) (3746251456370,3746251456398) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (169646409/268435456:ℚ) (4831973786771,4831973786798) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw58,pw68,![pw181,pw182,pw183,pw184]⟩

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt28 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def box_011010101010 : RayRectangle := box_01101010101.half false false

private def box_0110101010100 : RayRectangle := box_011010101010.half true false

private def pw185 := cornerPower qLo qHi (110880509/268435456:ℚ) (2462627363777,2462627363803) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (149166339/268435456:ℚ) (3940638790779,3940638790807) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (165943555/268435456:ℚ) (4665882984857,4665882984884) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw185,pw185,pw186,pw187]⟩

private def pw188 := cornerPower qLo qHi (224446903/536870912:ℚ) (2510068281038,2510068281064) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (216058295/536870912:ℚ) (2363012504882,2363012504908) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (304035401/536870912:ℚ) (4060694287641,4060694287669) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (329201225/536870912:ℚ) (4606176772681,4606176772708) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw68,pw116,![pw188,pw189,pw190,pw191]⟩

private def gap20Cap : ℚ := pw116.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw116 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010100 : CornerCheck form profiles criticalQ box_0110101010100 :=
  cornerCheck_leaf box_0110101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt32 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0110101010101 : RayRectangle := box_011010101010.half true true

private def box_01101010101010 : RayRectangle := box_0110101010101.half false false

private def box_011010101010100 : RayRectangle := box_01101010101010.half true false

private def pw192 := cornerPower qLo qHi (432836675/1073741824:ℚ) (2369256742308,2369256742334) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (441225283/1073741824:ℚ) (2442445650592,2442445650618) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (632516541/1073741824:ℚ) (4322462815458,4322462815486) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (640905149/1073741824:ℚ) (4413673677594,4413673677621) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw133,![pw192,pw193,pw194,pw195]⟩

private def pw196 := cornerPower qLo qHi (219761149/536870912:ℚ) (2427521022217,2427521022243) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (308721155/536870912:ℚ) (4160331999605,4160331999632) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (325498371/536870912:ℚ) (4524330032009,4524330032036) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw116,pw116,![pw196,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (442208183/1073741824:ℚ) (2451074951824,2451074951850) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (433819575/1073741824:ℚ) (2377789799598,2377789799624) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (623145033/1073741824:ℚ) (4221398494003,4221398494031) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (648310857/1073741824:ℚ) (4494780052822,4494780052849) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw116,pw133,![pw199,pw200,pw201,pw202]⟩

private def gap21Cap : ℚ := pw133.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw133 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw203 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def pw204 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap22Cap : ℚ := cornerSeparatedError qHi (-1/64:ℚ) (-1/128:ℚ) pw204.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((-1/128:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw204 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010100 : CornerCheck form profiles criticalQ box_011010101010100 :=
  cornerCheck_leaf box_011010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt50 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_011010101010101 : RayRectangle := box_01101010101010.half true true

private def box_0110101010101010 : RayRectangle := box_011010101010101.half false false

private def pw205 := cornerPower qLo qHi (437522429/1073741824:ℚ) (2410037702079,2410037702105) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (627830787/1073741824:ℚ) (4271820347257,4271820347285) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (644608003/1073741824:ℚ) (4454158731001,4454158731028) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw133,pw133,![pw205,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (220104157/536870912:ℚ) (2433529071625,2433529071652) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (215909853/536870912:ℚ) (2360439837879,2360439837905) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (316766755/536870912:ℚ) (4333483034347,4333483034374) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (320961059/536870912:ℚ) (4424779088479,4424779088506) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw133,pw15,![pw208,pw209,pw210,pw211]⟩

private def gap23Cap : ℚ := pw203.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_uniform pw203 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap24Cap : ℚ := pw203.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((0:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_uniform pw203 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101010 : CornerCheck form profiles criticalQ box_0110101010101010 :=
  cornerCheck_leaf box_0110101010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt33 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_0110101010101011 : RayRectangle := box_011010101010101.half false true

private def pw212 := cornerPower qLo qHi (111223517/268435456:ℚ) (2474712716490,2474712716516) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (107029213/268435456:ℚ) (2328439529116,2328439529142) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (157211939/268435456:ℚ) (4282792775177,4282792775205) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (161406243/268435456:ℚ) (4465301599656,4465301599683) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw116,pw15,![pw212,pw213,pw214,pw215]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (1/128:ℚ) (1/64:ℚ) pw204.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw204 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101011 : CornerCheck form profiles criticalQ box_0110101010101011 :=
  cornerCheck_leaf box_0110101010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt54 pt52 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_011010101010101 : CornerCheck form profiles criticalQ box_011010101010101 :=
  cornerCheck_split box_011010101010101 false check_0110101010101010 check_0110101010101011

private theorem check_01101010101010 : CornerCheck form profiles criticalQ box_01101010101010 :=
  cornerCheck_split box_01101010101010 true check_011010101010100 check_011010101010101

private def box_01101010101011 : RayRectangle := box_0110101010101.half false true

private def box_011010101010110 : RayRectangle := box_01101010101011.half true false

private def pw216 := cornerPower qLo qHi (451579691/1073741824:ℚ) (2533913815401,2533913815427) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (426413867/1073741824:ℚ) (2313776401885,2313776401910) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (613773525/1073741824:ℚ) (4121219387746,4121219387774) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (655716565/1073741824:ℚ) (4576430210034,4576430210061) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw68,pw133,![pw216,pw217,pw218,pw219]⟩

private def gap26Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw134.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101010110 : CornerCheck form profiles criticalQ box_011010101010110 :=
  cornerCheck_leaf box_011010101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt49 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_011010101010111 : RayRectangle := box_01101010101011.half true true

private def box_0110101010101110 : RayRectangle := box_011010101010111.half false false

private def pw220 := cornerPower qLo qHi (3/128:ℚ) (26083779124,26083779128) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (446893937/1073741824:ℚ) (2492367360878,2492367360904) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (430116721/1073741824:ℚ) (2345702508719,2345702508744) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (618459279/1073741824:ℚ) (4171197942712,4171197942739) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (652013711/1073741824:ℚ) (4535537319487,4535537319514) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw220,pw133,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (224789911/536870912:ℚ) (2516150880176,2516150880202) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (212206999/536870912:ℚ) (2296600716476,2296600716502) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (312081001/536870912:ℚ) (4232322982807,4232322982835) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (324663913/536870912:ℚ) (4505960290118,4505960290145) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw220,pw15,![pw225,pw226,pw227,pw228]⟩

private def gap27Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (3/128:ℚ) pw134.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((3/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw134 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101110 : CornerCheck form profiles criticalQ box_0110101010101110 :=
  cornerCheck_leaf box_0110101010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_0110101010101111 : RayRectangle := box_011010101010111.half false true

private def pw229 := cornerPower qLo qHi (56783197/134217728:ℚ) (2557842458300,2557842458326) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (52588893/134217728:ℚ) (2264923983270,2264923983295) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (77434531/134217728:ℚ) (4182074342674,4182074342701) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (81628835/134217728:ℚ) (4546754837016,4546754837043) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw68,pw15,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower (2-qHi) (2-qLo) (128/3:ℚ) (47484070798580,47484070800483) (by decide +kernel)

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/128:ℚ) (1/32:ℚ) pw233.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/128:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw233 (B:=(3/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010101111 : CornerCheck form profiles criticalQ box_0110101010101111 :=
  cornerCheck_leaf box_0110101010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_011010101010111 : CornerCheck form profiles criticalQ box_011010101010111 :=
  cornerCheck_split box_011010101010111 false check_0110101010101110 check_0110101010101111

private theorem check_01101010101011 : CornerCheck form profiles criticalQ box_01101010101011 :=
  cornerCheck_split box_01101010101011 true check_011010101010110 check_011010101010111

private theorem check_0110101010101 : CornerCheck form profiles criticalQ box_0110101010101 :=
  cornerCheck_split box_0110101010101 false check_01101010101010 check_01101010101011

private theorem check_011010101010 : CornerCheck form profiles criticalQ box_011010101010 :=
  cornerCheck_split box_011010101010 true check_0110101010100 check_0110101010101

private def box_011010101011 : RayRectangle := box_01101010101.half false true

private def box_0110101010110 : RayRectangle := box_011010101011.half true false

private def pw234 := cornerPower qLo qHi (233818411/536870912:ℚ) (2678197086681,2678197086708) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (208652587/536870912:ℚ) (2235930613026,2235930613051) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (294663893/536870912:ℚ) (3864107422487,3864107422515) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (336606933/536870912:ℚ) (4771488672531,4771488672558) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw58,pw116,![pw234,pw235,pw236,pw237]⟩

private def gap29Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw117.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010110 : CornerCheck form profiles criticalQ box_0110101010110 :=
  cornerCheck_leaf box_0110101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt49 pt47 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0110101010111 : RayRectangle := box_011010101011.half true true

private def box_01101010101110 : RayRectangle := box_0110101010111.half false false

private def box_011010101011100 : RayRectangle := box_01101010101110.half true false

private def pw238 := cornerPower qLo qHi (3/64:ℚ) (78251337374,78251337380) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (229132657/536870912:ℚ) (2593629856505,2593629856532) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (212355441/536870912:ℚ) (2299147490536,2299147490562) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (299349647/536870912:ℚ) (3961950834064,3961950834092) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (332904079/536870912:ℚ) (4688563820361,4688563820388) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw238,pw116,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (460951199/1073741824:ℚ) (2617764487116,2617764487143) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (419008159/1073741824:ℚ) (2250410065353,2250410065378) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (604402017/1073741824:ℚ) (4021931081811,4021931081839) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (663122273/1073741824:ℚ) (4658621591725,4658621591752) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw238,pw133,![pw243,pw244,pw245,pw246]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (3/64:ℚ) pw117.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((3/64:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw117 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011100 : CornerCheck form profiles criticalQ box_011010101011100 :=
  cornerCheck_leaf box_011010101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt56 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_011010101011101 : RayRectangle := box_01101010101110.half true true

private def box_0110101010111010 : RayRectangle := box_011010101011101.half true false

private def pw247 := cornerPower qLo qHi (905845267/2147483648:ℚ) (2545867761092,2545867761119) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (847125011/2147483648:ℚ) (2289302098606,2289302098632) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (1233249773/2147483648:ℚ) (4151605712727,4151605712755) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (1308747245/2147483648:ℚ) (4561583617252,4561583617279) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw68,pw203,![pw247,pw248,pw249,pw250]⟩

private def pw251 := cornerPower qLo qHi (924588283/2147483648:ℚ) (2629862716005,2629862716031) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (832313595/2147483648:ℚ) (2226186147714,2226186147739) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (1214506757/2147483648:ℚ) (4052045774816,4052045774844) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (1323558661/2147483648:ℚ) (4643677041922,4643677041949) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw238,pw203,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def pw256 := cornerPower (2-qHi) (2-qLo) (256:ℚ) (99887212314924,99887212320832) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (-1/128:ℚ) (-1/256:ℚ) pw256.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((-1/128:ℚ):ℝ) ((-1/256:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw256 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010111010 : CornerCheck form profiles criticalQ box_0110101010111010 :=
  cornerCheck_leaf box_0110101010111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt63 pt62 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_0110101010111011 : RayRectangle := box_011010101011101.half true true

private def pw257 := cornerPower qLo qHi (115909271/268435456:ℚ) (2641981520769,2641981520795) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (103326359/268435456:ℚ) (2202059124785,2202059124811) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (152526185/268435456:ℚ) (4082243297602,4082243297630) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (165109097/268435456:ℚ) (4628750221662,4628750221689) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw238,pw15,![pw257,pw258,pw259,pw260]⟩

private def gap32Cap : ℚ := pw255.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((-1/256:ℚ):ℝ) ((0:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_uniform pw255 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010111011 : CornerCheck form profiles criticalQ box_0110101010111011 :=
  cornerCheck_leaf box_0110101010111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt59 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_011010101011101 : CornerCheck form profiles criticalQ box_011010101011101 :=
  cornerCheck_split box_011010101011101 true check_0110101010111010 check_0110101010111011

private theorem check_01101010101110 : CornerCheck form profiles criticalQ box_01101010101110 :=
  cornerCheck_split box_01101010101110 true check_011010101011100 check_011010101011101

private def box_01101010101111 : RayRectangle := box_0110101010111.half false true

private def box_011010101011110 : RayRectangle := box_01101010101111.half true false

private def pw261 := cornerPower qLo qHi (470322707/1073741824:ℚ) (2702618377116,2702618377142) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (411602451/1073741824:ℚ) (2187695512571,2187695512597) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (595030509/1073741824:ℚ) (3923539283327,3923539283355) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (670527981/1073741824:ℚ) (4741351680942,4741351680968) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw58,pw133,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (3/64:ℚ) (1/16:ℚ) pw265.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((3/64:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw265 (B:=(3/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101011110 : CornerCheck form profiles criticalQ box_011010101011110 :=
  cornerCheck_leaf box_011010101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt62 pt60 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_011010101011111 : RayRectangle := box_01101010101111.half true true

private def pw266 := cornerPower qLo qHi (29563037/67108864:ℚ) (2727121385106,2727121385133) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (25368733/67108864:ℚ) (2139849767894,2139849767920) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (37545827/67108864:ℚ) (3983305272313,3983305272341) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (41740131/67108864:ℚ) (4711285222058,4711285222085) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw58,pw15,![pw266,pw267,pw268,pw269]⟩

private theorem check_011010101011111 : CornerCheck form profiles criticalQ box_011010101011111 :=
  cornerCheck_leaf box_011010101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_01101010101111 : CornerCheck form profiles criticalQ box_01101010101111 :=
  cornerCheck_split box_01101010101111 true check_011010101011110 check_011010101011111

private theorem check_0110101010111 : CornerCheck form profiles criticalQ box_0110101010111 :=
  cornerCheck_split box_0110101010111 false check_01101010101110 check_01101010101111

private theorem check_011010101011 : CornerCheck form profiles criticalQ box_011010101011 :=
  cornerCheck_split box_011010101011 true check_0110101010110 check_0110101010111

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_split box_01101010101 false check_011010101010 check_011010101011

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def box_01101010110 : RayRectangle := box_0110101011.half true false

private def pw270 := cornerPower qLo qHi (124937771/268435456:ℚ) (2975506113743,2975506113770) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (99771947/268435456:ℚ) (2083211190597,2083211190622) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (135109077/268435456:ℚ) (3368487565273,3368487565300) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (177052117/268435456:ℚ) (5170539395616,5170539395642) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw30,pw68,![pw270,pw271,pw272,pw273]⟩

private theorem check_01101010110 : CornerCheck form profiles criticalQ box_01101010110 :=
  cornerCheck_leaf box_01101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt46 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010111 : RayRectangle := box_0110101011.half true true

private def box_011010101110 : RayRectangle := box_01101010111.half false false

private def box_0110101011100 : RayRectangle := box_011010101110.half true false

private def pw274 := cornerPower qLo qHi (3/32:ℚ) (234754012125,234754012134) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (120252017/268435456:ℚ) (2800581889191,2800581889218) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (103474801/268435456:ℚ) (2207075338703,2207075338729) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (139794831/268435456:ℚ) (3555517598233,3555517598260) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (173349263/268435456:ℚ) (5000198938249,5000198938275) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw274,pw68,![pw275,pw276,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (243189919/536870912:ℚ) (2850315087272,2850315087299) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (201246879/536870912:ℚ) (2111460387832,2111460387857) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (285292385/536870912:ℚ) (3671144512613,3671144512641) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (344012641/536870912:ℚ) (4938941974655,4938941974681) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw274,pw116,![pw279,pw280,pw281,pw282]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (3/32:ℚ) pw69.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((3/32:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw69 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011100 : CornerCheck form profiles criticalQ box_0110101011100 :=
  cornerCheck_leaf box_0110101011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt60 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_0110101011101 : RayRectangle := box_011010101110.half true true

private def pw283 := cornerPower qLo qHi (61468951/134217728:ℚ) (2900370634239,2900370634266) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (48886039/134217728:ℚ) (2017417439607,2017417439631) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (72748777/134217728:ℚ) (3788131434128,3788131434155) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (85331689/134217728:ℚ) (4877964142184,4877964142211) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw274,pw15,![pw283,pw284,pw285,pw286]⟩

private theorem check_0110101011101 : CornerCheck form profiles criticalQ box_0110101011101 :=
  cornerCheck_leaf box_0110101011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_011010101110 : CornerCheck form profiles criticalQ box_011010101110 :=
  cornerCheck_split box_011010101110 true check_0110101011100 check_0110101011101

private def box_011010101111 : RayRectangle := box_01101010111.half false true

private def pw287 := cornerPower qLo qHi (15952957/33554432:ℚ) (3077526661796,3077526661823) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (11758653/33554432:ℚ) (1897668087220,1897668087244) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (17601475/33554432:ℚ) (3596600449323,3596600449351) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (21795779/33554432:ℚ) (5046772123437,5046772123463) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw287,pw288,pw289,pw290]⟩

private def pw291 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/32:ℚ) (1/8:ℚ) pw291.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/32:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw291 (B:=(3/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010101111 : CornerCheck form profiles criticalQ box_011010101111 :=
  cornerCheck_leaf box_011010101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt71 pt68 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_01101010111 : CornerCheck form profiles criticalQ box_01101010111 :=
  cornerCheck_split box_01101010111 false check_011010101110 check_011010101111

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_split box_0110101011 true check_01101010110 check_01101010111

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def box_011010110 : RayRectangle := box_01101011.half true false

private def pw292 := cornerPower qLo qHi (70497451/134217728:ℚ) (3604015776789,3604015776817) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (45331627/134217728:ℚ) (1789926030946,1789926030970) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (55331669/134217728:ℚ) (2454986976264,2454986976290) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (97274709/134217728:ℚ) (6003527214465,6003527214489) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw292,pw293,pw294,pw295]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt46 pt43 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half true true

private def pw296 := cornerPower qLo qHi (9147917/16777216:ℚ) (3824058732250,3824058732278) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (4953613/16777216:ℚ) (1446406350476,1446406350497) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (7629299/16777216:ℚ) (2867939239358,2867939239385) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (11823603/16777216:ℚ) (5742925184395,5742925184419) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw296,pw297,pw298,pw299]⟩

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_leaf box_011010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt72 pt73 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 true check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def box_0110110 : RayRectangle := box_011011.half true false

private def pw300 := cornerPower qLo qHi (43277291/67108864:ℚ) (4989226614257,4989226614284) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (18111467/67108864:ℚ) (1254387481113,1254387481133) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (15442965/67108864:ℚ) (974352141959,974352141977) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (57386005/67108864:ℚ) (7803041644215,7803041644231) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw300,pw301,pw302,pw303]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt43 pt40 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half true true

private def pw304 := cornerPower qLo qHi (5745397/8388608:ℚ) (5488832027264,5488832027290) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (1551093/8388608:ℚ) (688874279919,688874279935) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (2643211/8388608:ℚ) (1603427291931,1603427291954) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (6837515/8388608:ℚ) (7232170074960,7232170074979) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw304,pw305,pw306,pw307]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt74 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 true check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def box_01110 : RayRectangle := box_0111.half true false

private def pw308 := cornerPower qLo qHi (29667211/33554432:ℚ) (8227104787529,8227104787543) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (4501387/33554432:ℚ) (414260099173,414260099185) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (37441653/33554432:ℚ) (11897407416510,11897407416527) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw308,pw309,pw309,pw310]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt40 pt37 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half true true

private def pw311 := cornerPower qLo qHi (4044137/4194304:ℚ) (9438514169418,9438514169424) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (150167/4194304:ℚ) (51051542445,51051542450) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (4344471/4194304:ℚ) (10573370947857,10573370947864) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw311,pw312,pw312,pw313]⟩

private theorem check_01111 : CornerCheck form profiles criticalQ box_01111 :=
  cornerCheck_leaf box_01111 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt76 pt77 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_split box_0111 true check_01110 check_01111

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

private def pw314 := cornerPower qLo qHi (2447051/33554432:ℚ) (157662442517,157662442524) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (22718773/33554432:ℚ) (5389677699507,5389677699532) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (44390091/33554432:ℚ) (15582252240823,15582252240872) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw314,pw315,pw316,pw314]⟩

private def pw317 := cornerPower qLo qHi (6924457/33554432:ℚ) (819829408314,819829408331) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (15313065/33554432:ℚ) (2884182032826,2884182032853) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (35018583/33554432:ℚ) (10700374005592,10700374005600) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (9852759/33554432:ℚ) (1433823145628,1433823145650) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw317,pw318,pw319,pw320]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt79 pt9 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw321 := cornerPower qLo qHi (119417/16777216:ℚ) (3945021355,3945021358) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8508025/16777216:ℚ) (3408855590400,3408855590428) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (25046407/16777216:ℚ) (18872261743008,18872261743092) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw321,pw322,pw323,pw321]⟩

private def pw324 := cornerPower qLo qHi (4805171/16777216:ℚ) (1378312994249,1378312994270) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (20360653/16777216:ℚ) (13590976472715,13590976472746) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (3583437/16777216:ℚ) (865783383438,865783383456) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw324,pw324,pw325,pw326]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt81 pt80 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw327 := cornerPower qLo qHi (19640173/134217728:ℚ) (475431496454,475431496467) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (78360429/134217728:ℚ) (4261608357675,4261608357702) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (122966163/134217728:ℚ) (8704282380193,8704282380204) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (47468691/134217728:ℚ) (1925501065109,1925501065133) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw3,pw58,![pw327,pw328,pw329,pw330]⟩

private def pw331 := cornerPower qLo qHi (38383189/134217728:ℚ) (1375008218962,1375008218983) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (63549013/134217728:ℚ) (3057461345594,3057461345621) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (104223147/134217728:ℚ) (6697283510012,6697283510033) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (62280107/134217728:ℚ) (2961266952020,2961266952047) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw331,pw332,pw333,pw334]⟩

private theorem check_10010000 : CornerCheck form profiles criticalQ box_10010000 :=
  cornerCheck_leaf box_10010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt83 pt17 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw335 := cornerPower qLo qHi (11163029/67108864:ℚ) (582529125853,582529125867) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (36328853/67108864:ℚ) (3780617984692,3780617984720) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (64334443/67108864:ℚ) (9352712522496,9352712522503) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (22391403/67108864:ℚ) (1755701277961,1755701277984) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (20534537/67108864:ℚ) (1530600161462,1530600161484) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (28923145/67108864:ℚ) (2634157430144,2634157430170) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (54962935/67108864:ℚ) (7287321782125,7287321782143) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (29797111/67108864:ℚ) (2761424303738,2761424303765) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw339,pw340,pw341,pw342]⟩

private theorem check_10010001 : CornerCheck form profiles criticalQ box_10010001 :=
  cornerCheck_leaf box_10010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw343 := cornerPower qLo qHi (11610211/33554432:ℚ) (1859838715319,1859838715344) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (30332829/33554432:ℚ) (8521578299149,8521578299161) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (13555613/33554432:ℚ) (2377442674338,2377442674364) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw343,pw343,pw344,pw345]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt80 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def box_1001010000 : RayRectangle := box_100101000.half true false

private def box_10010100000 : RayRectangle := box_1001010000.half false false

private def pw346 := cornerPower qLo qHi (74080493/268435456:ℚ) (1299542190961,1299542190982) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (132800749/268435456:ℚ) (3277729312274,3277729312302) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (202743571/268435456:ℚ) (6409210028266,6409210028288) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (127246099/268435456:ℚ) (3063108959165,3063108959192) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw13,pw68,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (20191529/67108864:ℚ) (1490275740744,1490275740766) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (32774441/67108864:ℚ) (3211359971327,3211359971354) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (46917335/67108864:ℚ) (5670522060154,5670522060179) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (34334423/67108864:ℚ) (3456976696022,3456976696050) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw350,pw15,![pw351,pw352,pw353,pw354]⟩

private def pw355 := cornerPower qLo qHi (83452001/268435456:ℚ) (1569585853147,1569585853170) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (125395041/268435456:ℚ) (2992785297095,2992785297122) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (193372063/268435456:ℚ) (5946045072981,5946045073005) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (134651807/268435456:ℚ) (3350436127238,3350436127266) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw350,pw68,![pw355,pw356,pw357,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap36Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-3/16:ℚ) pw359.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-3/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw359 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100000 : CornerCheck form profiles criticalQ box_10010100000 :=
  cornerCheck_leaf box_10010100000 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt88 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010100001 : RayRectangle := box_1001010000.half false true

private def pw360 := cornerPower qLo qHi (92823509/268435456:ℚ) (1857992633907,1857992633931) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (117989333/268435456:ℚ) (2717521145244,2717521145271) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (184000555/268435456:ℚ) (5495829726991,5495829727016) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (142057515/268435456:ℚ) (3647160993638,3647160993666) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw30,pw68,![pw360,pw361,pw362,pw363]⟩

private def gap37Cap : ℚ := cornerSeparatedError qHi (-3/16:ℚ) (-1/8:ℚ) pw59.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((-3/16:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010100001 : CornerCheck form profiles criticalQ box_10010100001 :=
  cornerCheck_leaf box_10010100001 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt90 pt22 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1001010000 : CornerCheck form profiles criticalQ box_1001010000 :=
  cornerCheck_split box_1001010000 false check_10010100000 check_10010100001

private def box_1001010001 : RayRectangle := box_100101000.half true true

private def box_10010100010 : RayRectangle := box_1001010001.half false false

private def pw364 := cornerPower qLo qHi (43068943/134217728:ℚ) (1650403459003,1650403459026) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (59846159/134217728:ℚ) (2779950074400,2779950074427) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (99537393/134217728:ℚ) (6226362889129,6226362889151) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (65982961/134217728:ℚ) (3245131526590,3245131526618) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw350,pw58,![pw364,pw365,pw366,pw367]⟩

private theorem check_10010100010 : CornerCheck form profiles criticalQ box_10010100010 :=
  cornerCheck_leaf box_10010100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt84 pt90 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_10010100011 : RayRectangle := box_1001010001.half false true

private def pw368 := cornerPower qLo qHi (47754697/134217728:ℚ) (1943921278909,1943921278934) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (56143305/134217728:ℚ) (2512307642442,2512307642469) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (94851639/134217728:ℚ) (5768236523795,5768236523819) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (69685815/134217728:ℚ) (3538472773989,3538472774016) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw368,pw369,pw370,pw371]⟩

private theorem check_10010100011 : CornerCheck form profiles criticalQ box_10010100011 :=
  cornerCheck_leaf box_10010100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt92 pt91 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1001010001 : CornerCheck form profiles criticalQ box_1001010001 :=
  cornerCheck_split box_1001010001 false check_10010100010 check_10010100011

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_split box_100101000 true check_1001010000 check_1001010001

private def box_100101001 : RayRectangle := box_10010100.half true true

private def box_1001010010 : RayRectangle := box_100101001.half false false

private def pw372 := cornerPower qLo qHi (11438707/33554432:ℚ) (1816483223361,1816483223385) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (13535859/33554432:ℚ) (2371953844700,2371953844726) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (26310029/33554432:ℚ) (6801155205521,6801155205542) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (15824269/33554432:ℚ) (3038272053004,3038272053032) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw350,pw30,![pw372,pw373,pw374,pw375]⟩

private theorem check_1001010010 : CornerCheck form profiles criticalQ box_1001010010 :=
  cornerCheck_leaf box_1001010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt92 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1001010011 : RayRectangle := box_100101001.half false true

private def pw376 := cornerPower qLo qHi (25220291/67108864:ℚ) (2120038339233,2120038339259) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (50277181/67108864:ℚ) (6327490303603,6327490303626) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (33499965/67108864:ℚ) (3324761474382,3324761474410) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw376,pw376,pw377,pw378]⟩

private theorem check_1001010011 : CornerCheck form profiles criticalQ box_1001010011 :=
  cornerCheck_leaf box_1001010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt94 pt93 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_split box_100101001 false check_1001010010 check_1001010011

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def box_10010101000 : RayRectangle := box_1001010100.half true false

private def pw379 := cornerPower qLo qHi (102195017/268435456:ℚ) (2163966965101,2163966965126) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (110583625/268435456:ℚ) (2452184757374,2452184757401) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (174629047/268435456:ℚ) (5058833915227,5058833915253) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (149463223/268435456:ℚ) (3953076896696,3953076896724) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw58,pw68,![pw379,pw380,pw381,pw382]⟩

private theorem check_10010101000 : CornerCheck form profiles criticalQ box_10010101000 :=
  cornerCheck_leaf box_10010101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt91 pt26 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010101001 : RayRectangle := box_1001010100.half true true

private def pw383 := cornerPower qLo qHi (52440451/134217728:ℚ) (2254799414010,2254799414036) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (90165885/134217728:ℚ) (5323163186496,5323163186522) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (73388669/134217728:ℚ) (3841078208994,3841078209021) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw383,pw383,pw384,pw385]⟩

private theorem check_10010101001 : CornerCheck form profiles criticalQ box_10010101001 :=
  cornerCheck_leaf box_10010101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt91 pt93 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_split box_1001010100 true check_10010101000 check_10010101001

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def box_100101010100 : RayRectangle := box_10010101010.half false false

private def pw386 := cornerPower qLo qHi (106880771/268435456:ℚ) (2323323156349,2323323156375) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (169943293/268435456:ℚ) (4845383141029,4845383141056) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (153166077/268435456:ℚ) (4109420979588,4109420979615) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw386,pw386,pw387,pw388]⟩

private theorem check_100101010100 : CornerCheck form profiles criticalQ box_100101010100 :=
  cornerCheck_leaf box_100101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt96 pt30 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_100101010101 : RayRectangle := box_10010101010.half false true

private def box_1001010101010 : RayRectangle := box_100101010101.half true false

private def box_10010101010100 : RayRectangle := box_1001010101010.half false false

private def pw389 := cornerPower qLo qHi (211075657/536870912:ℚ) (2277224879806,2277224879831) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (219464265/536870912:ℚ) (2422325296694,2422325296720) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (334183863/536870912:ℚ) (4717163697317,4717163697344) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (309018039/536870912:ℚ) (4166674923525,4166674923553) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw68,pw116,![pw389,pw390,pw391,pw392]⟩

private def pw393 := cornerPower qLo qHi (106537763/268435456:ℚ) (2311516545162,2311516545188) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (110732067/268435456:ℚ) (2457404013375,2457404013401) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (161897693/268435456:ℚ) (4486869865361,4486869865388) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (157703389/268435456:ℚ) (4304031898844,4304031898871) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw116,pw15,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (215761411/536870912:ℚ) (2357868205325,2357868205351) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (329498109/536870912:ℚ) (4612762435124,4612762435151) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (312720893/536870912:ℚ) (4246085486267,4246085486294) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw116,pw116,![pw397,pw397,pw398,pw399]⟩

private theorem check_10010101010100 : CornerCheck form profiles criticalQ box_10010101010100 :=
  cornerCheck_leaf box_10010101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt99 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_10010101010101 : RayRectangle := box_1001010101010.half false true

private def pw400 := cornerPower qLo qHi (220447165/536870912:ℚ) (2439542600466,2439542600493) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (212058557/536870912:ℚ) (2294054984318,2294054984343) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (324812355/536870912:ℚ) (4509226072182,4509226072210) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (316423747/536870912:ℚ) (4326047996944,4326047996971) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw116,![pw400,pw401,pw402,pw403]⟩

private theorem check_10010101010101 : CornerCheck form profiles criticalQ box_10010101010101 :=
  cornerCheck_leaf box_10010101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt101 pt33 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1001010101010 : CornerCheck form profiles criticalQ box_1001010101010 :=
  cornerCheck_split box_1001010101010 false check_10010101010100 check_10010101010101

private def box_1001010101011 : RayRectangle := box_100101010101.half true true

private def pw404 := cornerPower qLo qHi (111566525/268435456:ℚ) (2486819890836,2486819890863) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (103177917/268435456:ℚ) (2197047124604,2197047124629) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (165257539/268435456:ℚ) (4635347771865,4635347771891) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (156868931/268435456:ℚ) (4267991897665,4267991897693) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw15,pw68,![pw404,pw405,pw406,pw407]⟩

private theorem check_1001010101011 : CornerCheck form profiles criticalQ box_1001010101011 :=
  cornerCheck_leaf box_1001010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt98 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_100101010101 : CornerCheck form profiles criticalQ box_100101010101 :=
  cornerCheck_split box_100101010101 true check_1001010101010 check_1001010101011

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_split box_10010101010 false check_100101010100 check_100101010101

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def box_100101010110 : RayRectangle := box_10010101011.half false false

private def pw408 := cornerPower qLo qHi (1711979/4194304:ℚ) (2416538178797,2416538178823) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (1580907/4194304:ℚ) (2129935552277,2129935552302) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (2744469/4194304:ℚ) (5105607337946,5105607337972) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (2351253/4194304:ℚ) (3995792863388,3995792863415) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw68,pw58,![pw408,pw409,pw410,pw411]⟩

private theorem check_100101010110 : CornerCheck form profiles criticalQ box_100101010110 :=
  cornerCheck_leaf box_100101010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt98 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_100101010111 : RayRectangle := box_10010101011.half false true

private def pw412 := cornerPower qLo qHi (57126205/134217728:ℚ) (2582375035791,2582375035818) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (48737597/134217728:ℚ) (2007716793267,2007716793292) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (85480131/134217728:ℚ) (4891420418876,4891420418902) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (77091523/134217728:ℚ) (4152750766149,4152750766177) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw15,pw58,![pw412,pw413,pw414,pw415]⟩

private theorem check_100101010111 : CornerCheck form profiles criticalQ box_100101010111 :=
  cornerCheck_leaf box_100101010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt104 pt103 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_split box_10010101011 false check_100101010110 check_100101010111

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def box_10010101100 : RayRectangle := box_1001010110.half true false

private def pw416 := cornerPower qLo qHi (98195279/268435456:ℚ) (2031275285833,2031275285858) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (106583887/268435456:ℚ) (2313102878217,2313102878242) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (195406001/268435456:ℚ) (6045476402705,6045476402728) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (136685745/268435456:ℚ) (3431002973836,3431002973863) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw30,pw274,![pw416,pw417,pw418,pw419]⟩

private def pw420 := cornerPower qLo qHi (107566787/268435456:ℚ) (2347002905278,2347002905304) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (99178179/268435456:ℚ) (2063595509012,2063595509037) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (186034493/268435456:ℚ) (5592428264228,5592428264253) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (144091453/268435456:ℚ) (3730272036975,3730272037002) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw58,pw274,![pw420,pw421,pw422,pw423]⟩

private theorem check_10010101100 : CornerCheck form profiles criticalQ box_10010101100 :=
  cornerCheck_leaf box_10010101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt93 pt106 pt97 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10010101101 : RayRectangle := box_1001010110.half true true

private def pw424 := cornerPower qLo qHi (861349/2097152:ℚ) (2440563123127,2440563123153) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (730277/2097152:ℚ) (1878718259961,1878718259985) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (1497947/2097152:ℚ) (5866565765370,5866565765394) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (1104731/2097152:ℚ) (3620667557300,3620667557328) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw424,pw425,pw426,pw427]⟩

private theorem check_10010101101 : CornerCheck form profiles criticalQ box_10010101101 :=
  cornerCheck_leaf box_10010101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt95 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_split box_1001010110 true check_10010101100 check_10010101101

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def box_10010101110 : RayRectangle := box_1001010111.half false false

private def pw428 := cornerPower qLo qHi (57469213/134217728:ℚ) (2606993931974,2606993932001) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (44886301/134217728:ℚ) (1762136611282,1762136611305) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (93525731/134217728:ℚ) (5640960126261,5640960126285) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (72554211/134217728:ℚ) (3772086227894,3772086227922) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw68,pw30,![pw428,pw429,pw430,pw431]⟩

private theorem check_10010101110 : CornerCheck form profiles criticalQ box_10010101110 :=
  cornerCheck_leaf box_10010101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt108 pt104 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_10010101111 : RayRectangle := box_1001010111.half false true

private def box_100101011110 : RayRectangle := box_10010101111.half true false

private def pw432 := cornerPower qLo qHi (112252541/268435456:ℚ) (2511099593072,2511099593098) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (95475325/268435456:ℚ) (1942822359998,1942822360022) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (181348739/268435456:ℚ) (5370821583593,5370821583619) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (147794307/268435456:ℚ) (3883344994203,3883344994231) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw68,pw274,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (116938295/268435456:ℚ) (2679253370620,2679253370646) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (91772471/268435456:ℚ) (1824758797234,1824758797258) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (176662985/268435456:ℚ) (5152539444967,5152539444993) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (151497161/268435456:ℚ) (4038678032944,4038678032971) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw15,pw274,![pw436,pw437,pw438,pw439]⟩

private theorem check_100101011110 : CornerCheck form profiles criticalQ box_100101011110 :=
  cornerCheck_leaf box_100101011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt110 pt105 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_100101011111 : RayRectangle := box_10010101111.half true true

private def pw440 := cornerPower qLo qHi (29906045/67108864:ℚ) (2777442194300,2777442194327) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (21517437/67108864:ℚ) (1648334729123,1648334729146) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (45591427/67108864:ℚ) (5418636574561,5418636574587) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (37202819/67108864:ℚ) (3925782251790,3925782251817) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw440,pw441,pw442,pw443]⟩

private theorem check_100101011111 : CornerCheck form profiles criticalQ box_100101011111 :=
  cornerCheck_leaf box_100101011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt109 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10010101111 : CornerCheck form profiles criticalQ box_10010101111 :=
  cornerCheck_split box_10010101111 true check_100101011110 check_100101011111

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_split box_1001010111 false check_10010101110 check_10010101111

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def box_100101100 : RayRectangle := box_10010110.half true false

private def pw444 := cornerPower qLo qHi (43754959/134217728:ℚ) (1692262888014,1692262888037) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (52143567/134217728:ℚ) (2234600547645,2234600547671) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (115628593/134217728:ℚ) (7895546043815,7895546043831) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (56908337/134217728:ℚ) (2566782691645,2566782691672) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw13,pw350,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (53126467/134217728:ℚ) (2301729383219,2301729383244) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (44737859/134217728:ℚ) (1752909174548,1752909174572) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (106257085/134217728:ℚ) (6905615723645,6905615723665) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (64314045/134217728:ℚ) (3116004309494,3116004309521) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw30,pw350,![pw448,pw449,pw450,pw451]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw59.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw59 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101100 : CornerCheck form profiles criticalQ box_100101100 :=
  cornerCheck_leaf box_100101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt113 pt95 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_100101101 : RayRectangle := box_10010110.half true true

private def pw452 := cornerPower qLo qHi (218017/524288:ℚ) (2488875601077,2488875601103) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (152481/524288:ℚ) (1412208196703,1412208196725) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (437343/524288:ℚ) (7502185327871,7502185327889) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (240735/524288:ℚ) (2912286155889,2912286155916) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw452,pw453,pw454,pw455]⟩

private def gap39Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw359.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw359 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101101 : CornerCheck form profiles criticalQ box_100101101 :=
  cornerCheck_leaf box_100101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt87 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_split box_10010110 true check_100101100 check_100101101

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def box_1001011100 : RayRectangle := box_100101110.half true false

private def pw456 := cornerPower qLo qHi (57812221/134217728:ℚ) (2631698932646,2631698932673) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (41035005/134217728:ℚ) (1528588199227,1528588199250) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (101571331/134217728:ℚ) (6429217777528,6429217777550) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (68016899/134217728:ℚ) (3405101619676,3405101619704) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw58,pw350,![pw456,pw457,pw458,pw459]⟩

private theorem check_1001011100 : CornerCheck form profiles criticalQ box_1001011100 :=
  cornerCheck_leaf box_1001011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt114 pt108 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1001011101 : RayRectangle := box_100101110.half true true

private def pw460 := cornerPower qLo qHi (30249053/67108864:ℚ) (2828101758231,2828101758258) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (17666141/67108864:ℚ) (1205855301611,1205855301631) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (53637027/67108864:ℚ) (7010662718798,7010662718818) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (32665507/67108864:ℚ) (3194458926768,3194458926796) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw460,pw461,pw462,pw463]⟩

private theorem check_1001011101 : CornerCheck form profiles criticalQ box_1001011101 :=
  cornerCheck_leaf box_1001011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_split box_100101110 true check_1001011100 check_1001011101

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw464 := cornerPower qLo qHi (62497975/134217728:ℚ) (2977702513967,2977702513994) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (37332151/134217728:ℚ) (1315811724239,1315811724260) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (96885577/134217728:ℚ) (5965507069681,5965507069704) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (71719753/134217728:ℚ) (3703556856948,3703556856975) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw15,pw350,![pw464,pw465,pw466,pw467]⟩

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt116 pt112 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def pw468 := cornerPower qLo qHi (16295965/33554432:ℚ) (3183062133303,3183062133330) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (7907357/33554432:ℚ) (1011788281962,1011788281981) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (25647075/33554432:ℚ) (6531542809953,6531542809974) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (17258467/33554432:ℚ) (3486147535663,3486147535690) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw468,pw469,pw470,pw471]⟩

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_leaf box_1001011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt117 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 true check_1001011110 check_1001011111

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_split box_10010111 false check_100101110 check_100101111

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 false check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 true check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw472 := cornerPower qLo qHi (446753/1048576:ℚ) (2586544675316,2586544675342) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (184609/1048576:ℚ) (637365018229,637365018243) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (1126111/1048576:ℚ) (11197064471743,11197064471755) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (339679/1048576:ℚ) (1675372495179,1675372495202) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw472,pw473,pw474,pw475]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt82 pt87 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw476 := cornerPower qLo qHi (16638973/33554432:ℚ) (3289905129456,3289905129483) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (4056061/33554432:ℚ) (351209641858,351209641868) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (33692675/33554432:ℚ) (10065378502250,10065378502254) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (12721155/33554432:ℚ) (2149694721534,2149694721559) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw476,pw477,pw478,pw479]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt120 pt115 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def pw480 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (30592061/67108864:ℚ) (2879098477248,2879098477275) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (13814845/67108864:ℚ) (816635124869,816635124886) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (61682627/67108864:ℚ) (8749100140847,8749100140858) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (28128195/67108864:ℚ) (2520332818049,2520332818075) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw30,pw480,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (16467469/33554432:ℚ) (3236320902099,3236320902126) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (5981709/33554432:ℚ) (650103609233,650103609248) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (29669875/33554432:ℚ) (8228275728296,8228275728310) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (14989811/33554432:ℚ) (2788280450344,2788280450371) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw58,pw480,![pw485,pw486,pw487,pw488]⟩

private def gap40Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw31.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_leaf box_100111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt122 pt117 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_100111101 : RayRectangle := box_10011110.half false true

private def pw489 := cornerPower qLo qHi (35277815/67108864:ℚ) (3608731011502,3608731011530) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (10111991/67108864:ℚ) (498024639632,498024639645) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (56996873/67108864:ℚ) (7719344456365,7719344456382) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (31831049/67108864:ℚ) (3066089185567,3066089185594) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw15,pw480,![pw489,pw490,pw491,pw492]⟩

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_leaf box_100111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt123 pt119 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def pw493 := cornerPower qLo qHi (9490925/16777216:ℚ) (4053799650945,4053799650973) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1102317/16777216:ℚ) (133634660695,133634660702) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (15674899/16777216:ℚ) (8978826968815,8978826968824) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (7286291/16777216:ℚ) (2666277632509,2666277632535) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw493,pw494,pw495,pw496]⟩

private def pw497 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap41Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw497.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw497 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_leaf box_10011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt121 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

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

private def pw498 := cornerPower qLo qHi (1402651/8388608:ℚ) (587348402623,587348402638) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (15374565/8388608:ℚ) (26123065420523,26123065420695) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw498,pw498,pw499,pw498]⟩

private def pw500 := cornerPower qLo qHi (468191/1048576:ℚ) (2786010959905,2786010959932) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (56097/1048576:ℚ) (96486409911,96486409917) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (1628961/1048576:ℚ) (20101126740406,20101126740503) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw500,pw501,pw502,pw501]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt126 pt82 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw503 := cornerPower qLo qHi (9833933/16777216:ℚ) (4288449970399,4288449970426) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (2748979/16777216:ℚ) (568767963942,568767963956) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (23720499/16777216:ℚ) (17313488428170,17313488428237) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw503,pw504,pw505,pw504]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt127 pt120 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def pw506 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (16981981/33554432:ℚ) (3398044393878,3398044393906) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (204765/33554432:ℚ) (3091076752,3091076755) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (41738275/33554432:ℚ) (14132859577113,14132859577149) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (8183843/33554432:ℚ) (1068431551397,1068431551416) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw13,pw506,![pw507,pw508,pw509,pw510]⟩

private def pw511 := cornerPower qLo qHi (21667735/33554432:ℚ) (4999861408750,4999861408776) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (3498089/33554432:ℚ) (277776273874,277776273884) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (37052521/33554432:ℚ) (11702023332586,11702023332601) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (11886697/33554432:ℚ) (1930524476369,1930524476394) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw15,pw506,![pw511,pw512,pw513,pw514]⟩

private def gap42Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_leaf box_101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt129 pt125 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw515 := cornerPower qLo qHi (9662429/16777216:ℚ) (4170515709611,4170515709638) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (823331/16777216:ℚ) (84149896920,84149896925) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (19697699/16777216:ℚ) (12896293656071,12896293656096) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (5017635/16777216:ℚ) (1476147116597,1476147116619) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw30,pw506,![pw515,pw516,pw517,pw518]⟩

private def pw519 := cornerPower qLo qHi (22010743/33554432:ℚ) (5125890124582,5125890124609) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (7349385/33554432:ℚ) (900987955631,900987955648) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (45098121/33554432:ℚ) (15978012106137,15978012106190) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw519,pw520,pw521,pw520]⟩

private def pw522 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap43Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw522.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw522 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt128 pt131 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half false false

private def pw523 := cornerPower qLo qHi (40992593/67108864:ℚ) (4578254705768,4578254705795) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (5144751/67108864:ℚ) (170650756149,170650756157) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (76447919/67108864:ℚ) (12293805571623,12293805571644) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (21921967/67108864:ℚ) (1697720286764,1697720286787) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw58,pw506,![pw523,pw524,pw525,pw526]⟩

private def pw527 := cornerPower qLo qHi (46364363/67108864:ℚ) (5564959554334,5564959554359) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (16550197/67108864:ℚ) (1087375886874,1087375886893) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (87853365/67108864:ℚ) (15325214335105,15325214335152) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw58,pw0,![pw527,pw528,pw529,pw528]⟩

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_leaf box_10111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt132 pt133 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_10111111 : RayRectangle := box_1011111.half false true

private def box_101111110 : RayRectangle := box_10111111.half true false

private def pw530 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (21839239/33554432:ℚ) (5062731030624,5062731030650) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (5423737/33554432:ℚ) (556646415556,556646415570) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (41075321/33554432:ℚ) (13778722684826,13778722684858) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (9618041/33554432:ℚ) (1380063502071,1380063502092) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw58,pw530,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (46021355/67108864:ℚ) (5499847823105,5499847823130) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (12698901/67108864:ℚ) (714579115228,714579115244) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (79807765/67108864:ℚ) (13161112968371,13161112968399) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (21087509/67108864:ℚ) (1596440739259,1596440739281) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw15,pw530,![pw535,pw536,pw537,pw538]⟩

private def gap44Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw522.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw522 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111110 : CornerCheck form profiles criticalQ box_101111110 :=
  cornerCheck_leaf box_101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt135 pt130 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_101111111 : RayRectangle := box_10111111.half true true

private def pw539 := cornerPower qLo qHi (6088405/8388608:ℚ) (6017205291586,6017205291610) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (2300203/8388608:ℚ) (1286387917197,1286387917218) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (10688811/8388608:ℚ) (14682521902680,14682521902721) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw539,pw540,pw541,pw540]⟩

private def pw542 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap45Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw542.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw542 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111111 : CornerCheck form profiles criticalQ box_101111111 :=
  cornerCheck_leaf box_101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt134 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_split box_10111111 true check_101111110 check_101111111

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 false check_10111110 check_10111111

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

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def box_11000000000000 : RayRectangle := box_1100000000000.half false false

private def box_110000000000000 : RayRectangle := box_11000000000000.half true false

private def box_1100000000000000 : RayRectangle := box_110000000000000.half false false

private def pw543 := cornerPower qLo qHi (438208445/1073741824:ℚ) (2416029757606,2416029757633) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (429819837/1073741824:ℚ) (2343136815675,2343136815701) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (643921987/1073741824:ℚ) (4446647899666,4446647899693) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (635533379/1073741824:ℚ) (4355184479811,4355184479838) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw15,pw133,![pw543,pw544,pw545,pw546]⟩

private def pw547 := cornerPower qLo qHi (442894199/1073741824:ℚ) (2457104434095,2457104434121) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (426116983/1073741824:ℚ) (2311223657104,2311223657130) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (639236233/1073741824:ℚ) (4395471266573,4395471266601) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw133,pw133,![pw547,pw548,pw549,pw549]⟩

private theorem check_1100000000000000 : CornerCheck form profiles criticalQ box_1100000000000000 :=
  cornerCheck_leaf box_1100000000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt138 pt54 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1100000000000001 : RayRectangle := box_110000000000000.half false true

private def pw550 := cornerPower qLo qHi (447579953/1073741824:ℚ) (2498434105779,2498434105806) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (422414129/1073741824:ℚ) (2279472308805,2279472308831) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (634550479/1073741824:ℚ) (4344513606097,4344513606125) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (642939087/1073741824:ℚ) (4435894795859,4435894795886) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw116,pw133,![pw550,pw551,pw552,pw553]⟩

private theorem check_1100000000000001 : CornerCheck form profiles criticalQ box_1100000000000001 :=
  cornerCheck_leaf box_1100000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt139 pt55 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000000000000 : CornerCheck form profiles criticalQ box_110000000000000 :=
  cornerCheck_split box_110000000000000 false check_1100000000000000 check_1100000000000001

private def box_110000000000001 : RayRectangle := box_11000000000000.half true true

private def pw554 := cornerPower qLo qHi (225132919/536870912:ℚ) (2522238911049,2522238911076) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (208355703/536870912:ℚ) (2230890276623,2230890276649) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (320126601/536870912:ℚ) (4406559765507,4406559765535) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw116,pw116,![pw554,pw555,pw556,pw556]⟩

private theorem check_110000000000001 : CornerCheck form profiles criticalQ box_110000000000001 :=
  cornerCheck_leaf box_110000000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt102 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000000000 : CornerCheck form profiles criticalQ box_11000000000000 :=
  cornerCheck_split box_11000000000000 true check_110000000000000 check_110000000000001

private def box_11000000000001 : RayRectangle := box_1100000000000.half false true

private def box_110000000000010 : RayRectangle := box_11000000000001.half true false

private def box_1100000000000100 : RayRectangle := box_110000000000010.half false false

private def pw557 := cornerPower qLo qHi (452265707/1073741824:ℚ) (2540017661248,2540017661275) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (418711275/1073741824:ℚ) (2247883357982,2247883358008) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (629864725/1073741824:ℚ) (4293775587907,4293775587934) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (646641941/1073741824:ℚ) (4476454740254,4476454740282) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw220,pw133,![pw557,pw558,pw559,pw560]⟩

private theorem check_1100000000000100 : CornerCheck form profiles criticalQ box_1100000000000100 :=
  cornerCheck_leaf box_1100000000000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt140 pt58 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1100000000000101 : RayRectangle := box_110000000000010.half false true

private def pw561 := cornerPower qLo qHi (456951461/1073741824:ℚ) (2581854005436,2581854005462) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (415008421/1073741824:ℚ) (2216457399171,2216457399196) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (625178971/1073741824:ℚ) (4243257888707,4243257888734) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (650344795/1073741824:ℚ) (4517150775006,4517150775033) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw68,pw133,![pw561,pw562,pw563,pw564]⟩

private theorem check_1100000000000101 : CornerCheck form profiles criticalQ box_1100000000000101 :=
  cornerCheck_leaf box_1100000000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt142 pt59 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110000000000010 : CornerCheck form profiles criticalQ box_110000000000010 :=
  cornerCheck_split box_110000000000010 false check_1100000000000100 check_1100000000000101

private def box_110000000000011 : RayRectangle := box_11000000000001.half true true

private def pw565 := cornerPower qLo qHi (229818673/536870912:ℚ) (2605948254211,2605948254238) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (204652849/536870912:ℚ) (2168378841366,2168378841391) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (315440847/536870912:ℚ) (4304768778484,4304768778511) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (323829455/536870912:ℚ) (4487618146090,4487618146117) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw68,pw116,![pw565,pw566,pw567,pw568]⟩

private theorem check_110000000000011 : CornerCheck form profiles criticalQ box_110000000000011 :=
  cornerCheck_leaf box_110000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt141 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000000001 : CornerCheck form profiles criticalQ box_11000000000001 :=
  cornerCheck_split box_11000000000001 true check_110000000000010 check_110000000000011

private theorem check_1100000000000 : CornerCheck form profiles criticalQ box_1100000000000 :=
  cornerCheck_split box_1100000000000 false check_11000000000000 check_11000000000001

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def box_11000000000010 : RayRectangle := box_1100000000001.half false false

private def pw569 := cornerPower qLo qHi (56954701/134217728:ℚ) (2570097943750,2570097943777) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (50663245/134217728:ℚ) (2134890536058,2134890536083) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (81457331/134217728:ℚ) (4531623261611,4531623261638) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (79360179/134217728:ℚ) (4348105525133,4348105525160) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw116,pw68,![pw569,pw570,pw571,pw572]⟩

private theorem check_11000000000010 : CornerCheck form profiles criticalQ box_11000000000010 :=
  cornerCheck_leaf box_11000000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt103 pt141 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_11000000000011 : RayRectangle := box_1100000000001.half false true

private def pw573 := cornerPower qLo qHi (116252279/268435456:ℚ) (2654384054659,2654384054686) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (99475063/268435456:ℚ) (2073394788413,2073394788438) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (160571785/268435456:ℚ) (4428767679465,4428767679492) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw68,pw68,![pw573,pw574,pw575,pw575]⟩

private theorem check_11000000000011 : CornerCheck form profiles criticalQ box_11000000000011 :=
  cornerCheck_leaf box_11000000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt145 pt144 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1100000000001 : CornerCheck form profiles criticalQ box_1100000000001 :=
  cornerCheck_split box_1100000000001 false check_11000000000010 check_11000000000011

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def box_1100000000010 : RayRectangle := box_110000000001.half true false

private def box_11000000000100 : RayRectangle := box_1100000000010.half false false

private def box_110000000001000 : RayRectangle := box_11000000000100.half true false

private def box_1100000000010000 : RayRectangle := box_110000000001000.half true false

private def pw576 := cornerPower qLo qHi (911217037/2147483648:ℚ) (2569837881540,2569837881566) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (835719565/2147483648:ℚ) (2240642325912,2240642325937) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (1244655219/2147483648:ℚ) (4212625120142,4212625120169) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (1303375475/2147483648:ℚ) (4531943884522,4531943884549) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw68,pw203,![pw576,pw577,pw578,pw579]⟩

private def pw580 := cornerPower qLo qHi (929960053/2147483648:ℚ) (2654120876652,2654120876679) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (820908149/2147483648:ℚ) (2178029273452,2178029273477) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (1225912203/2147483648:ℚ) (4112523489282,4112523489310) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (1318186891/2147483648:ℚ) (4613841145899,4613841145926) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw238,pw203,![pw580,pw581,pw582,pw583]⟩

private def gap46Cap : ℚ := pw255.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/256:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_uniform pw255 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000000010000 : CornerCheck form profiles criticalQ box_1100000000010000 :=
  cornerCheck_leaf box_1100000000010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt147 pt65 pt148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1100000000010001 : RayRectangle := box_110000000001000.half true true

private def pw584 := cornerPower qLo qHi (466322969/1073741824:ℚ) (2666280758999,2666280759025) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (407602713/1073741824:ℚ) (2154096873316,2154096873341) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (615807463/1073741824:ℚ) (4142886190032,4142886190059) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (657750503/1073741824:ℚ) (4598949829630,4598949829658) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw238,pw133,![pw584,pw585,pw586,pw587]⟩

private def gap47Cap : ℚ := cornerSeparatedError qHi (1/256:ℚ) (1/128:ℚ) pw256.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((1/256:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw256 (B:=(1/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100000000010001 : CornerCheck form profiles criticalQ box_1100000000010001 :=
  cornerCheck_leaf box_1100000000010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt143 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_110000000001000 : CornerCheck form profiles criticalQ box_110000000001000 :=
  cornerCheck_split box_110000000001000 true check_1100000000010000 check_1100000000010001

private def box_110000000001001 : RayRectangle := box_11000000000100.half true true

private def pw588 := cornerPower qLo qHi (234504427/536870912:ℚ) (2690662004963,2690662004990) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (200949995/536870912:ℚ) (2106525558895,2106525558920) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (310755093/536870912:ℚ) (4203858484667,4203858484694) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (327532309/536870912:ℚ) (4569220535781,4569220535808) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw238,pw116,![pw588,pw589,pw590,pw591]⟩

private theorem check_110000000001001 : CornerCheck form profiles criticalQ box_110000000001001 :=
  cornerCheck_leaf box_110000000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000000100 : CornerCheck form profiles criticalQ box_11000000000100 :=
  cornerCheck_split box_11000000000100 true check_110000000001000 check_110000000001001

private def box_11000000000101 : RayRectangle := box_1100000000010.half false true

private def box_110000000001010 : RayRectangle := box_11000000000101.half true false

private def pw592 := cornerPower qLo qHi (475694477/1073741824:ℚ) (2751705917746,2751705917773) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (400197005/1073741824:ℚ) (2092395640213,2092395640238) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (606435955/1073741824:ℚ) (4043404069305,4043404069332) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (665156211/1073741824:ℚ) (4681289413473,4681289413500) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw58,pw133,![pw592,pw593,pw594,pw595]⟩

private theorem check_110000000001010 : CornerCheck form profiles criticalQ box_110000000001010 :=
  cornerCheck_leaf box_110000000001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt149 pt67 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_110000000001011 : RayRectangle := box_11000000000101.half true true

private def pw596 := cornerPower qLo qHi (239190181/536870912:ℚ) (2776371783673,2776371783700) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (197247141/536870912:ℚ) (2045335436155,2045335436180) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (306069339/536870912:ℚ) (4103834371775,4103834371802) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (331235163/536870912:ℚ) (4651364373453,4651364373480) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw58,pw116,![pw596,pw597,pw598,pw599]⟩

private theorem check_110000000001011 : CornerCheck form profiles criticalQ box_110000000001011 :=
  cornerCheck_leaf box_110000000001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt151 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11000000000101 : CornerCheck form profiles criticalQ box_11000000000101 :=
  cornerCheck_split box_11000000000101 true check_110000000001010 check_110000000001011

private theorem check_1100000000010 : CornerCheck form profiles criticalQ box_1100000000010 :=
  cornerCheck_split box_1100000000010 false check_11000000000100 check_11000000000101

private def box_1100000000011 : RayRectangle := box_110000000001.half true true

private def pw600 := cornerPower qLo qHi (120938033/268435456:ℚ) (2825946757529,2825946757556) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (95772209/268435456:ℚ) (1952406262028,1952406262052) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (155886031/268435456:ℚ) (4225684368756,4225684368783) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (164274639/268435456:ℚ) (4591727075556,4591727075583) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw58,pw68,![pw600,pw601,pw602,pw603]⟩

private theorem check_1100000000011 : CornerCheck form profiles criticalQ box_1100000000011 :=
  cornerCheck_leaf box_1100000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt146 pt152 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_split box_110000000001 true check_1100000000010 check_1100000000011

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw604 := cornerPower qLo qHi (29734541/67108864:ℚ) (2752239344369,2752239344396) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (23443085/67108864:ℚ) (1888184399831,1888184399855) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (41568627/67108864:ℚ) (4680640456395,4680640456422) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (39471475/67108864:ℚ) (4311929395438,4311929395465) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw68,pw58,![pw604,pw605,pw606,pw607]⟩

private theorem check_110000000010 : CornerCheck form profiles criticalQ box_110000000010 :=
  cornerCheck_leaf box_110000000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt105 pt146 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw608 := cornerPower qLo qHi (61811959/134217728:ℚ) (2926064451256,2926064451283) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (45034743/134217728:ℚ) (1771381915885,1771381915909) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (80794377/134217728:ℚ) (4473306982220,4473306982247) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw58,pw58,![pw608,pw609,pw610,pw610]⟩

private theorem check_110000000011 : CornerCheck form profiles criticalQ box_110000000011 :=
  cornerCheck_leaf box_110000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt154 pt153 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def box_11000000010 : RayRectangle := box_1100000001.half true false

private def box_110000000100 : RayRectangle := box_11000000010.half false false

private def box_1100000001000 : RayRectangle := box_110000000100.half true false

private def pw611 := cornerPower qLo qHi (248561689/536870912:ℚ) (2950747063899,2950747063927) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (189841433/536870912:ℚ) (1924965365225,1924965365249) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (296697831/536870912:ℚ) (3906467235901,3906467235929) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (338640871/536870912:ℚ) (4817266350377,4817266350404) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw274,pw116,![pw611,pw612,pw613,pw614]⟩

private theorem check_1100000001000 : CornerCheck form profiles criticalQ box_1100000001000 :=
  cornerCheck_leaf box_1100000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt152 pt71 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1100000001001 : RayRectangle := box_110000000100.half true true

private def pw615 := cornerPower qLo qHi (125623787/268435456:ℚ) (3001442932553,3001442932581) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (92069355/268435456:ℚ) (1834123831411,1834123831435) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (151200277/268435456:ℚ) (4026141095456,4026141095484) (by decide +kernel)

private def pw618 := cornerPower qLo qHi (167977493/268435456:ℚ) (4756849518960,4756849518987) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw274,pw68,![pw615,pw616,pw617,pw618]⟩

private theorem check_1100000001001 : CornerCheck form profiles criticalQ box_1100000001001 :=
  cornerCheck_leaf box_1100000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt153 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110000000100 : CornerCheck form profiles criticalQ box_110000000100 :=
  cornerCheck_split box_110000000100 true check_1100000001000 check_1100000001001

private def box_110000000101 : RayRectangle := box_11000000010.half false true

private def pw619 := cornerPower qLo qHi (130309541/268435456:ℚ) (3180810987647,3180810987674) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (88366501/268435456:ℚ) (1718592162952,1718592162976) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (146514523/268435456:ℚ) (3830182996025,3830182996052) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (171680347/268435456:ℚ) (4924115088570,4924115088597) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw30,pw68,![pw619,pw620,pw621,pw622]⟩

private theorem check_110000000101 : CornerCheck form profiles criticalQ box_110000000101 :=
  cornerCheck_leaf box_110000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt157 pt72 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11000000010 : CornerCheck form profiles criticalQ box_11000000010 :=
  cornerCheck_split box_11000000010 false check_110000000100 check_110000000101

private def box_11000000011 : RayRectangle := box_1100000001.half true true

private def pw623 := cornerPower qLo qHi (66497713/134217728:ℚ) (3285348213209,3285348213237) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (41331889/134217728:ℚ) (1546153634161,1546153634183) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (76108623/134217728:ℚ) (4069145786547,4069145786575) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (84497231/134217728:ℚ) (4802575467627,4802575467653) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw30,pw58,![pw623,pw624,pw625,pw626]⟩

private theorem check_11000000011 : CornerCheck form profiles criticalQ box_11000000011 :=
  cornerCheck_leaf box_11000000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt153 pt155 pt158 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_split box_1100000001 true check_11000000010 check_11000000011

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def box_11000000100 : RayRectangle := box_1100000010.half false false

private def box_110000001000 : RayRectangle := box_11000000100.half true false

private def pw627 := cornerPower qLo qHi (121624049/268435456:ℚ) (2851395931066,2851395931093) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (88069617/268435456:ℚ) (1709449687855,1709449687878) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (171977231/268435456:ℚ) (4937618171892,4937618171918) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (155200015/268435456:ℚ) (4196248057024,4196248057052) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw68,pw274,![pw627,pw628,pw629,pw630]⟩

private theorem check_110000001000 : CornerCheck form profiles criticalQ box_110000001000 :=
  cornerCheck_leaf box_110000001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt111 pt154 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_110000001001 : RayRectangle := box_11000000100.half true true

private def pw631 := cornerPower qLo qHi (62154967/134217728:ℚ) (2951841808383,2951841808410) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (41183447/134217728:ℚ) (1537361657748,1537361657770) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (88839977/134217728:ℚ) (5199629856519,5199629856545) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (76257065/134217728:ℚ) (4081731933021,4081731933049) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw68,pw30,![pw631,pw632,pw633,pw634]⟩

private theorem check_110000001001 : CornerCheck form profiles criticalQ box_110000001001 :=
  cornerCheck_leaf box_110000001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt112 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_11000000100 : CornerCheck form profiles criticalQ box_11000000100 :=
  cornerCheck_split box_11000000100 true check_110000001000 check_110000001001

private def box_11000000101 : RayRectangle := box_1100000010.half false true

private def pw635 := cornerPower qLo qHi (16124461/33554432:ℚ) (3130130240351,3130130240379) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (9833005/33554432:ℚ) (1429269523894,1429269523916) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (21624275/33554432:ℚ) (4983976005539,4983976005566) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (19527123/33554432:ℚ) (4239912395790,4239912395817) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw58,pw30,![pw635,pw636,pw637,pw638]⟩

private theorem check_11000000101 : CornerCheck form profiles criticalQ box_11000000101 :=
  cornerCheck_leaf box_11000000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt154 pt161 pt155 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_split box_1100000010 false check_11000000100 check_11000000101

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw639 := cornerPower qLo qHi (34591799/67108864:ℚ) (3498139399975,3498139400002) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (17814583/67108864:ℚ) (1221954122805,1221954122825) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (40905673/67108864:ℚ) (4562877983547,4562877983575) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw639,pw640,pw641,pw641]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt162 pt159 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def box_110000010 : RayRectangle := box_11000001.half true false

private def pw642 := cornerPower qLo qHi (75869221/134217728:ℚ) (4048877537216,4048877537244) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (33926181/134217728:ℚ) (1130685096879,1130685096899) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (66737115/134217728:ℚ) (3304114497800,3304114497827) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (91902939/134217728:ℚ) (5486616466748,5486616466773) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw13,pw58,![pw642,pw643,pw644,pw645]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt159 pt74 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half true true

private def pw646 := cornerPower qLo qHi (39277553/67108864:ℚ) (4278401258282,4278401258309) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (14111729/67108864:ℚ) (844625004278,844625004295) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (36219919/67108864:ℚ) (3762666005276,3762666005303) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (44608527/67108864:ℚ) (5234652709334,5234652709359) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw646,pw647,pw648,pw649]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt163 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 true check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw650 := cornerPower qLo qHi (67183729/134217728:ℚ) (3339229073523,3339229073551) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (33629297/134217728:ℚ) (1115042886020,1115042886039) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (92199823/134217728:ℚ) (5514734888855,5514734888880) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (75422607/134217728:ℚ) (4011166250782,4011166250809) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw58,pw350,![pw650,pw651,pw652,pw653]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt118 pt162 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def pw654 := cornerPower qLo qHi (34934807/67108864:ℚ) (3553276409626,3553276409654) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (13963287/67108864:ℚ) (830586549213,830586549230) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (48951273/67108864:ℚ) (6065057761986,6065057762009) (by decide +kernel)

private def pw657 := cornerPower qLo qHi (36368361/67108864:ℚ) (3787136568334,3787136568362) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw58,pw13,![pw654,pw655,pw656,pw657]⟩

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_leaf box_1100001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt119 pt166 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw658 := cornerPower qLo qHi (9319421/16777216:ℚ) (3938310883604,3938310883631) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (3027965/16777216:ℚ) (662934997658,662934997673) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (11652099/16777216:ℚ) (5611455259168,5611455259193) (by decide +kernel)

private def pw661 := cornerPower qLo qHi (9554947/16777216:ℚ) (4097226385516,4097226385543) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw658,pw659,pw660,pw661]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt167 pt163 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw662 := cornerPower qLo qHi (20981719/33554432:ℚ) (4751296778954,4751296778981) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (4204503/33554432:ℚ) (371798808958,371798808969) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (20961321/33554432:ℚ) (4743977738498,4743977738525) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw662,pw663,pw664,pw664]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt168 pt165 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw665 := cornerPower qLo qHi (48649061/67108864:ℚ) (6005817624148,6005817624172) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (6706021/67108864:ℚ) (259739661785,259739661794) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (26848411/67108864:ℚ) (2341018034108,2341018034134) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (52014235/67108864:ℚ) (6677466836817,6677466836838) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw3,pw30,![pw665,pw666,pw667,pw668]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt165 pt76 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw669 := cornerPower qLo qHi (25667473/33554432:ℚ) (6539778225496,6539778225518) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (501649/33554432:ℚ) (12790537436,12790537440) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (16275567/33554432:ℚ) (3176749470991,3176749471019) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (24664175/33554432:ℚ) (6139273552810,6139273552833) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw669,pw670,pw671,pw672]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt169 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def pw673 := cornerPower qLo qHi (9405173/16777216:ℚ) (3995901278707,3995901278735) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (2065141/16777216:ℚ) (361450116789,361450116800) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (13663499/16777216:ℚ) (7222506914904,7222506914923) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (8420619/16777216:ℚ) (3353516591397,3353516591424) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw58,pw480,![pw673,pw674,pw675,pw676]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_leaf box_110010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt124 pt167 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half false true

private def pw677 := cornerPower qLo qHi (39963569/67108864:ℚ) (4397442635611,4397442635638) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (6409137/67108864:ℚ) (241751636113,241751636122) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (52311119/67108864:ℚ) (6737975721585,6737975721606) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (35533903/67108864:ℚ) (3650339432666,3650339432694) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw30,pw480,![pw677,pw678,pw679,pw680]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_leaf box_110010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt167 pt172 pt168 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap40Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def pw681 := cornerPower qLo qHi (21324727/33554432:ℚ) (4874994387004,4874994387031) (by decide +kernel)

private def pw682 := cornerPower qLo qHi (353207/33554432:ℚ) (7334778926,7334778929) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (29006921/33554432:ℚ) (7938782077212,7938782077228) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (16424009/33554432:ℚ) (3222794012258,3222794012285) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw681,pw682,pw683,pw684]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_leaf box_11001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt125 pt173 pt174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap41Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw685 := cornerPower qLo qHi (5916901/8388608:ℚ) (5750778796467,5750778796492) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (374555/8388608:ℚ) (72447660038,72447660044) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (6666011/8388608:ℚ) (6946769719742,6946769719762) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (4568859/8388608:ℚ) (3817303547070,3817303547098) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw685,pw686,pw687,pw688]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt168 pt174 pt169 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw689 := cornerPower qLo qHi (14176679/16777216:ℚ) (7657152552317,7657152552333) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (2600537/16777216:ℚ) (520863878489,520863878503) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (10989145/16777216:ℚ) (5113916625986,5113916626013) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw689,pw690,pw691,pw691]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt169 pt175 pt171 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw692 := cornerPower qLo qHi (35038981/33554432:ℚ) (10710254551614,10710254551622) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (6904059/33554432:ℚ) (816004950700,816004950717) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (32069883/33554432:ℚ) (9307895502894,9307895502902) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw692,pw693,pw693,pw694]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt171 pt78 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw695 := cornerPower qLo qHi (18862433/16777216:ℚ) (12040358763047,12040358763065) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (6303391/16777216:ℚ) (2119142149102,2119142149127) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (14691999/16777216:ℚ) (8102971981293,8102971981307) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw695,pw696,pw696,pw697]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt176 pt177 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw698 := cornerPower qLo qHi (26353489/33554432:ℚ) (6818969958132,6818969958152) (by decide +kernel)

private def pw699 := cornerPower qLo qHi (7200943/33554432:ℚ) (872315604383,872315604401) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (32366767/33554432:ℚ) (9444836260209,9444836260216) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (15589551/33554432:ℚ) (2967154585661,2967154585688) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw13,pw506,![pw698,pw699,pw700,pw701]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt130 pt175 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half false false

private def box_111001000 : RayRectangle := box_11100100.half true false

private def pw702 := cornerPower qLo qHi (45678347/67108864:ℚ) (5435019354038,5435019354064) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (8847605/67108864:ℚ) (403000561331,403000561343) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (71762165/67108864:ℚ) (11121086171813,11121086171824) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (25624821/67108864:ℚ) (2174187476291,2174187476317) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw58,pw506,![pw702,pw703,pw704,pw705]⟩

private def pw706 := cornerPower qLo qHi (6045529/8388608:ℚ) (5950181618550,5950181618574) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (1818791/8388608:ℚ) (886609002113,886609002131) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (9683111/8388608:ℚ) (12554019640785,12554019640808) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (2867367/8388608:ℚ) (1824231680340,1824231680364) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw58,pw530,![pw706,pw707,pw708,pw709]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt136 pt180 pt181 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half true true

private def box_1110010010 : RayRectangle := box_111001001.half false false

private def pw710 := cornerPower qLo qHi (94385587/134217728:ℚ) (5723379899443,5723379899467) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (27249229/134217728:ℚ) (798884028613,798884028629) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (157272653/134217728:ℚ) (12856243704976,12856243705001) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (44026445/134217728:ℚ) (1708935119426,1708935119449) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw68,pw530,![pw710,pw711,pw712,pw713]⟩

private def pw714 := cornerPower qLo qHi (99757357/134217728:ℚ) (6248185127442,6248185127465) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (38654675/134217728:ℚ) (1390454619989,1390454620011) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (168678099/134217728:ℚ) (14365000648543,14365000648581) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw68,pw0,![pw714,pw715,pw716,pw715]⟩

private theorem check_1110010010 : CornerCheck form profiles criticalQ box_1110010010 :=
  cornerCheck_leaf box_1110010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt137 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private def box_1110010011 : RayRectangle := box_111001001.half false true

private def pw717 := cornerPower qLo qHi (51050117/67108864:ℚ) (6482360337623,6482360337645) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (20253051/67108864:ℚ) (1497479074799,1497479074821) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (83167611/67108864:ℚ) (14050048833635,14050048833670) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw58,pw0,![pw717,pw718,pw719,pw718]⟩

private theorem check_1110010011 : CornerCheck form profiles criticalQ box_1110010011 :=
  cornerCheck_leaf box_1110010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt183 pt181 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_split box_111001001 false check_1110010010 check_1110010011

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 true check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half false true

private def box_111001010 : RayRectangle := box_11100101.half true false

private def pw720 := cornerPower qLo qHi (6002653/8388608:ℚ) (5883435429687,5883435429711) (by decide +kernel)

private def pw721 := cornerPower qLo qHi (1337379/8388608:ℚ) (544621513813,544621513827) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (8677411/8388608:ℚ) (10551139696973,10551139696980) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (3434531/8388608:ℚ) (2428376070209,2428376070235) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw30,pw506,![pw720,pw721,pw722,pw723]⟩

private def pw724 := cornerPower qLo qHi (50707109/67108864:ℚ) (6413462663982,6413462664004) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (16401755/67108864:ℚ) (1071958523598,1071958523617) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (75122011/67108864:ℚ) (11957573587718,11957573587735) (by decide +kernel)

private def pw727 := cornerPower qLo qHi (24790363/67108864:ℚ) (2063043909253,2063043909277) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw30,pw530,![pw724,pw725,pw726,pw727]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_leaf box_111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt180 pt181 pt185 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half true true

private def pw728 := cornerPower qLo qHi (26696497/33554432:ℚ) (6960175289399,6960175289419) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (11052239/33554432:ℚ) (1720177180593,1720177180616) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (40412367/33554432:ℚ) (13427913662694,13427913662723) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw30,pw0,![pw728,pw729,pw730,pw729]⟩

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_leaf box_111001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt184 pt186 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 true check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 false check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw731 := cornerPower qLo qHi (55392863/67108864:ℚ) (7377875052657,7377875052675) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (20104609/67108864:ℚ) (1480120536617,1480120536639) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (70436257/67108864:ℚ) (10797175923000,10797175923008) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (28493217/67108864:ℚ) (2572367918270,2572367918297) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw13,pw530,![pw731,pw732,pw733,pw734]⟩

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_leaf box_11100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt185 pt186 pt179 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def pw735 := cornerPower qLo qHi (14519687/16777216:ℚ) (7952864201013,7952864201029) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (6451833/16777216:ℚ) (2198782490038,2198782490063) (by decide +kernel)

private def pw737 := cornerPower qLo qHi (19034745/16777216:ℚ) (12215155614958,12215155614977) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw735,pw736,pw737,pw736]⟩

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_leaf box_11100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt186 pt187 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap45Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw738 := cornerPower qLo qHi (31039243/33554432:ℚ) (8838260898002,8838260898012) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (10903797/33554432:ℚ) (1683702952737,1683702952760) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (27681013/33554432:ℚ) (7371366298448,7371366298467) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (19292405/33554432:ℚ) (4159420541815,4159420541843) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw3,pw506,![pw738,pw739,pw740,pw741]⟩

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_leaf box_111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt179 pt176 pt190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw742 := cornerPower qLo qHi (4215641/4194304:ℚ) (10080749100640,10080749100643) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (2075815/4194304:ℚ) (3279740704524,3279740704551) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (4172967/4194304:ℚ) (9919490834837,9919490834840) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw742,pw743,pw744,pw743]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt189 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw745 := cornerPower qLo qHi (40410751/33554432:ℚ) (13427062623581,13427062623610) (by decide +kernel)

private def pw746 := cornerPower qLo qHi (18309505/33554432:ℚ) (3828588610309,3828588610337) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (26698113/33554432:ℚ) (6960843070210,6960843070230) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw0,pw506,![pw745,pw746,pw746,pw747]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt190 pt178 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap42Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw748 := cornerPower qLo qHi (10774159/8388608:ℚ) (14868771591294,14868771591337) (by decide +kernel)

private def pw749 := cornerPower qLo qHi (6003057/8388608:ℚ) (5884063049519,5884063049543) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw748,pw749,pw749,pw749]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt190 pt191 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)], ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)], ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)], ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)], ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)], ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)], ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)], ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]]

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

end HlawkaCompactBox00Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(29/100:ℚ), (71/300:ℚ), (71/300:ℚ), (71/300:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (21/100:ℚ), (21/100:ℚ)], ![(29/100:ℚ), (29/100:ℚ), (29/100:ℚ), (13/100:ℚ)], ![(33/100:ℚ), (29/100:ℚ), (29/100:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (61/300:ℚ), (61/300:ℚ), (61/300:ℚ)], ![(39/100:ℚ), (13/50:ℚ), (13/50:ℚ), (9/100:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (23/100:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(334283101/1000000000:ℚ), (166449813/500000000:ℚ), (332817273/1000000000:ℚ)], ![(1295341/4000000:ℚ), (67815821/200000000:ℚ), (67417129/200000000:ℚ)], ![(32753113/100000000:ℚ), (41053991/125000000:ℚ), (172018471/500000000:ℚ)], ![(324606919/1000000000:ℚ), (324360147/1000000000:ℚ), (175516467/500000000:ℚ)], ![(331957029/1000000000:ℚ), (332362253/1000000000:ℚ), (167840359/500000000:ℚ)], ![(63277047/200000000:ℚ), (160763731/500000000:ℚ), (362087303/1000000000:ℚ)], ![(303742289/1000000000:ℚ), (6939831/20000000:ℚ), (349266161/1000000000:ℚ)], ![(76246523/250000000:ℚ), (332330649/1000000000:ℚ), (362683259/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaCompactBox00Chart0.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox00Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

