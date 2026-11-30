-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g3_r1111
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:15:59.637205+00:00
-- url     : https://prove2.me/submissions/f794c976-5f32-46df-8233-27a778bed8e2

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

namespace HlawkaHalfThinBandBox00110Chart0R1111

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(97401/100000:ℚ), (751179/1000000:ℚ), (-725189/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)] ![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)] ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)] ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)] ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]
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

private def box_1111 : RayRectangle := ⟨⟨(1/2:ℚ),(1:ℚ)⟩,⟨(1/2:ℚ),(1:ℚ)⟩⟩

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def box_111100000 : RayRectangle := box_11110000.half true false

private def pw0 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (202599/400000:ℚ) (3402249103282,3402249103310) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (197401/400000:ℚ) (3264939456918,3264939456946) (by decide +kernel)

private def pw3 := cornerPower qLo qHi (397401/400000:ℚ) (9897212946302,9897212946306) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw3,pw3]⟩

private def pw4 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (17933109/32000000:ℚ) (3993841473231,3993841473259) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (16066891/32000000:ℚ) (3355447768705,3355447768732) (by decide +kernel)

private def pw7 := cornerPower qLo qHi (32066891/32000000:ℚ) (10033151414660,10033151414664) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (30066891/32000000:ℚ) (9059591348392,9059591348401) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw4,![pw5,pw6,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (8352781/16000000:ℚ) (3569297094771,3569297094798) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (9647219/16000000:ℚ) (4484927786180,4484927786207) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (15647219/16000000:ℚ) (9652795173669,9652795173674) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (17647219/16000000:ℚ) (11680195930842,11680195930857) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw9,pw0,![pw10,pw11,pw12,pw13]⟩

private def pw14 := cornerPower qLo qHi (18430751/32000000:ℚ) (4170921103715,4170921103742) (by decide +kernel)

private def pw15 := cornerPower qLo qHi (19569249/32000000:ℚ) (4586594392245,4586594392272) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (31569249/32000000:ℚ) (9787490246217,9787490246221) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (33569249/32000000:ℚ) (10788324003537,10788324003545) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw9,pw4,![pw14,pw15,pw16,pw17]⟩

private def pw18 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw19.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw20 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw19.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw21 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw23 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw24 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_sharp box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw21,pw22,pw23,pw24] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half true true

private def box_1111000010 : RayRectangle := box_111100001.half false false

private def pw25 := cornerPower qLo qHi (9829149/16000000:ℚ) (4619718293414,4619718293441) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (8170851/16000000:ℚ) (3446866220591,3446866220619) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (16170851/16000000:ℚ) (10169773071379,10169773071383) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14170851/16000000:ℚ) (8249627827096,8249627827110) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw9,![pw25,pw26,pw27,pw28]⟩

private def pw29 := cornerPower qLo qHi (1818193/3200000:ℚ) (4082026890717,4082026890744) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1781807/3200000:ℚ) (3953310876949,3953310876977) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (3181807/3200000:ℚ) (9910039886206,9910039886210) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw4,pw4,![pw29,pw30,pw31,pw31]⟩

private def pw32 := cornerPower qLo qHi (19907119/32000000:ℚ) (4712738566254,4712738566281) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (18092881/32000000:ℚ) (4050385108772,4050385108799) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (32092881/32000000:ℚ) (10046043070693,10046043070697) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (30092881/32000000:ℚ) (9072006588658,9072006588667) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw4,pw9,![pw32,pw33,pw34,pw35]⟩

private def pw36 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw36.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw37 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_1111000010 : CornerCheck form profiles criticalQ box_1111000010 :=
  cornerCheck_sharp box_1111000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw22,pw21,pw23,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1111000011 : RayRectangle := box_111100001.half false true

private def pw38 := cornerPower qLo qHi (1007797/1600000:ℚ) (4806441462106,4806441462132) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (992203/1600000:ℚ) (4689099611042,4689099611069) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1592203/1600000:ℚ) (9922872956489,9922872956493) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw9,pw9,![pw38,pw39,pw40,pw40]⟩

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_1111000011 : CornerCheck form profiles criticalQ box_1111000011 :=
  cornerCheck_sharp box_1111000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw22,pw23,pw42] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_split box_111100001 false check_1111000010 check_1111000011

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 true check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw43 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (4300801/8000000:ℚ) (3739281792150,3739281792177) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (5699199/8000000:ℚ) (5842151305831,5842151305855) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7699199/8000000:ℚ) (9410640508745,9410640508751) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (9699199/8000000:ℚ) (13569866895669,13569866895700) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw43,pw0,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (10326791/16000000:ℚ) (4995881142458,4995881142485) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (11673209/16000000:ℚ) (6066965515480,6066965515503) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (15673209/16000000:ℚ) (9678219654074,9678219654079) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (17673209/16000000:ℚ) (11707472272323,11707472272339) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw43,pw9,![pw48,pw49,pw50,pw51]⟩

private def gap3Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw22.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_sharp box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw52,pw53,pw37,pw54] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw55 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (21383487/32000000:ℚ) (5278594666587,5278594666613) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (16616513/32000000:ℚ) (3539188428301,3539188428329) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (32616513/32000000:ℚ) (10307075501058,10307075501063) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (26616513/32000000:ℚ) (7468009648285,7468009648303) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw55,![pw56,pw57,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (21881129/32000000:ℚ) (5474620146658,5474620146684) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (20118871/32000000:ℚ) (4792438602624,4792438602651) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (32118871/32000000:ℚ) (10058940835264,10058940835267) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (30118871/32000000:ℚ) (9084428102792,9084428102801) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw9,pw55,![pw60,pw61,pw62,pw63]⟩

private def gap4Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw22.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw22 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw64 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_sharp box_111100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw41,pw65,pw37] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw66 := cornerPower qLo qHi (5777169/8000000:ℚ) (5969336501363,5969336501387) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (4222831/8000000:ℚ) (3632408157714,3632408157742) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (8222831/8000000:ℚ) (10445056317164,10445056317170) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (6222831/8000000:ℚ) (6715486064846,6715486064867) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw43,![pw66,pw67,pw68,pw69]⟩

private def pw70 := cornerPower qLo qHi (11803159/16000000:ℚ) (6174361029961,6174361029984) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (10196841/16000000:ℚ) (4896606620975,4896606621002) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (16196841/16000000:ℚ) (10195691443288,10195691443293) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (14196841/16000000:ℚ) (8273621489295,8273621489308) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw9,pw43,![pw70,pw71,pw72,pw73]⟩

private def gap5Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw64.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw74 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_sharp box_111100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw41,pw65,pw75] (by decide +kernel) (gx:=gap0Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def box_111100110 : RayRectangle := box_11110011.half true false

private def box_1111001100 : RayRectangle := box_111100110.half false false

private def pw76 := cornerPower qLo qHi (20404761/32000000:ℚ) (4900823470674,4900823470701) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (21595239/32000000:ℚ) (5361683110774,5361683110800) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (31595239/32000000:ℚ) (9800264540368,9800264540373) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (33595239/32000000:ℚ) (10801565465848,10801565465857) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw55,pw9,![pw76,pw77,pw78,pw79]⟩

private def pw80 := cornerPower qLo qHi (442599/640000:ℚ) (5573618979705,5573618979730) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (437401/640000:ℚ) (5470227366245,5470227366270) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (637401/640000:ℚ) (9935712155074,9935712155078) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw80,pw81,pw82,pw82]⟩

private def pw83 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_1111001100 : CornerCheck form profiles criticalQ box_1111001100 :=
  cornerCheck_sharp box_1111001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw64,pw23,pw42] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_1111001101 : RayRectangle := box_111100110.half false true

private def pw84 := cornerPower qLo qHi (22378771/32000000:ℚ) (5673271093979,5673271094003) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (23621229/32000000:ℚ) (6180543610019,6180543610042) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (31621229/32000000:ℚ) (9813044982806,9813044982810) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (33621229/32000000:ℚ) (10814812921802,10814812921811) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw43,pw55,![pw84,pw85,pw86,pw87]⟩

private theorem check_1111001101 : CornerCheck form profiles criticalQ box_1111001101 :=
  cornerCheck_sharp box_1111001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw74,pw37,pw24] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_split box_111100110 false check_1111001100 check_1111001101

private def box_111100111 : RayRectangle := box_11110011.half true true

private def box_1111001110 : RayRectangle := box_111100111.half false false

private def pw88 := cornerPower qLo qHi (23855139/32000000:ℚ) (6277828699956,6277828699978) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (22144861/32000000:ℚ) (5579572422380,5579572422405) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (32144861/32000000:ℚ) (10071844706319,10071844706322) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (30144861/32000000:ℚ) (9096855888548,9096855888557) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw55,pw43,![pw88,pw89,pw90,pw91]⟩

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_sharp box_1111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw83,pw23,pw37] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half false true

private def box_11110011110 : RayRectangle := box_1111001111.half true false

private def pw92 := cornerPower qLo qHi (23/32:ℚ) (5924903518724,5924903518747) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (45985089/64000000:ℚ) (5921859775342,5921859775366) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (44014911/64000000:ℚ) (5524800054678,5524800054703) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (64014911/64000000:ℚ) (10003692966601,10003692966604) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (62014911/64000000:ℚ) (9512871101109,9512871101115) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw92,![pw93,pw94,pw95,pw96]⟩

private def pw97 := cornerPower qLo qHi (46482731/64000000:ℚ) (6023753517116,6023753517140) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (47517269/64000000:ℚ) (6237623742227,6237623742250) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (63517269/64000000:ℚ) (9880715489979,9880715489983) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (65517269/64000000:ℚ) (10378349233189,10378349233194) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw43,pw92,![pw97,pw98,pw99,pw100]⟩

private def pw101 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (23/32:ℚ) pw64.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((23/32:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw64 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110011110 : CornerCheck form profiles criticalQ box_11110011110 :=
  cornerCheck_sharp box_11110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw74,pw23,pw42] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_11110011111 : RayRectangle := box_1111001111.half true true

private def pw102 := cornerPower qLo qHi (602599/800000:ℚ) (6381929610841,6381929610863) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (597401/800000:ℚ) (6294897308155,6294897308178) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (797401/800000:ℚ) (9948557479887,9948557479890) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw43,pw43,![pw102,pw103,pw104,pw104]⟩

private def pw105 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (23/32:ℚ) (3/4:ℚ) pw105.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((23/32:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw105 (B:=(23/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_11110011111 : CornerCheck form profiles criticalQ box_11110011111 :=
  cornerCheck_sharp box_11110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt17 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw74,pw23,pw65] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_split box_1111001111 true check_11110011110 check_11110011111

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

private def pw107 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (2274811/4000000:ℚ) (4087920460058,4087920460085) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (3725189/4000000:ℚ) (8933181281208,8933181281218) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (5725189/4000000:ℚ) (17653302031911,17653302031981) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw107,pw0,![pw108,pw109,pw109,pw110]⟩

private def pw111 := cornerPower qLo qHi (10824433/16000000:ℚ) (5382801502061,5382801502086) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (15175567/16000000:ℚ) (9195712768885,9195712768893) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (21175567/16000000:ℚ) (15592430400045,15592430400095) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw107,pw9,![pw111,pw112,pw112,pw113]⟩

private def pw114 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw74.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_sharp box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw64,pw75,pw115,pw116] (by decide +kernel) (gx:=gap8Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def pw117 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2643903/4000000:ℚ) (5188009971053,5188009971079) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (3356097/4000000:ℚ) (7571561633552,7571561633569) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (3856097/4000000:ℚ) (9435827900972,9435827900979) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (4856097/4000000:ℚ) (13598694271750,13598694271781) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw117,pw9,![pw118,pw119,pw120,pw121]⟩

private def pw122 := cornerPower qLo qHi (12300801/16000000:ℚ) (6592020309398,6592020309420) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (13699199/16000000:ℚ) (7818693835927,7818693835943) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (15699199/16000000:ℚ) (9703668808462,9703668808467) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (17699199/16000000:ℚ) (11734772088066,11734772088082) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw117,pw43,![pw122,pw123,pw124,pw125]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw74.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw126 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_sharp box_11110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt20 pt23 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw126,pw127,pw37,pw54] (by decide +kernel) (gx:=gap9Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_11110111 : RayRectangle := box_1111011.half false true

private def pw128 := cornerPower qLo qHi (6274811/8000000:ℚ) (6804611822748,6804611822768) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7725189/8000000:ℚ) (9461040131609,9461040131615) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (9725189/8000000:ℚ) (13627544219421,13627544219452) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw107,pw43,![pw128,pw129,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw131.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw132 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw133 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_sharp box_11110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw133,pw115,pw134] (by decide +kernel) (gx:=gap10Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw135 := cornerPower qLo qHi (3751179/4000000:ℚ) (9032165866827,9032165866837) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (2248821/4000000:ℚ) (4014142542340,4014142542367) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (4248821/4000000:ℚ) (11003716693426,11003716693436) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw107,![pw135,pw136,pw137,pw136]⟩

private def pw138 := cornerPower qLo qHi (15253537/16000000:ℚ) (9270708867489,9270708867497) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (10746463/16000000:ℚ) (5321477161427,5321477161453) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (16746463/16000000:ℚ) (10749473397891,10749473397900) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw9,pw107,![pw138,pw139,pw140,pw139]⟩

private def pw141 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt26 pt13 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw141,pw42,pw142] (by decide +kernel) (gx:=gap0Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def box_11111010 : RayRectangle := box_1111101.half true false

private def box_111110100 : RayRectangle := box_11111010.half true false

private def box_1111101000 : RayRectangle := box_111110100.half false false

private def pw143 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (25331507/32000000:ℚ) (6904684172494,6904684172515) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (20668493/32000000:ℚ) (5001599010946,5001599010972) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32668493/32000000:ℚ) (10333122370669,10333122370674) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (26668493/32000000:ℚ) (7491138650994,7491138651012) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw9,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (3197541/4000000:ℚ) (7012487715622,7012487715641) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (2802459/4000000:ℚ) (5689714139444,5689714139468) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (4052459/4000000:ℚ) (10208659757653,10208659757657) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3552459/4000000:ℚ) (8285627962193,8285627962207) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw55,pw143,![pw148,pw149,pw150,pw151]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw74.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw152 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_1111101000 : CornerCheck form profiles criticalQ box_1111101000 :=
  cornerCheck_sharp box_1111101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt28 pt17 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw83,pw65,pw75] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1111101001 : RayRectangle := box_111110100.half false true

private def pw153 := cornerPower qLo qHi (25829149/32000000:ℚ) (7120906411523,7120906411543) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (24170851/32000000:ℚ) (6410022895254,6410022895276) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (32170851/32000000:ℚ) (10084754681810,10084754681813) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (30170851/32000000:ℚ) (9109289943680,9109289943689) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw43,pw143,![pw153,pw154,pw155,pw156]⟩

private theorem check_1111101001 : CornerCheck form profiles criticalQ box_1111101001 :=
  cornerCheck_sharp box_1111101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt29 pt20 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw152,pw106,pw23,pw37] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111110100 : CornerCheck form profiles criticalQ box_111110100 :=
  cornerCheck_split box_111110100 false check_1111101000 check_1111101001

private def box_111110101 : RayRectangle := box_11111010.half true true

private def pw157 := cornerPower qLo qHi (3382087/4000000:ℚ) (7664706247706,7664706247723) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2617913/4000000:ℚ) (5107411205320,5107411205346) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (4117913/4000000:ℚ) (10471231236267,10471231236274) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (3117913/4000000:ℚ) (6737726835047,6737726835068) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw9,pw117,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (13777169/16000000:ℚ) (7889343052630,7889343052646) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (12222831/16000000:ℚ) (6525916716644,6525916716665) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16222831/16000000:ℚ) (10221634154923,10221634154928) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (14222831/16000000:ℚ) (8297640859704,8297640859718) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw43,pw117,![pw161,pw162,pw163,pw164]⟩

private def gap12Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw152.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111110101 : CornerCheck form profiles criticalQ box_111110101 :=
  cornerCheck_sharp box_111110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw106,pw65,pw75] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_split box_11111010 true check_111110100 check_111110101

private def box_11111011 : RayRectangle := box_1111101.half true true

private def pw165 := cornerPower qLo qHi (7751179/8000000:ℚ) (9511539038749,9511539038756) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (6248821/8000000:ℚ) (6759994733706,6759994733727) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (8248821/8000000:ℚ) (10497430325727,10497430325734) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw43,pw107,![pw165,pw166,pw167,pw166]⟩

private def pw168 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_sharp box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt27 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw126,pw168,pw142] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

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

private def pw169 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (49933109/64000000:ℚ) (6747683848162,6747683848183) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (48066891/64000000:ℚ) (6352363845387,6352363845410) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (64066891/64000000:ℚ) (10016570645539,10016570645542) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (62066891/64000000:ℚ) (9525511977876,9525511977882) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw43,pw169,![pw170,pw171,pw172,pw173]⟩

private def pw174 := cornerPower qLo qHi (24352781/32000000:ℚ) (6486661041279,6486661041301) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (25647219/32000000:ℚ) (7041573755498,7041573755517) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (31647219/32000000:ℚ) (9825831571433,9825831571437) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (33647219/32000000:ℚ) (10828066369475,10828066369483) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw143,pw43,![pw174,pw175,pw176,pw177]⟩

private def pw178 := cornerPower qLo qHi (50430751/64000000:ℚ) (6854580596433,6854580596453) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (51569249/64000000:ℚ) (7101460685961,7101460685980) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (63569249/64000000:ℚ) (9893534537881,9893534537885) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (65569249/64000000:ℚ) (10391402779545,10391402779551) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw143,pw169,![pw178,pw179,pw180,pw181]⟩

private def gap13Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw74.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw74 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100000 : CornerCheck form profiles criticalQ box_11111100000 :=
  cornerCheck_sharp box_11111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt34 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw132,pw152,pw23,pw42] (by decide +kernel) (gx:=gap11Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_11111100001 : RayRectangle := box_1111110000.half true true

private def pw182 := cornerPower qLo qHi (2607797/3200000:ℚ) (7229937793677,7229937793696) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2592203/3200000:ℚ) (7161534590726,7161534590745) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (3192203/3200000:ℚ) (9961408928854,9961408928857) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw143,pw143,![pw182,pw183,pw184,pw184]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw126.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw126 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw185 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private theorem check_11111100001 : CornerCheck form profiles criticalQ box_11111100001 :=
  cornerCheck_sharp box_11111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt30 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw152,pw23,pw65] (by decide +kernel) (gx:=gap11Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_split box_1111110000 true check_11111100000 check_11111100001

private def box_1111110001 : RayRectangle := box_111111000.half false true

private def pw186 := cornerPower qLo qHi (26326791/32000000:ℚ) (7339579428958,7339579428976) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27673209/32000000:ℚ) (7943355403490,7943355403505) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (31673209/32000000:ℚ) (9838624304153,9838624304157) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (33673209/32000000:ℚ) (10841325806945,10841325806954) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw117,pw143,![pw186,pw187,pw188,pw189]⟩

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_sharp box_1111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt24 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw185,pw131,pw37,pw24] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 false check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half true true

private def box_1111110010 : RayRectangle := box_111111001.half false false

private def pw190 := cornerPower qLo qHi (27803159/32000000:ℚ) (8002557274918,8002557274933) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (26196841/32000000:ℚ) (7282241678297,7282241678315) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (32196841/32000000:ℚ) (10097670759689,10097670759692) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (30196841/32000000:ℚ) (9121730265946,9121730265955) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw143,pw117,![pw190,pw191,pw192,pw193]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt37 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw185,pw23,pw37] (by decide +kernel) (gx:=gap11Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half false true

private def box_11111100110 : RayRectangle := box_1111110011.half true false

private def pw194 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (53881129/64000000:ℚ) (7612629493185,7612629493202) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (52118871/64000000:ℚ) (7221795057806,7221795057825) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (64118871/64000000:ℚ) (10029454437715,10029454437718) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (62118871/64000000:ℚ) (9538159048881,9538159048887) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw143,pw194,![pw195,pw196,pw197,pw198]⟩

private def pw199 := cornerPower qLo qHi (54378771/64000000:ℚ) (7724368325141,7724368325158) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (55621229/64000000:ℚ) (8005958727905,8005958727920) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (63621229/64000000:ℚ) (9906359718839,9906359718843) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (65621229/64000000:ℚ) (10404462380612,10404462380618) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw117,pw194,![pw199,pw200,pw201,pw202]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw152.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw152 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_sharp box_11111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw131,pw23,pw42] (by decide +kernel) (gx:=gap12Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_11111100111 : RayRectangle := box_1111110011.half true true

private def box_111111001110 : RayRectangle := box_11111100111.half false false

private def pw203 := cornerPower qLo qHi (1082599/1280000:ℚ) (7668423794904,7668423794921) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1077401/1280000:ℚ) (7610148694975,7610148694992) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (1277401/1280000:ℚ) (9967836949249,9967836949252) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw194,pw194,![pw203,pw204,pw205,pw205]⟩

private def pw206 := cornerPower qLo qHi (55855139/64000000:ℚ) (8059387364516,8059387364531) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (54144861/64000000:ℚ) (7671772132427,7671772132444) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (64144861/64000000:ℚ) (10035898625624,10035898625627) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (62144861/64000000:ℚ) (9544484906550,9544484906556) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw194,pw117,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw210.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw210 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001110 : CornerCheck form profiles criticalQ box_111111001110 :=
  cornerCheck_sharp box_111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw127,pw23,pw37] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_111111001111 : RayRectangle := box_11111100111.half false true

private def pw211 := cornerPower qLo qHi (1402599/1600000:ℚ) (8116365739128,8116365739142) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (1397401/1600000:ℚ) (8068743248046,8068743248060) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (1597401/1600000:ℚ) (9974266499906,9974266499910) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw117,pw117,![pw211,pw212,pw213,pw213]⟩

private theorem check_111111001111 : CornerCheck form profiles criticalQ box_111111001111 :=
  cornerCheck_sharp box_111111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw131,pw23,pw65] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_split box_11111100111 false check_111111001110 check_111111001111

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 true check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 false check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw214 := cornerPower qLo qHi (26824433/32000000:ℚ) (7560683888816,7560683888833) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (31175567/32000000:ℚ) (9594745761484,9594745761489) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (37175567/32000000:ℚ) (12682157447242,12682157447265) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw107,pw143,![pw214,pw215,pw215,pw216]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt38 pt25 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw210,pw115,pw37,pw54] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def box_1111110110 : RayRectangle := box_111111011.half false false

private def pw217 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (6643903/8000000:ℚ) (7449828916871,7449828916889) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7356097/8000000:ℚ) (8754673243307,8754673243318) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (7856097/8000000:ℚ) (9716402633097,9716402633102) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (8856097/8000000:ℚ) (11748430794312,11748430794328) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw217,pw143,![pw218,pw219,pw220,pw221]⟩

private def pw222 := cornerPower qLo qHi (28300801/32000000:ℚ) (8230766251885,8230766251899) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (29699199/32000000:ℚ) (8884621005525,8884621005535) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (31699199/32000000:ℚ) (9851423178873,9851423178877) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33699199/32000000:ℚ) (10854591232294,10854591232303) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw217,pw117,![pw222,pw223,pw224,pw225]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw131.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw226 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private theorem check_1111110110 : CornerCheck form profiles criticalQ box_1111110110 :=
  cornerCheck_sharp box_1111110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw142,pw226,pw37,pw24] (by decide +kernel) (gx:=gap17Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1111110111 : RayRectangle := box_111111011.half false true

private def pw227 := cornerPower qLo qHi (14274811/16000000:ℚ) (8345756647176,8345756647189) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (15725189/16000000:ℚ) (9729142619871,9729142619876) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (17725189/16000000:ℚ) (11762095363758,11762095363774) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw107,pw117,![pw227,pw228,pw228,pw229]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw226.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw230 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw231 := cornerPower (2-qHi) (2-qLo) (64/75:ℚ) (9362927960774,9362927960793) (by decide +kernel)

private theorem check_1111110111 : CornerCheck form profiles criticalQ box_1111110111 :=
  cornerCheck_sharp box_1111110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw115,pw37,pw231] (by decide +kernel) (gx:=gap18Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_split box_111111011 false check_1111110110 check_1111110111

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw232 := cornerPower qLo qHi (29279527/32000000:ℚ) (8686458736995,8686458737006) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (24720473/32000000:ℚ) (6642575175987,6642575176008) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (32720473/32000000:ℚ) (10359193494817,10359193494822) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (26720473/32000000:ℚ) (7514294039520,7514294039537) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw43,pw217,![pw232,pw233,pw234,pw235]⟩

private def pw236 := cornerPower qLo qHi (7382087/8000000:ℚ) (8803748898029,8803748898040) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (6617913/8000000:ℚ) (7403691759037,7403691759055) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (8117913/8000000:ℚ) (10234614633076,10234614633081) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7117913/8000000:ℚ) (8309660179390,8309660179403) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw143,pw217,![pw236,pw237,pw238,pw239]⟩

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_sharp box_1111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt49 pt39 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw185,pw65,pw75] (by decide +kernel) (gx:=gap11Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def box_11111110010 : RayRectangle := box_1111111001.half true false

private def pw240 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (57331507/64000000:ℚ) (8399627081478,8399627081491) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (52668493/64000000:ℚ) (7342874046329,7342874046347) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (64668493/64000000:ℚ) (10166057591845,10166057591849) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (58668493/64000000:ℚ) (8712202799371,8712202799382) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw143,pw240,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (57829149/64000000:ℚ) (8515478810967,8515478810979) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (56170851/64000000:ℚ) (8131708593643,8131708593657) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (64170851/64000000:ℚ) (10042344341072,10042344341075) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (62170851/64000000:ℚ) (9550812311972,9550812311978) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw117,pw240,![pw245,pw246,pw247,pw248]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw131.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110010 : CornerCheck form profiles criticalQ box_11111110010 :=
  cornerCheck_sharp box_11111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt51 pt44 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw142,pw23,pw37] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_11111110011 : RayRectangle := box_1111111001.half true true

private def pw249 := cornerPower qLo qHi (29777169/32000000:ℚ) (8921618637122,8921618637132) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (28222831/32000000:ℚ) (8194854396996,8194854397010) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (32222831/32000000:ℚ) (10110592937911,10110592937915) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (30222831/32000000:ℚ) (9134176853107,9134176853116) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw117,pw217,![pw249,pw250,pw251,pw252]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw230.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111110011 : CornerCheck form profiles criticalQ box_11111110011 :=
  cornerCheck_sharp box_11111110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt50 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw142,pw23,pw115] (by decide +kernel) (gx:=gap12Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_split box_1111111001 true check_11111110010 check_11111110011

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw253 := cornerPower qLo qHi (15751179/16000000:ℚ) (9754641071380,9754641071385) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (14248821/16000000:ℚ) (8321685918817,8321685918830) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (16248821/16000000:ℚ) (10247601190092,10247601190097) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw117,pw107,![pw253,pw254,pw255,pw254]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt33 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw142,pw65,pw75] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def box_11111111000 : RayRectangle := box_1111111100.half true false

private def box_111111110000 : RayRectangle := box_11111111000.half false false

private def box_1111111100000 : RayRectangle := box_111111110000.half true false

private def pw256 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (113933109/128000000:ℚ) (8315038463600,8315038463614) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (112066891/128000000:ℚ) (8100203340704,8100203340718) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (128066891/128000000:ℚ) (10008284057047,10008284057050) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (126066891/128000000:ℚ) (9761691949514,9761691949519) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw117,pw256,![pw257,pw258,pw259,pw260]⟩

private def pw261 := cornerPower qLo qHi (56352781/64000000:ℚ) (8173492125448,8173492125462) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (57647219/64000000:ℚ) (8473057351019,8473057351032) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (63647219/64000000:ℚ) (9912774608564,9912774608568) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (65647219/64000000:ℚ) (10410994451039,10410994451045) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw240,pw117,![pw261,pw262,pw263,pw264]⟩

private def pw265 := cornerPower qLo qHi (114430751/128000000:ℚ) (8372675874051,8372675874064) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (115569249/128000000:ℚ) (8505089601719,8505089601731) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (127569249/128000000:ℚ) (9946714696575,9946714696578) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (129569249/128000000:ℚ) (10195008143480,10195008143485) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw240,pw256,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw131.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw131 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100000 : CornerCheck form profiles criticalQ box_1111111100000 :=
  cornerCheck_sharp box_1111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt55 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw230,pw23,pw65] (by decide +kernel) (gx:=gap19Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_1111111100001 : RayRectangle := box_111111110000.half true true

private def pw270 := cornerPower qLo qHi (5807797/6400000:ℚ) (8573624050863,8573624050875) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (5792203/6400000:ℚ) (8537166439565,8537166439577) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (6392203/6400000:ℚ) (9980697580568,9980697580571) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw240,pw240,![pw270,pw271,pw272,pw272]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw142.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw273 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private theorem check_1111111100001 : CornerCheck form profiles criticalQ box_1111111100001 :=
  cornerCheck_sharp box_1111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt52 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw230,pw23,pw23] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_split box_111111110000 true check_1111111100000 check_1111111100001

private def box_111111110001 : RayRectangle := box_11111111000.half false true

private def pw274 := cornerPower qLo qHi (58326791/64000000:ℚ) (8631915193365,8631915193377) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (59673209/64000000:ℚ) (8949859538646,8949859538656) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (63673209/64000000:ℚ) (9919191030773,9919191030776) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (65673209/64000000:ℚ) (10417528034398,10417528034404) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw217,pw240,![pw274,pw275,pw276,pw277]⟩

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_sharp box_111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt58 pt47 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw273,pw226,pw37,pw42] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 false check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half true true

private def box_111111110010 : RayRectangle := box_11111111001.half false false

private def pw278 := cornerPower qLo qHi (59803159/64000000:ℚ) (8980770217822,8980770217831) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (58196841/64000000:ℚ) (8601453701122,8601453701133) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (64196841/64000000:ℚ) (10048791583801,10048791583804) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (62196841/64000000:ℚ) (9557141264879,9557141264885) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw240,pw217,![pw278,pw279,pw280,pw281]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt58 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw273,pw23,pw37] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half false true

private def box_1111111100110 : RayRectangle := box_111111110011.half true false

private def pw282 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (117881129/128000000:ℚ) (8776325731252,8776325731262) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (116118871/128000000:ℚ) (8569287820626,8569287820638) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (128118871/128000000:ℚ) (10014723222340,10014723222343) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (126118871/128000000:ℚ) (9768072111286,9768072111291) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw240,pw282,![pw283,pw284,pw285,pw286]⟩

private def pw287 := cornerPower qLo qHi (118378771/128000000:ℚ) (8835120685550,8835120685560) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (119621229/128000000:ℚ) (8982544820205,8982544820214) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (127621229/128000000:ℚ) (9953139216501,9953139216504) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (129621229/128000000:ℚ) (10201491379838,10201491379842) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw217,pw282,![pw287,pw288,pw289,pw290]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw230.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw230 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_sharp box_1111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw226,pw23,pw65] (by decide +kernel) (gx:=gap20Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1111111100111 : RayRectangle := box_111111110011.half true true

private def box_11111111001110 : RayRectangle := box_1111111100111.half false false

private def pw291 := cornerPower qLo qHi (2362599/2560000:ℚ) (8805705097699,8805705097710) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (2357401/2560000:ℚ) (8775018428840,8775018428851) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (2557401/2560000:ℚ) (9983913694570,9983913694573) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw282,pw282,![pw291,pw292,pw293,pw293]⟩

private def pw294 := cornerPower qLo qHi (119855139/128000000:ℚ) (9010400076499,9010400076508) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (118144861/128000000:ℚ) (8807466854316,8807466854327) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (128144861/128000000:ℚ) (10017943378146,10017943378150) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (126144861/128000000:ℚ) (9771262769088,9771262769092) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw282,pw217,![pw294,pw295,pw296,pw297]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw273.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw273 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111001110 : CornerCheck form profiles criticalQ box_11111111001110 :=
  cornerCheck_sharp box_11111111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt60 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw226,pw226,pw23,pw37] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111111001111 : RayRectangle := box_1111111100111.half false true

private def pw298 := cornerPower qLo qHi (3002599/3200000:ℚ) (9040065939273,9040065939282) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (2997401/3200000:ℚ) (9015274055745,9015274055754) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3197401/3200000:ℚ) (9987130190976,9987130190979) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw217,pw217,![pw298,pw299,pw300,pw300]⟩

private theorem check_11111111001111 : CornerCheck form profiles criticalQ box_11111111001111 :=
  cornerCheck_sharp box_11111111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt64 pt62 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw226,pw23,pw23] (by decide +kernel) (gx:=gap24Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_split box_1111111100111 false check_11111111001110 check_11111111001111

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 true check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 false check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 true check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw301 := cornerPower qLo qHi (30274811/32000000:ℚ) (9159088813171,9159088813179) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (31725189/32000000:ℚ) (9864228193503,9864228193507) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (33725189/32000000:ℚ) (10867862643604,10867862643613) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw107,pw217,![pw301,pw302,pw302,pw303]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt65 pt48 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw37,pw37,pw24] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def box_111111111000 : RayRectangle := box_11111111100.half false false

private def pw304 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (61279527/64000000:ℚ) (9334699991132,9334699991140) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (56720473/64000000:ℚ) (8258180292940,8258180292953) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (64720473/64000000:ℚ) (10179011987839,10179011987843) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (58720473/64000000:ℚ) (8724440246361,8724440246372) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw117,pw304,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (15382087/16000000:ℚ) (9394845908796,9394845908803) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (14617913/16000000:ℚ) (8665918786014,8665918786025) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (16117913/16000000:ℚ) (10117056314012,10117056314016) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (15117913/16000000:ℚ) (9140402495324,9140402495333) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw240,pw304,![pw309,pw310,pw311,pw312]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw226.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111000 : CornerCheck form profiles criticalQ box_111111111000 :=
  cornerCheck_sharp box_111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt67 pt60 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw273,pw23,pw115] (by decide +kernel) (gx:=gap19Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_111111111001 : RayRectangle := box_11111111100.half false true

private def pw313 := cornerPower qLo qHi (61777169/64000000:ℚ) (9455134275845,9455134275852) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (60222831/64000000:ℚ) (9080864221542,9080864221551) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (64222831/64000000:ℚ) (10055240353555,10055240353558) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (62222831/64000000:ℚ) (9563471765002,9563471765007) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw217,pw304,![pw313,pw314,pw315,pw316]⟩

private theorem check_111111111001 : CornerCheck form profiles criticalQ box_111111111001 :=
  cornerCheck_sharp box_111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt68 pt65 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw75,pw23,pw37] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_split box_11111111100 false check_111111111000 check_111111111001

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def pw317 := cornerPower qLo qHi (31751179/32000000:ℚ) (9877039345955,9877039345959) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (30248821/32000000:ℚ) (9146629702927,9146629702935) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (32248821/32000000:ℚ) (10123521214434,10123521214437) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw217,pw107,![pw317,pw318,pw319,pw318]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw133.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_sharp box_11111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt54 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw75,pw23,pw115] (by decide +kernel) (gx:=gap17Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def box_111111111100 : RayRectangle := box_11111111110.half false false

private def box_1111111111000 : RayRectangle := box_111111111100.half true false

private def box_11111111110000 : RayRectangle := box_1111111111000.half false false

private def box_111111111100000 : RayRectangle := box_11111111110000.half true false

private def pw320 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (241933109/256000000:ℚ) (9143187713353,9143187713362) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (240066891/256000000:ℚ) (9031655143178,9031655143187) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (256066891/256000000:ℚ) (10004141712058,10004141712061) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (254066891/256000000:ℚ) (9880580809105,9880580809109) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw217,pw320,![pw321,pw322,pw323,pw324]⟩

private def pw325 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (120352781/128000000:ℚ) (9069767775168,9069767775177) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (121647219/128000000:ℚ) (9224864382582,9224864382590) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (127647219/128000000:ℚ) (9956352050550,9956352050553) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (129647219/128000000:ℚ) (10204733568410,10204733568414) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw325,pw217,![pw326,pw327,pw328,pw329]⟩

private def pw330 := cornerPower qLo qHi (242430751/256000000:ℚ) (9173014019681,9173014019689) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (243569249/256000000:ℚ) (9241384926628,9241384926636) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (255569249/256000000:ℚ) (9973344214399,9973344214402) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (257569249/256000000:ℚ) (10097330323636,10097330323640) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw325,pw320,![pw330,pw331,pw332,pw333]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw226.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw334 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (121/128:ℚ) pw226.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((121/128:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw226 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100000 : CornerCheck form profiles criticalQ box_111111111100000 :=
  cornerCheck_sharp box_111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw75,pw23,pw23] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111111100001 : RayRectangle := box_11111111110000.half true true

private def pw335 := cornerPower qLo qHi (121829149/128000000:ℚ) (9246740538260,9246740538268) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (120170851/128000000:ℚ) (9048047203426,9048047203435) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (128170851/128000000:ℚ) (10021163916017,10021163916020) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (126170851/128000000:ℚ) (9774453811455,9774453811460) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw217,pw325,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower qLo qHi (12207797/12800000:ℚ) (9276690947560,9276690947567) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (12192203/12800000:ℚ) (9257916377726,9257916377734) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (12792203/12800000:ℚ) (9990347069754,9990347069758) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw325,pw325,![pw339,pw340,pw341,pw341]⟩

private def pw342 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (121/128:ℚ) (61/64:ℚ) pw342.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((121/128:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw342 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100001 : CornerCheck form profiles criticalQ box_111111111100001 :=
  cornerCheck_sharp box_111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt74 pt73 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw75,pw23,pw23] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_split box_11111111110000 true check_111111111100000 check_111111111100001

private def box_11111111110001 : RayRectangle := box_1111111111000.half false true

private def pw343 := cornerPower qLo qHi (60300801/64000000:ℚ) (9099505553298,9099505553307) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (61699199/64000000:ℚ) (9436227135469,9436227135475) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (63699199/64000000:ℚ) (9925608985205,9925608985209) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (65699199/64000000:ℚ) (10424063130439,10424063130445) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw304,pw217,![pw343,pw344,pw345,pw346]⟩

private def pw347 := cornerPower qLo qHi (122326791/128000000:ℚ) (9306677087406,9306677087414) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (123673209/128000000:ℚ) (9469556318814,9469556318820) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (127673209/128000000:ℚ) (9959565267281,9959565267284) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (129673209/128000000:ℚ) (10207976137202,10207976137206) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw304,pw325,![pw347,pw348,pw349,pw350]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw75.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_sharp box_11111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw133,pw37,pw65] (by decide +kernel) (gx:=gap30Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 false check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half true true

private def box_11111111110010 : RayRectangle := box_1111111111001.half false false

private def pw351 := cornerPower qLo qHi (123803159/128000000:ℚ) (9485331803334,9485331803340) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (122196841/128000000:ℚ) (9291011980676,9291011980684) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (128196841/128000000:ℚ) (10024384835918,10024384835922) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (126196841/128000000:ℚ) (9777645238356,9777645238361) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw325,pw304,![pw351,pw352,pw353,pw354]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt69 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw133,pw23,pw37] (by decide +kernel) (gx:=gap27Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half false true

private def box_111111111100110 : RayRectangle := box_11111111110011.half true false

private def pw355 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (245881129/256000000:ℚ) (9380797293136,9380797293143) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (244118871/256000000:ℚ) (9274458730774,9274458730782) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (256118871/256000000:ℚ) (10007360611848,10007360611851) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (254118871/256000000:ℚ) (9883784979875,9883784979879) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw325,pw355,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (246378771/256000000:ℚ) (9410907067902,9410907067909) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (247621229/256000000:ℚ) (9486237169407,9486237169413) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (255621229/256000000:ℚ) (9976559453775,9976559453778) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (257621229/256000000:ℚ) (10100560256177,10100560256181) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw304,pw355,![pw360,pw361,pw362,pw363]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw75.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_sharp box_111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw133,pw23,pw23] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111111100111 : RayRectangle := box_11111111110011.half true true

private def pw364 := cornerPower qLo qHi (6202599/6400000:ℚ) (9515564853871,9515564853878) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (6197401/6400000:ℚ) (9502928852620,9502928852626) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (6397401/6400000:ℚ) (9993564330872,9993564330875) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw304,pw304,![pw364,pw365,pw366,pw366]⟩

private def pw367 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw367.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw367 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_sharp box_111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt78 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw133,pw23,pw23] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 true check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 false check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 true check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half false true

private def pw368 := cornerPower qLo qHi (62274811/64000000:ℚ) (9576137405822,9576137405828) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (63725189/64000000:ℚ) (9932028471603,9932028471607) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (65725189/64000000:ℚ) (10430599738914,10430599738920) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw107,pw304,![pw368,pw369,pw369,pw370]⟩

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt81 pt66 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw37,pw37,pw42] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 false check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def box_1111111111100 : RayRectangle := box_111111111110.half true false

private def box_11111111111000 : RayRectangle := box_1111111111100.half false false

private def pw371 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (125279527/128000000:ℚ) (9665237147878,9665237147883) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (120720473/128000000:ℚ) (9113725068521,9113725068530) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (128720473/128000000:ℚ) (10089359465639,10089359465643) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (122720473/128000000:ℚ) (9354193761428,9354193761435) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw217,pw371,![pw372,pw373,pw374,pw375]⟩

private def pw376 := cornerPower qLo qHi (31382087/32000000:ℚ) (9695680366981,9695680366986) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (30617913/32000000:ℚ) (9324151150703,9324151150710) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (32117913/32000000:ℚ) (10058465310986,10058465310989) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (31117913/32000000:ℚ) (9566637595185,9566637595191) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw325,pw371,![pw376,pw377,pw378,pw379]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw133.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111000 : CornerCheck form profiles criticalQ box_11111111111000 :=
  cornerCheck_sharp box_11111111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt83 pt78 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw133,pw23,pw37] (by decide +kernel) (gx:=gap27Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111111001 : RayRectangle := box_1111111111100.half false true

private def pw380 := cornerPower qLo qHi (125777169/128000000:ℚ) (9726158905688,9726158905692) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (124222831/128000000:ℚ) (9536344696970,9536344696976) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (128222831/128000000:ℚ) (10027606137819,10027606137823) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (126222831/128000000:ℚ) (9780837049758,9780837049762) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw304,pw371,![pw380,pw381,pw382,pw383]⟩

private theorem check_11111111111001 : CornerCheck form profiles criticalQ box_11111111111001 :=
  cornerCheck_sharp box_11111111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt84 pt81 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw37] (by decide +kernel) (gx:=gap30Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111111111100 : CornerCheck form profiles criticalQ box_1111111111100 :=
  cornerCheck_split box_1111111111100 false check_11111111111000 check_11111111111001

private def box_1111111111101 : RayRectangle := box_111111111110.half true true

private def pw384 := cornerPower qLo qHi (63751179/64000000:ℚ) (9938449489707,9938449489710) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (62248821/64000000:ℚ) (9569803812072,9569803812078) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (64248821/64000000:ℚ) (10061690650077,10061690650081) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw304,pw107,![pw384,pw385,pw386,pw385]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw115.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111101 : CornerCheck form profiles criticalQ box_1111111111101 :=
  cornerCheck_sharp box_1111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt70 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw115,pw23,pw37] (by decide +kernel) (gx:=gap25Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_split box_111111111110 true check_1111111111100 check_1111111111101

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def box_11111111111100 : RayRectangle := box_1111111111110.half false false

private def box_111111111111000 : RayRectangle := box_11111111111100.half true false

private def box_1111111111110000 : RayRectangle := box_111111111111000.half false false

private def box_11111111111100000 : RayRectangle := box_1111111111110000.half true false

private def pw387 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (497933109/512000000:ℚ) (9568053786819,9568053786825) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (496066891/512000000:ℚ) (9511278754901,9511278754907) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (512066891/512000000:ℚ) (10002070776908,10002070776911) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (510066891/512000000:ℚ) (9940224217669,9940224217673) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw304,pw387,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (248352781/256000000:ℚ) (9530694691034,9530694691040) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (249647219/256000000:ℚ) (9609547442323,9609547442329) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (255647219/256000000:ℚ) (9978167216894,9978167216897) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (257647219/256000000:ℚ) (10102175365416,10102175365420) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw392,pw304,![pw393,pw394,pw395,pw396]⟩

private def pw397 := cornerPower qLo qHi (498430751/512000000:ℚ) (9583214356969,9583214356975) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (499569249/512000000:ℚ) (9617931788732,9617931788738) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (511569249/512000000:ℚ) (9986668824875,9986668824878) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (513569249/512000000:ℚ) (10048621669814,10048621669817) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw392,pw387,![pw397,pw398,pw399,pw400]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw133.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw401 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (249/256:ℚ) pw133.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((249/256:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw133 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100000 : CornerCheck form profiles criticalQ box_11111111111100000 :=
  cornerCheck_sharp box_11111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt87 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw23] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111111111100001 : RayRectangle := box_1111111111110000.half true true

private def pw402 := cornerPower qLo qHi (249829149/256000000:ℚ) (9620649208150,9620649208155) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (248170851/256000000:ℚ) (9519631363467,9519631363473) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (256170851/256000000:ℚ) (10010579893807,10010579893810) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (254170851/256000000:ℚ) (9886989534060,9886989534064) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw304,pw392,![pw402,pw403,pw404,pw405]⟩

private def pw406 := cornerPower qLo qHi (25007797/25600000:ℚ) (9635840467148,9635840467153) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (24992203/25600000:ℚ) (9626318833536,9626318833542) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (25592203/25600000:ℚ) (9995173104799,9995173104802) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw392,pw392,![pw406,pw407,pw408,pw408]⟩

private def pw409 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (249/256:ℚ) (125/128:ℚ) pw409.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((249/256:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw409 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100001 : CornerCheck form profiles criticalQ box_11111111111100001 :=
  cornerCheck_sharp box_11111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt90 pt89 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw23] (by decide +kernel) (gx:=gap35Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1111111111110000 : CornerCheck form profiles criticalQ box_1111111111110000 :=
  cornerCheck_split box_1111111111110000 true check_11111111111100000 check_11111111111100001

private def box_1111111111110001 : RayRectangle := box_111111111111000.half false true

private def pw410 := cornerPower qLo qHi (124300801/128000000:ℚ) (9545833397869,9545833397875) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (125699199/128000000:ℚ) (9716604419983,9716604419988) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (127699199/128000000:ℚ) (9962778866660,9962778866663) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (129699199/128000000:ℚ) (10211219086182,10211219086186) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw371,pw304,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (250326791/256000000:ℚ) (9651040570372,9651040570377) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (251673209/256000000:ℚ) (9733444491429,9733444491434) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (255673209/256000000:ℚ) (9979775075628,9979775075631) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (257673209/256000000:ℚ) (10103790569962,10103790569965) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw371,pw392,![pw414,pw415,pw416,pw417]⟩

private def pw418 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw418.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw418 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110001 : CornerCheck form profiles criticalQ box_1111111111110001 :=
  cornerCheck_sharp box_1111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt91 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw37,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_split box_111111111111000 false check_1111111111110000 check_1111111111110001

private def box_111111111111001 : RayRectangle := box_11111111111100.half true true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half false false

private def pw419 := cornerPower qLo qHi (251803159/256000000:ℚ) (9741411410822,9741411410827) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (250196841/256000000:ℚ) (9643101015867,9643101015873) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (256196841/256000000:ℚ) (10012189678090,10012189678093) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (254196841/256000000:ℚ) (9888591954923,9888591954927) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw392,pw371,![pw419,pw420,pw421,pw422]⟩

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt85 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw37] (by decide +kernel) (gx:=gap35Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half false true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half true false

private def pw423 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (501881129/512000000:ℚ) (9688572869031,9688572869036) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (500118871/512000000:ℚ) (9634708576120,9634708576125) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (512118871/512000000:ℚ) (10003680056069,10003680056072) (by decide +kernel)

private def pw427 := cornerPower qLo qHi (510118871/512000000:ℚ) (9941829817293,9941829817297) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw392,pw423,![pw424,pw425,pw426,pw427]⟩

private def pw428 := cornerPower qLo qHi (502378771/512000000:ℚ) (9703803604548,9703803604553) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (503621229/512000000:ℚ) (9741868562416,9741868562420) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (511621229/512000000:ℚ) (9988277189048,9988277189051) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (513621229/512000000:ℚ) (10050233709044,10050233709047) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw371,pw423,![pw428,pw429,pw430,pw431]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw418.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw418 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_sharp box_11111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt95 pt93 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw115,pw23,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half true true

private def pw432 := cornerPower qLo qHi (12602599/12800000:ℚ) (9756672734983,9756672734987) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (12597401/12800000:ℚ) (9750295322765,9750295322770) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (12797401/12800000:ℚ) (9996781974298,9996781974301) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw371,pw371,![pw432,pw433,pw434,pw434]⟩

private def pw435 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap40Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw435.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw435 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_sharp box_11111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt94 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw115,pw23,pw23] (by decide +kernel) (gx:=gap38Cap) (gy:=gap40Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) hp (by decide +kernel)

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 true check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 false check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 true check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half false true

private def pw436 := cornerPower qLo qHi (126274811/128000000:ℚ) (9787221825930,9787221825935) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (127725189/128000000:ℚ) (9965992848656,9965992848659) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (129725189/128000000:ℚ) (10214462415318,10214462415323) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw107,pw371,![pw436,pw437,pw437,pw438]⟩

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt97 pt82 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw65] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 false check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def box_111111111111100 : RayRectangle := box_11111111111110.half true false

private def pw439 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (253279527/256000000:ℚ) (9832092733347,9832092733351) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (248720473/256000000:ℚ) (9553068848159,9553068848165) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (256720473/256000000:ℚ) (10044643058158,10044643058161) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (250720473/256000000:ℚ) (9675108073408,9675108073413) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw304,pw439,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (253777169/256000000:ℚ) (9862728681963,9862728681967) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (252222831/256000000:ℚ) (9767156909120,9767156909124) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (256222831/256000000:ℚ) (10013799557904,10013799557907) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (254222831/256000000:ℚ) (9890194471628,9890194471631) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw371,pw439,![pw444,pw445,pw446,pw447]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw115.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111100 : CornerCheck form profiles criticalQ box_111111111111100 :=
  cornerCheck_sharp box_111111111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap33Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_111111111111101 : RayRectangle := box_11111111111110.half true true

private def pw448 := cornerPower qLo qHi (127751179/128000000:ℚ) (9969207213236,9969207213240) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (126248821/128000000:ℚ) (9784029245627,9784029245631) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (128248821/128000000:ℚ) (10030827821688,10030827821691) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw371,pw107,![pw448,pw449,pw450,pw449]⟩

private def pw451 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap42Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw451.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw451 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111101 : CornerCheck form profiles criticalQ box_111111111111101 :=
  cornerCheck_sharp box_111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt86 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap33Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_split box_11111111111110 true check_111111111111100 check_111111111111101

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half false false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half true false

private def box_111111111111110000 : RayRectangle := box_11111111111111000.half false false

private def box_1111111111111100000 : RayRectangle := box_111111111111110000.half true false

private def pw452 := cornerPower qLo qHi (505/512:ℚ) (9784174064243,9784174064248) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (1009933109/1024000000:ℚ) (9783147039128,9783147039133) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (1008066891/1024000000:ℚ) (9754509711261,9754509711266) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (1024066891/1024000000:ℚ) (10001035368672,10001035368675) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (1022066891/1024000000:ℚ) (9970095575118,9970095575121) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw371,pw452,![pw453,pw454,pw455,pw456]⟩

private def pw457 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (504352781/512000000:ℚ) (9764306703068,9764306703073) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (505647219/512000000:ℚ) (9804056325580,9804056325584) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (511647219/512000000:ℚ) (9989081406981,9989081406985) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (513647219/512000000:ℚ) (10051039764448,10051039764451) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw457,pw371,![pw458,pw459,pw460,pw461]⟩

private def pw462 := cornerPower qLo qHi (1010430751/1024000000:ℚ) (9790788643878,9790788643882) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (1011569249/1024000000:ℚ) (9808279274203,9808279274207) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (1023569249/1024000000:ℚ) (9993333591999,9993333592002) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1025569249/1024000000:ℚ) (10024299955007,10024299955010) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw457,pw452,![pw462,pw463,pw464,pw465]⟩

private def gap43Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw115.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw466 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap44Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (505/512:ℚ) pw115.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((505/512:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111100000 :=
  cornerCheck_sharp box_1111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt97 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111111111100001 : RayRectangle := box_111111111111110000.half true true

private def pw467 := cornerPower qLo qHi (505829149/512000000:ℚ) (9809647810828,9809647810832) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (504170851/512000000:ℚ) (9758724771869,9758724771874) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (512170851/512000000:ℚ) (10005289430781,10005289430784) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (510170851/512000000:ℚ) (9943435512624,9943435512628) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw371,pw457,![pw467,pw468,pw469,pw470]⟩

private def pw471 := cornerPower qLo qHi (50607797/51200000:ℚ) (9817297046831,9817297046835) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (50592203/51200000:ℚ) (9812502893971,9812502893976) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (51192203/51200000:ℚ) (9997586444886,9997586444889) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw457,pw457,![pw471,pw472,pw473,pw473]⟩

private def pw474 := cornerPower (2-qHi) (2-qLo) (512/505:ℚ) (10057298405635,10057298405639) (by decide +kernel)

private def gap45Cap : ℚ := cornerBlendUpper qHi (505/512:ℚ) (253/256:ℚ) pw474.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((505/512:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw474 (B:=(505/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111100001 :=
  cornerCheck_sharp box_1111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt105 pt104 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap43Cap) (gy:=gap45Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) hp (by decide +kernel)

private theorem check_111111111111110000 : CornerCheck form profiles criticalQ box_111111111111110000 :=
  cornerCheck_split box_111111111111110000 true check_1111111111111100000 check_1111111111111100001

private def box_111111111111110001 : RayRectangle := box_11111111111111000.half false true

private def pw475 := cornerPower qLo qHi (252300801/256000000:ℚ) (9771942874555,9771942874560) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (253699199/256000000:ℚ) (9857926351589,9857926351593) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (255699199/256000000:ℚ) (9981383029974,9981383029977) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (257699199/256000000:ℚ) (10105405869810,10105405869814) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw439,pw371,![pw475,pw476,pw477,pw478]⟩

private def pw479 := cornerPower qLo qHi (506326791/512000000:ℚ) (9824948483115,9824948483119) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (507673209/512000000:ℚ) (9866390014686,9866390014690) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (511673209/512000000:ℚ) (9989885648812,9989885648815) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (513673209/512000000:ℚ) (10051845843710,10051845843713) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw439,pw457,![pw479,pw480,pw481,pw482]⟩

private def pw483 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap46Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw483.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw483 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110001 : CornerCheck form profiles criticalQ box_111111111111110001 :=
  cornerCheck_sharp box_111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap46Cap) (gy:=gap43Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_split box_11111111111111000 false check_111111111111110000 check_111111111111110001

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half true true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half false false

private def pw484 := cornerPower qLo qHi (507803159/512000000:ℚ) (9870393164292,9870393164296) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (506196841/512000000:ℚ) (9820952146643,9820952146648) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (512196841/512000000:ℚ) (10006094153968,10006094153971) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (510196841/512000000:ℚ) (9944238396179,9944238396182) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw457,pw439,![pw484,pw485,pw486,pw487]⟩

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt100 pt106 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap43Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half false true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half true false

private def pw488 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (1013881129/1024000000:ℚ) (9843831893197,9843831893201) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (1012118871/1024000000:ℚ) (9816727184810,9816727184814) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (1024118871/1024000000:ℚ) (10001839965567,10001839965570) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (1022118871/1024000000:ℚ) (9970899252467,9970899252470) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw457,pw488,![pw489,pw490,pw491,pw492]⟩

private def pw493 := cornerPower qLo qHi (1014378771/1024000000:ℚ) (9851490953781,9851490953785) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (1015621229/1024000000:ℚ) (9870622851435,9870622851438) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (1023621229/1024000000:ℚ) (9994137960161,9994137960164) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (1025621229/1024000000:ℚ) (10025105242155,10025105242158) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw439,pw488,![pw493,pw494,pw495,pw496]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw483.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw483 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_sharp box_1111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt110 pt108 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap46Cap) (gy:=gap47Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half true true

private def pw497 := cornerPower qLo qHi (25402599/25600000:ℚ) (9878059843796,9878059843800) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (25397401/25600000:ℚ) (9874856358216,9874856358220) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (25597401/25600000:ℚ) (9998390939366,9998390939369) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw439,pw439,![pw497,pw498,pw499,pw499]⟩

private def pw500 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap48Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw500.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw500 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_sharp box_1111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt109 pt111 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap46Cap) (gy:=gap48Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 true check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 false check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 true check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half false true

private def pw501 := cornerPower qLo qHi (254274811/256000000:ℚ) (9893399792545,9893399792549) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (255725189/256000000:ℚ) (9982991079928,9982991079931) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (257725189/256000000:ℚ) (10107021264957,10107021264961) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw107,pw439,![pw501,pw502,pw502,pw503]⟩

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt112 pt98 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap42Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 false check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw504 := cornerPower qLo qHi (255751179/256000000:ℚ) (9984599225484,9984599225487) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (254248821/256000000:ℚ) (9891797084170,9891797084173) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (256248821/256000000:ℚ) (10015409533243,10015409533246) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw439,pw107,![pw504,pw505,pw506,pw505]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt101 pt112 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half false false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half true false

private def box_11111111111111110000 : RayRectangle := box_1111111111111111000.half false false

private def box_111111111111111100000 : RayRectangle := box_11111111111111110000.half true false

private def pw507 := cornerPower qLo qHi (1017/1024:ℚ) (9891869786718,9891869786722) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (2033933109/2048000000:ℚ) (9891354190237,9891354190241) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (2032066891/2048000000:ℚ) (9876973362846,9876973362850) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (2048066891/2048000000:ℚ) (10000517679390,10000517679393) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (2046066891/2048000000:ℚ) (9985043655751,9985043655754) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw439,pw507,![pw508,pw509,pw510,pw511]⟩

private def pw512 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (1016352781/1024000000:ℚ) (9881894007350,9881894007353) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (1017647219/1024000000:ℚ) (9901849280465,9901849280468) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (1023647219/1024000000:ℚ) (9994540153203,9994540153206) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (1025647219/1024000000:ℚ) (10025507894681,10025507894685) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw512,pw439,![pw513,pw514,pw515,pw516]⟩

private def pw517 := cornerPower qLo qHi (2034430751/2048000000:ℚ) (9895190257223,9895190257227) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (2035569249/2048000000:ℚ) (9903968418859,9903968418862) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (2047569249/2048000000:ℚ) (9996666590907,9996666590910) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (2049569249/2048000000:ℚ) (10012147256664,10012147256667) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw512,pw507,![pw517,pw518,pw519,pw520]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw451.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw451 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw521 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap50Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1017/1024:ℚ) pw451.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1017/1024:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw451 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100000 : CornerCheck form profiles criticalQ box_111111111111111100000 :=
  cornerCheck_sharp box_111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private def box_111111111111111100001 : RayRectangle := box_11111111111111110000.half true true

private def pw522 := cornerPower qLo qHi (1017829149/1024000000:ℚ) (9904655134533,9904655134537) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (1016170851/1024000000:ℚ) (9879090534956,9879090534959) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (1024170851/1024000000:ℚ) (10002644586351,10002644586354) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (1022170851/1024000000:ℚ) (9971702953725,9971702953728) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw439,pw512,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (101807797/102400000:ℚ) (9908493104282,9908493104286) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (101792203/102400000:ℚ) (9906087724613,9906087724617) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (102392203/102400000:ℚ) (9998793195565,9998793195568) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw512,pw512,![pw526,pw527,pw528,pw528]⟩

private def pw529 := cornerPower (2-qHi) (2-qLo) (1024/1017:ℚ) (10028509684893,10028509684897) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (1017/1024:ℚ) (509/512:ℚ) pw529.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((1017/1024:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw529 (B:=(1017/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100001 : CornerCheck form profiles criticalQ box_111111111111111100001 :=
  cornerCheck_sharp box_111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt118 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap49Cap) (gy:=gap51Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) hp (by decide +kernel)

private theorem check_11111111111111110000 : CornerCheck form profiles criticalQ box_11111111111111110000 :=
  cornerCheck_split box_11111111111111110000 true check_111111111111111100000 check_111111111111111100001

private def box_11111111111111110001 : RayRectangle := box_1111111111111111000.half false true

private def pw530 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (508300801/512000000:ℚ) (9885728720029,9885728720033) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (509699199/512000000:ℚ) (9928869387753,9928869387756) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (511699199/512000000:ℚ) (9990689914538,9990689914541) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (513699199/512000000:ℚ) (10052651946830,10052651946833) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw530,pw439,![pw531,pw532,pw533,pw534]⟩

private def pw535 := cornerPower qLo qHi (1018326791/1024000000:ℚ) (9912331622772,9912331622775) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (1019673209/1024000000:ℚ) (9933112096265,9933112096268) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (1023673209/1024000000:ℚ) (9994942352217,9994942352220) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (1025673209/1024000000:ℚ) (10025910553177,10025910553180) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw530,pw512,![pw535,pw536,pw537,pw538]⟩

private def pw539 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap52Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw539.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw539 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110001 : CornerCheck form profiles criticalQ box_11111111111111110001 :=
  cornerCheck_sharp box_11111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap52Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_split box_1111111111111111000 false check_11111111111111110000 check_11111111111111110001

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half true true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half false false

private def pw540 := cornerPower qLo qHi (509777169/512000000:ℚ) (9931276807411,9931276807414) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (508222831/512000000:ℚ) (9883325381578,9883325381582) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (512222831/512000000:ℚ) (10006898901041,10006898901044) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (510222831/512000000:ℚ) (9945041303658,9945041303661) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw439,pw530,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower qLo qHi (1019803159/1024000000:ℚ) (9935118580680,9935118580683) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (1018196841/1024000000:ℚ) (9910326838167,9910326838170) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (1024196841/1024000000:ℚ) (10003046905701,10003046905704) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (1022196841/1024000000:ℚ) (9972104813319,9972104813322) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw512,pw530,![pw544,pw545,pw546,pw547]⟩

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt122 pt119 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap49Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half false true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half true false

private def pw548 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (2037881129/2048000000:ℚ) (9921802546207,9921802546211) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (2036118871/2048000000:ℚ) (9908207197719,9908207197723) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (2048118871/2048000000:ℚ) (10000919967166,10000919967169) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (2046118871/2048000000:ℚ) (9985445713683,9985445713686) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw512,pw548,![pw549,pw550,pw551,pw552]⟩

private def pw553 := cornerPower qLo qHi (2038378771/2048000000:ℚ) (9925642966597,9925642966601) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (2039621229/2048000000:ℚ) (9935233701373,9935233701376) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (2047621229/2048000000:ℚ) (9997068821502,9997068821505) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (2049621229/2048000000:ℚ) (10012549717032,10012549717035) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw530,pw548,![pw553,pw554,pw555,pw556]⟩

private def gap53Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw539.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw539 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_sharp box_111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt124 pt121 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap52Cap) (gy:=gap53Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) hp (by decide +kernel)

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half true true

private def pw557 := cornerPower qLo qHi (51002599/51200000:ℚ) (9938960902303,9938960902306) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (50997401/51200000:ℚ) (9937355473704,9937355473707) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (51197401/51200000:ℚ) (9999195457737,9999195457740) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw530,pw530,![pw557,pw558,pw559,pw559]⟩

private def pw560 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap54Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw560.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw560 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_sharp box_111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt124 pt123 pt125 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap52Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 true check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 false check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 true check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half false true

private def pw561 := cornerPower qLo qHi (510274811/512000000:ℚ) (9946647190391,9946647190394) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (511725189/512000000:ℚ) (9991494204161,9991494204164) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (513725189/512000000:ℚ) (10053458073807,10053458073810) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw107,pw530,![pw561,pw562,pw562,pw563]⟩

private def pw564 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap55Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw564.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap56Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw451.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw451 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt126 pt113 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap55Cap) (gy:=gap56Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 false check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw565 := cornerPower qLo qHi (511751179/512000000:ℚ) (9992298517679,9992298517682) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (510248821/512000000:ℚ) (9945844235062,9945844235066) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (512248821/512000000:ℚ) (10007703672000,10007703672003) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw530,pw107,![pw565,pw566,pw567,pw566]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt114 pt126 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap56Cap) (gy:=gap55Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def box_11111111111111111100 : RayRectangle := box_1111111111111111110.half false false

private def box_111111111111111111000 : RayRectangle := box_11111111111111111100.half true false

private def box_1111111111111111110000 : RayRectangle := box_111111111111111111000.half false false

private def box_11111111111111111100000 : RayRectangle := box_1111111111111111110000.half true false

private def pw568 := cornerPower qLo qHi (2041/2048:ℚ) (9945880659490,9945880659493) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (4081933109/4096000000:ℚ) (9945622341387,9945622341390) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (4080066891/4096000000:ℚ) (9938416422574,9938416422578) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (4096066891/4096000000:ℚ) (10000258838458,10000258838461) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (4094066891/4096000000:ℚ) (9992520795126,9992520795129) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw530,pw568,![pw569,pw570,pw571,pw572]⟩

private def pw573 := cornerPower qLo qHi (1021/1024:ℚ) (9953605356567,9953605356570) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (2040352781/2048000000:ℚ) (9940882268730,9940882268733) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (2041647219/2048000000:ℚ) (9950879977520,9950879977524) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (2047647219/2048000000:ℚ) (9997269939038,9997269939042) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (2049647219/2048000000:ℚ) (10012750949455,10012750949458) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw573,pw530,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (4082430751/4096000000:ℚ) (9947544182961,9947544182965) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (4083569249/4096000000:ℚ) (9951941459055,9951941459058) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (4095569249/4096000000:ℚ) (9998333244182,9998333244185) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (4097569249/4096000000:ℚ) (10006072948014,10006072948017) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw573,pw568,![pw578,pw579,pw580,pw581]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1021/1024:ℚ) pw564.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw582 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap58Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (2041/2048:ℚ) pw564.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((2041/2048:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100000 : CornerCheck form profiles criticalQ box_11111111111111111100000 :=
  cornerCheck_sharp box_11111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt129 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private def box_11111111111111111100001 : RayRectangle := box_1111111111111111110000.half true true

private def pw583 := cornerPower qLo qHi (2041829149/2048000000:ℚ) (9952285427574,9952285427577) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (2040170851/2048000000:ℚ) (9939477413247,9939477413250) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (2048170851/2048000000:ℚ) (10001322260914,10001322260917) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (2046170851/2048000000:ℚ) (9985847777589,9985847777592) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw530,pw573,![pw583,pw584,pw585,pw586]⟩

private def pw587 := cornerPower qLo qHi (204207797/204800000:ℚ) (9954207744211,9954207744215) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (204192203/204800000:ℚ) (9953002982376,9953002982380) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (204792203/204800000:ℚ) (9999396591062,9999396591065) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw573,pw573,![pw587,pw588,pw589,pw589]⟩

private def pw590 := cornerPower (2-qHi) (2-qLo) (2048/2041:ℚ) (10014220252012,10014220252015) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (2041/2048:ℚ) (1021/1024:ℚ) pw590.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((2041/2048:ℚ):ℝ) ((1021/1024:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw590 (B:=(2041/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100001 : CornerCheck form profiles criticalQ box_11111111111111111100001 :=
  cornerCheck_sharp box_11111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt132 pt131 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap57Cap) (gy:=gap59Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) hp (by decide +kernel)

private theorem check_1111111111111111110000 : CornerCheck form profiles criticalQ box_1111111111111111110000 :=
  cornerCheck_split box_1111111111111111110000 true check_11111111111111111100000 check_11111111111111111100001

private def box_1111111111111111110001 : RayRectangle := box_111111111111111111000.half false true

private def pw591 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (1020300801/1024000000:ℚ) (9942803772225,9942803772228) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (1021699199/1024000000:ℚ) (9964411268812,9964411268815) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (1023699199/1024000000:ℚ) (9995344557205,9995344557208) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (1025699199/1024000000:ℚ) (10026313217640,10026313217644) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw591,pw530,![pw592,pw593,pw594,pw595]⟩

private def pw596 := cornerPower qLo qHi (2042326791/2048000000:ℚ) (9956130197869,9956130197872) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (2043673209/2048000000:ℚ) (9966535338601,9966535338604) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (2047673209/2048000000:ℚ) (9997471058069,9997471058072) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (2049673209/2048000000:ℚ) (10012952183371,10012952183374) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw591,pw573,![pw596,pw597,pw598,pw599]⟩

private def pw600 := cornerPower (2-qHi) (2-qLo) (1024/1021:ℚ) (10012184565234,10012184565237) (by decide +kernel)

private def gap60Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (511/512:ℚ) pw600.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw600 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110001 : CornerCheck form profiles criticalQ box_1111111111111111110001 :=
  cornerCheck_sharp box_1111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt133 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap60Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private theorem check_111111111111111111000 : CornerCheck form profiles criticalQ box_111111111111111111000 :=
  cornerCheck_split box_111111111111111111000 false check_1111111111111111110000 check_1111111111111111110001

private def box_111111111111111111001 : RayRectangle := box_11111111111111111100.half true true

private def box_1111111111111111110010 : RayRectangle := box_111111111111111111001.half false false

private def pw601 := cornerPower qLo qHi (1021777169/1024000000:ℚ) (9965616540099,9965616540102) (by decide +kernel)

private def pw602 := cornerPower qLo qHi (1020222831/1024000000:ℚ) (9941599519994,9941599519998) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (1024222831/1024000000:ℚ) (10003449231023,10003449231026) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (1022222831/1024000000:ℚ) (9972506678890,9972506678894) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw530,pw591,![pw601,pw602,pw603,pw604]⟩

private def pw605 := cornerPower qLo qHi (2043803159/2048000000:ℚ) (9967539806614,9967539806617) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (2042196841/2048000000:ℚ) (9955126154376,9955126154380) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (2048196841/2048000000:ℚ) (10001523410027,10001523410030) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (2046196841/2048000000:ℚ) (9986048811783,9986048811786) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw573,pw591,![pw605,pw606,pw607,pw608]⟩

private theorem check_1111111111111111110010 : CornerCheck form profiles criticalQ box_1111111111111111110010 :=
  cornerCheck_sharp box_1111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt136 pt133 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap57Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111111111111110011 : RayRectangle := box_111111111111111111001.half false true

private def box_11111111111111111100110 : RayRectangle := box_1111111111111111110011.half true false

private def pw609 := cornerPower qLo qHi (2043/2048:ℚ) (9961332266820,9961332266823) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (4085881129/4096000000:ℚ) (9960872952192,9960872952195) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (4084118871/4096000000:ℚ) (9954064547484,9954064547487) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (4096118871/4096000000:ℚ) (10000459979678,10000459979681) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (4094118871/4096000000:ℚ) (9992721878890,9992721878893) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw573,pw609,![pw610,pw611,pw612,pw613]⟩

private def pw614 := cornerPower qLo qHi (4086378771/4096000000:ℚ) (9962795880806,9962795880809) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (4087621229/4096000000:ℚ) (9967597436153,9967597436156) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (4095621229/4096000000:ℚ) (9998534371107,9998534371110) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (4097621229/4096000000:ℚ) (10006274132385,10006274132388) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw591,pw609,![pw614,pw615,pw616,pw617]⟩

private def gap61Cap : ℚ := cornerBlendUpper qHi (1021/1024:ℚ) (2043/2048:ℚ) pw600.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((1021/1024:ℚ):ℝ) ((2043/2048:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw600 (B:=(1021/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100110 : CornerCheck form profiles criticalQ box_11111111111111111100110 :=
  cornerCheck_sharp box_11111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt133 pt138 pt135 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap60Cap) (gy:=gap61Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) hp (by decide +kernel)

private def box_11111111111111111100111 : RayRectangle := box_1111111111111111110011.half true true

private def pw618 := cornerPower qLo qHi (102202599/102400000:ℚ) (9969463210101,9969463210105) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (102197401/102400000:ℚ) (9968659575474,9968659575478) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (102397401/102400000:ℚ) (9999597725881,9999597725884) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw591,pw591,![pw618,pw619,pw620,pw620]⟩

private def pw621 := cornerPower (2-qHi) (2-qLo) (2048/2043:ℚ) (10010150288631,10010150288634) (by decide +kernel)

private def gap62Cap : ℚ := cornerBlendUpper qHi (2043/2048:ℚ) (511/512:ℚ) pw621.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((2043/2048:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw621 (B:=(2043/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111100111 : CornerCheck form profiles criticalQ box_11111111111111111100111 :=
  cornerCheck_sharp box_11111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt138 pt137 pt139 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap60Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_1111111111111111110011 : CornerCheck form profiles criticalQ box_1111111111111111110011 :=
  cornerCheck_split box_1111111111111111110011 true check_11111111111111111100110 check_11111111111111111100111

private theorem check_111111111111111111001 : CornerCheck form profiles criticalQ box_111111111111111111001 :=
  cornerCheck_split box_111111111111111111001 false check_1111111111111111110010 check_1111111111111111110011

private theorem check_11111111111111111100 : CornerCheck form profiles criticalQ box_11111111111111111100 :=
  cornerCheck_split box_11111111111111111100 true check_111111111111111111000 check_111111111111111111001

private def box_11111111111111111101 : RayRectangle := box_1111111111111111110.half false true

private def pw622 := cornerPower qLo qHi (1022274811/1024000000:ℚ) (9973310427963,9973310427967) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (1023725189/1024000000:ℚ) (9995746768166,9995746768169) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (1025725189/1024000000:ℚ) (10026715888073,10026715888076) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw107,pw591,![pw622,pw623,pw623,pw624]⟩

private def pw625 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap63Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw625.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw625 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap64Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw564.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw564 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111101 : CornerCheck form profiles criticalQ box_11111111111111111101 :=
  cornerCheck_sharp box_11111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt140 pt127 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap63Cap) (gy:=gap64Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) hp (by decide +kernel)

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_split box_1111111111111111110 false check_11111111111111111100 check_11111111111111111101

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw626 := cornerPower qLo qHi (1023751179/1024000000:ℚ) (9996148985101,9996148985104) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (1022248821/1024000000:ℚ) (9972908550438,9972908550442) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (1024248821/1024000000:ℚ) (10003851562317,10003851562320) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw591,pw107,![pw626,pw627,pw628,pw627]⟩

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt128 pt140 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap64Cap) (gy:=gap63Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def box_1111111111111111111100 : RayRectangle := box_111111111111111111110.half false false

private def box_11111111111111111111000 : RayRectangle := box_1111111111111111111100.half true false

private def box_111111111111111111110000 : RayRectangle := box_11111111111111111111000.half false false

private def box_1111111111111111111100000 : RayRectangle := box_111111111111111111110000.half true false

private def pw629 := cornerPower qLo qHi (4089/4096:ℚ) (9972926780921,9972926780924) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (8177933109/8192000000:ℚ) (9972797492043,9972797492046) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (8176066891/8192000000:ℚ) (9969190660799,9969190660802) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (8192066891/8192000000:ℚ) (10000129418919,10000129418922) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (8190066891/8192000000:ℚ) (9996260139400,9996260139403) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw591,pw629,![pw630,pw631,pw632,pw633]⟩

private def pw634 := cornerPower qLo qHi (2045/2048:ℚ) (9976792725056,9976792725059) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (4088352781/4096000000:ℚ) (9970424963207,9970424963210) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (4089647219/4096000000:ℚ) (9975428830288,9975428830291) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (4095647219/4096000000:ℚ) (9998634935129,9998634935132) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (4097647219/4096000000:ℚ) (10006374725131,10006374725134) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw634,pw591,![pw635,pw636,pw637,pw638]⟩

private def pw639 := cornerPower qLo qHi (8178430751/8192000000:ℚ) (9973759363847,9973759363850) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (8179569249/8192000000:ℚ) (9975960048681,9975960048684) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (8191569249/8192000000:ℚ) (9999166609273,9999166609276) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (8193569249/8192000000:ℚ) (10003036303913,10003036303916) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw634,pw629,![pw639,pw640,pw641,pw642]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (2045/2048:ℚ) pw625.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw625 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw643 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap66Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (4089/4096:ℚ) pw625.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((4089/4096:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw625 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111111111100000 :=
  cornerCheck_sharp box_1111111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt143 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private def box_1111111111111111111100001 : RayRectangle := box_111111111111111111110000.half true true

private def pw644 := cornerPower qLo qHi (4089829149/4096000000:ℚ) (9976132185467,9976132185470) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (4088170851/4096000000:ℚ) (9969721756565,9969721756568) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (4096170851/4096000000:ℚ) (10000661122391,10000661122394) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (4094170851/4096000000:ℚ) (9992922964147,9992922964150) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw591,pw634,![pw644,pw645,pw646,pw647]⟩

private def pw648 := cornerPower qLo qHi (409007797/409600000:ℚ) (9977094175958,9977094175962) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (408992203/409600000:ℚ) (9976491277515,9976491277518) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (409592203/409600000:ℚ) (9999698293851,9999698293854) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw634,pw634,![pw648,pw649,pw650,pw650]⟩

private def pw651 := cornerPower (2-qHi) (2-qLo) (4096/4089:ℚ) (10007101514158,10007101514161) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (4089/4096:ℚ) (2045/2048:ℚ) pw651.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((4089/4096:ℚ):ℝ) ((2045/2048:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw651 (B:=(4089/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111111111100001 :=
  cornerCheck_sharp box_1111111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt146 pt145 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap65Cap) (gy:=gap67Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) hp (by decide +kernel)

private theorem check_111111111111111111110000 : CornerCheck form profiles criticalQ box_111111111111111111110000 :=
  cornerCheck_split box_111111111111111111110000 true check_1111111111111111111100000 check_1111111111111111111100001

private def box_111111111111111111110001 : RayRectangle := box_11111111111111111111000.half false true

private def pw652 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw653 := cornerPower qLo qHi (2044300801/2048000000:ℚ) (9971386750553,9971386750557) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (2045699199/2048000000:ℚ) (9982199780875,9982199780878) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (2047699199/2048000000:ℚ) (9997672178592,9997672178595) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (2049699199/2048000000:ℚ) (10013153418779,10013153418783) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw652,pw591,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (4090326791/4096000000:ℚ) (9978056200685,9978056200688) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (4091673209/4096000000:ℚ) (9983262494191,9983262494194) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (4095673209/4096000000:ℚ) (9998735499525,9998735499528) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (4097673209/4096000000:ℚ) (10006475318250,10006475318253) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw652,pw634,![pw657,pw658,pw659,pw660]⟩

private def pw661 := cornerPower (2-qHi) (2-qLo) (2048/2045:ℚ) (10006085959283,10006085959287) (by decide +kernel)

private def gap68Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (1023/1024:ℚ) pw661.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw661 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110001 : CornerCheck form profiles criticalQ box_111111111111111111110001 :=
  cornerCheck_sharp box_111111111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt147 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap68Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private theorem check_11111111111111111111000 : CornerCheck form profiles criticalQ box_11111111111111111111000 :=
  cornerCheck_split box_11111111111111111111000 false check_111111111111111111110000 check_111111111111111111110001

private def box_11111111111111111111001 : RayRectangle := box_1111111111111111111100.half true true

private def box_111111111111111111110010 : RayRectangle := box_11111111111111111111001.half false false

private def pw662 := cornerPower qLo qHi (2045777169/2048000000:ℚ) (9982802806614,9982802806617) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (2044222831/2048000000:ℚ) (9970783979423,9970783979427) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (2048222831/2048000000:ℚ) (10001724560634,10001724560637) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (2046222831/2048000000:ℚ) (9986249847470,9986249847473) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw591,pw652,![pw662,pw663,pw664,pw665]⟩

private def pw666 := cornerPower qLo qHi (4091803159/4096000000:ℚ) (9983765034450,9983765034453) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (4090196841/4096000000:ℚ) (9977553766502,9977553766505) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (4096196841/4096000000:ℚ) (10000761694307,10000761694310) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (4094196841/4096000000:ℚ) (9993023507336,9993023507339) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw634,pw652,![pw666,pw667,pw668,pw669]⟩

private theorem check_111111111111111111110010 : CornerCheck form profiles criticalQ box_111111111111111111110010 :=
  cornerCheck_sharp box_111111111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt150 pt147 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap65Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_111111111111111111110011 : RayRectangle := box_11111111111111111111001.half false true

private def box_1111111111111111111100110 : RayRectangle := box_111111111111111111110011.half true false

private def pw670 := cornerPower qLo qHi (4091/4096:ℚ) (9980659222148,9980659222151) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (8181881129/8192000000:ℚ) (9980429399505,9980429399508) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (8180118871/8192000000:ℚ) (9977022516788,9977022516791) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (8192118871/8192000000:ℚ) (10000229988862,10000229988865) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (8190118871/8192000000:ℚ) (9996360694980,9996360694983) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw634,pw670,![pw671,pw672,pw673,pw674]⟩

private def pw675 := cornerPower qLo qHi (8182378771/8192000000:ℚ) (9981391542905,9981391542908) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (8183621229/8192000000:ℚ) (9983793866506,9983793866509) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (8191621229/8192000000:ℚ) (9999267175642,9999267175645) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (8193621229/8192000000:ℚ) (10003136884644,10003136884647) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw652,pw670,![pw675,pw676,pw677,pw678]⟩

private def gap69Cap : ℚ := cornerBlendUpper qHi (2045/2048:ℚ) (4091/4096:ℚ) pw661.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((2045/2048:ℚ):ℝ) ((4091/4096:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw661 (B:=(2045/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111111111100110 :=
  cornerCheck_sharp box_1111111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt147 pt152 pt149 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap68Cap) (gy:=gap69Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) hp (by decide +kernel)

private def box_1111111111111111111100111 : RayRectangle := box_111111111111111111110011.half true true

private def pw679 := cornerPower qLo qHi (204602599/204800000:ℚ) (9984727296515,9984727296518) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (204597401/204800000:ℚ) (9984325249260,9984325249263) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (204797401/204800000:ℚ) (9999798862193,9999798862196) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw652,pw652,![pw679,pw680,pw681,pw681]⟩

private def pw682 := cornerPower (2-qHi) (2-qLo) (4096/4091:ℚ) (10005070755705,10005070755708) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (4091/4096:ℚ) (1023/1024:ℚ) pw682.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((4091/4096:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw682 (B:=(4091/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111111111100111 :=
  cornerCheck_sharp box_1111111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt152 pt151 pt153 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw23] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_111111111111111111110011 : CornerCheck form profiles criticalQ box_111111111111111111110011 :=
  cornerCheck_split box_111111111111111111110011 true check_1111111111111111111100110 check_1111111111111111111100111

private theorem check_11111111111111111111001 : CornerCheck form profiles criticalQ box_11111111111111111111001 :=
  cornerCheck_split box_11111111111111111111001 false check_111111111111111111110010 check_111111111111111111110011

private theorem check_1111111111111111111100 : CornerCheck form profiles criticalQ box_1111111111111111111100 :=
  cornerCheck_split box_1111111111111111111100 true check_11111111111111111111000 check_11111111111111111111001

private def box_1111111111111111111101 : RayRectangle := box_111111111111111111110.half false true

private def pw683 := cornerPower qLo qHi (2046274811/2048000000:ℚ) (9986651923326,9986651923329) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (2047725189/2048000000:ℚ) (9997873300609,9997873300612) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (2049725189/2048000000:ℚ) (10013354655680,10013354655684) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw107,pw652,![pw683,pw684,pw684,pw685]⟩

private def pw686 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap71Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw686.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw686 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap72Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw625.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw625 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111101 : CornerCheck form profiles criticalQ box_1111111111111111111101 :=
  cornerCheck_sharp box_1111111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt154 pt141 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw37,pw23] (by decide +kernel) (gx:=gap71Cap) (gy:=gap72Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) hp (by decide +kernel)

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_split box_111111111111111111110 false check_1111111111111111111100 check_1111111111111111111101

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw687 := cornerPower qLo qHi (2047751179/2048000000:ℚ) (9998074424119,9998074424122) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (2046248821/2048000000:ℚ) (9986450884651,9986450884654) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (2048248821/2048000000:ℚ) (10001925712733,10001925712736) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw652,pw107,![pw687,pw688,pw689,pw688]⟩

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt142 pt154 pt156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw37,pw23,pw37] (by decide +kernel) (gx:=gap72Cap) (gy:=gap71Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private theorem check_1111111111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_1111111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]

theorem verified (x y : ℝ) (hx : ((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) (hy : ((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) (j : Fin 8) :
    RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) (cornerShift 0 center x y) := by
  have hX : box_1111.horizontal.Contains x := hx
  have hY : box_1111.vertical.Contains y := hy
  have H := check_1111 x y hX hY
  have Hv := List.forall_iff_forall_mem.mp H (profiles.get j) (List.get_mem _ _)
  apply rayBudget_of_corner
  fin_cases j <;> exact Hv

end HlawkaHalfThinBandBox00110Chart0R1111
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, (((1/2:ℚ):ℝ)≤x ∧ x≤((1:ℚ):ℝ)) → (((1/2:ℚ):ℝ)≤y ∧ y≤((1:ℚ):ℝ)) →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (77/200:ℚ), (21/200:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (77/200:ℚ), (23/200:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (171/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (19/200:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (77/200:ℚ), (21/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1247401/10000000:ℚ), (40251179/100000000:ℚ), (47274811/100000000:ℚ)], ![(1247401/10000000:ℚ), (39251179/100000000:ℚ), (48274811/100000000:ℚ)], ![(922401/10000000:ℚ), (43501179/100000000:ℚ), (47274811/100000000:ℚ)], ![(822401/10000000:ℚ), (43501179/100000000:ℚ), (48274811/100000000:ℚ)], ![(23/200:ℚ), (81/200:ℚ), (12/25:ℚ)], ![(23/200:ℚ), (79/200:ℚ), (49/100:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox00110Chart0R1111.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox00110Chart0R1111.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

