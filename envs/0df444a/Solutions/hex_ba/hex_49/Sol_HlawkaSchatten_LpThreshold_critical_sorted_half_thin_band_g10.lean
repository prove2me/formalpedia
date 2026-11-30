-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:44.048316+00:00
-- url     : https://prove2.me/submissions/e6dc8e78-f768-450d-9b54-6693b15ff580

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

namespace HlawkaHalfThinBandBox1101Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(952307/1000000:ℚ), (42267/250000:ℚ), (-971/8000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(16077307/100000000:ℚ), (10261017/25000000:ℚ), (343029/800000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(14077307/100000000:ℚ), (10261017/25000000:ℚ), (359029/800000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(13952307/100000000:ℚ), (10792267/25000000:ℚ), (343029/800000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(9952307/100000000:ℚ), (11292267/25000000:ℚ), (359029/800000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)] ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)] ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)] ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)] ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)]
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

private def diagRadius : ℚ := (1/256:ℚ)

private theorem hd₀ : 0≤diagRadius := by norm_num [diagRadius]

private theorem hd₁ : diagRadius<1 := by norm_num [diagRadius]

private theorem diagSound : profiles.Forall (fun p => form.DiagonalValid p diagRadius) := by decide +kernel

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def box_00000 : RayRectangle := box_0000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (952307/1000000:ℚ) (9254699117799,9254699117807) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (1047693/1000000:ℚ) (10766392246588,10766392246597) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2687853/4000000:ℚ) (5325361898137,5325361898163) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (3312147/4000000:ℚ) (7415009440174,7415009440192) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4687853/4000000:ℚ) (12859559593530,12859559593554) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1696881/2000000:ℚ) (7706684531113,7706684531130) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (1803119/2000000:ℚ) (8485311736468,8485311736480) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (2196881/2000000:ℚ) (11604576138303,11604576138317) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw9,pw8,pw10]⟩

private def pw11 := cornerPower qLo qHi (2272387/4000000:ℚ) (4081018485886,4081018485913) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2727613/4000000:ℚ) (5450756864502,5450756864527) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (4272387/4000000:ℚ) (11100606759306,11100606759317) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (3272387/4000000:ℚ) (7274424948487,7274424948505) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def pw15 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) pw16.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw19 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw21 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw22 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_00000 : CornerCheck form profiles criticalQ box_00000 :=
  cornerCheck_sharp box_00000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw20,pw21,pw22] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00001 : RayRectangle := box_0000.half false true

private def pw23 := cornerPower qLo qHi (372287/500000:ℚ) (6265832375402,6265832375425) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (377713/500000:ℚ) (6411191862208,6411191862230) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (622287/500000:ℚ) (14145043402713,14145043402749) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw23,pw24,pw23,pw25]⟩

private def pw26 := cornerPower qLo qHi (1856921/4000000:ℚ) (2963363954297,2963363954324) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (2143079/4000000:ℚ) (3719123441099,3719123441127) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (3856921/4000000:ℚ) (9439023890930,9439023890937) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw26,pw27,pw28,pw28]⟩

private def gap2Cap : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) pw18.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw31 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (4/5:ℚ) (9115462537310,9115462537334) (by decide +kernel)

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_sharp box_00001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw30,pw31,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def pw33 := cornerPower qLo qHi (4254331/8000000:ℚ) (3675447537376,3675447537403) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5745669/8000000:ℚ) (5917831801002,5917831801026) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (10254331/8000000:ℚ) (14821305142683,14821305142725) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw33,pw34,pw35,pw33]⟩

private def pw36 := cornerPower qLo qHi (2592467/8000000:ℚ) (1676317204610,1676317204633) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3407533/8000000:ℚ) (2585435938333,2585435938359) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (8592467/8000000:ℚ) (11198968822725,11198968822737) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (6592467/8000000:ℚ) (7358622870383,7358622870401) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw36,pw37,pw38,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw40.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (64/83:ℚ) (8977244369436,8977244369464) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_sharp box_00010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt5 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw42,pw43,pw44] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_00011 : RayRectangle := box_0001.half true true

private def pw45 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (783239/2000000:ℚ) (2263107565268,2263107565293) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1216761/2000000:ℚ) (4549104577156,4549104577183) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2783239/2000000:ℚ) (16883971855257,16883971855319) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw46,pw47,pw48,pw46]⟩

private def pw49 := cornerPower qLo qHi (367773/2000000:ℚ) (682871654641,682871654656) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (632227/2000000:ℚ) (1611647204246,1611647204269) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (2367773/2000000:ℚ) (13067536118119,13067536118146) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1367773/2000000:ℚ) (5475904643398,5475904643423) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw49,pw50,pw51,pw52]⟩

private def gap4Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_sharp box_00011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw42] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def pw56 := cornerPower qLo qHi (256283/400000:ℚ) (4938135987559,4938135987585) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (243717/400000:ℚ) (4559917791187,4559917791214) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (556283/400000:ℚ) (16866437706630,16866437706693) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw56,pw57,pw56,pw58]⟩

private def pw59 := cornerPower qLo qHi (288291/800000:ℚ) (1983587037615,1983587037639) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (311709/800000:ℚ) (2244969408967,2244969408992) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (688291/800000:ℚ) (7879045055122,7879045055138) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (888291/800000:ℚ) (11804857688383,11804857688399) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw16,pw63,pw44,pw55] (by decide +kernel) (gx:=gap3Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half false true

private def pw64 := cornerPower qLo qHi (536841/1000000:ℚ) (3730916489020,3730916489048) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (463159/1000000:ℚ) (2952532966284,2952532966311) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1536841/1000000:ℚ) (19760588233625,19760588233718) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (1025989/4000000:ℚ) (1157226204795,1157226204814) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (974011/4000000:ℚ) (1065691839182,1065691839201) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (3025989/4000000:ℚ) (6425607595126,6425607595149) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (5025989/4000000:ℚ) (14360426094914,14360426094952) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw45,pw3,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw72 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw73 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (64/99:ℚ) (8343897857676,8343897857718) (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_sharp box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw72,pw73,pw74] (by decide +kernel) (gx:=gap4Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw75 := cornerPower qLo qHi (352307/1600000:ℚ) (908583171178,908583171196) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (447693/1600000:ℚ) (1328294430181,1328294430202) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (1552307/1600000:ℚ) (9531688512449,9531688512455) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw75,pw76,pw77,pw77]⟩

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_sharp box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt7 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw53,pw31,pw79] (by decide +kernel) (gx:=gap3Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw80 := cornerPower qLo qHi (4063559/16000000:ℚ) (1139223829522,1139223829542) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (5936441/16000000:ℚ) (2077422980608,2077422980633) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (18063559/16000000:ℚ) (12119958064799,12119958064818) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (12063559/16000000:ℚ) (6391650492534,6391650492556) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw80,pw81,pw82,pw83]⟩

private def pw84 := cornerPower qLo qHi (480339/3200000:ℚ) (495018591887,495018591900) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (719661/3200000:ℚ) (939527321524,939527321542) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (3280339/3200000:ℚ) (10400831565819,10400831565824) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2880339/3200000:ℚ) (8463638627237,8463638627249) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw89 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw89.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_sharp box_0011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt14 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw91,pw92,pw93] (by decide +kernel) (gx:=gap3Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw94 := cornerPower qLo qHi (4001/50000:ℚ) (182646277924,182646277932) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (8499/50000:ℚ) (602850203706,602850203721) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (54001/50000:ℚ) (11297650775099,11297650775111) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (41501/50000:ℚ) (7443177866116,7443177866134) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw17,pw45,![pw94,pw95,pw96,pw97]⟩

private def gap6Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private def pw99 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_sharp box_0011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt9 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw99,pw21,pw30] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw100 := cornerPower qLo qHi (616861/2000000:ℚ) (1550006449021,1550006449043) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (633139/2000000:ℚ) (1615333531848,1615333531870) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1616861/2000000:ℚ) (7138667052396,7138667052415) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (2366861/2000000:ℚ) (13059559504715,13059559504741) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw100,pw101,pw102,pw103]⟩

private def pw104 := cornerPower qLo qHi (1346069/8000000:ℚ) (593202676888,593202676902) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1653931/8000000:ℚ) (822201189125,822201189142) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (7346069/8000000:ℚ) (8735764939014,8735764939025) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8346069/8000000:ℚ) (10694256706239,10694256706247) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw104,pw105,pw106,pw107]⟩

private def pw108 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_sharp box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw108,pw93,pw21] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw109 := cornerPower qLo qHi (930603/8000000:ℚ) (330467730265,330467730275) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1069397/8000000:ℚ) (411927130929,411927130941) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (6930603/8000000:ℚ) (7965751935690,7965751935705) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (8930603/8000000:ℚ) (11905472074778,11905472074794) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/81:ℚ) (9068585876957,9068585876983) (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_sharp box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt13 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw90,pw114,pw115] (by decide +kernel) (gx:=gap6Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw116 := cornerPower qLo qHi (1570763/16000000:ℚ) (252547473132,252547473141) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (2429237/16000000:ℚ) (504046145088,504046145101) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (15570763/16000000:ℚ) (9578146006779,9578146006784) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw116,pw117,pw118,pw118]⟩

private def pw119 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private def pw120 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw122 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_sharp box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw120,pw121,pw122] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def pw123 := cornerPower qLo qHi (112347/4000000:ℚ) (34748258169,34748258173) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (387653/4000000:ℚ) (247431686462,247431686471) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (4112347/4000000:ℚ) (10448807342909,10448807342915) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (3612347/4000000:ℚ) (8508105582373,8508105582385) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw128 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_sharp box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw119,pw128,pw93] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw129 := cornerPower qLo qHi (739831/16000000:ℚ) (76576399131,76576399137) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1260169/16000000:ℚ) (178111044357,178111044365) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (14739831/16000000:ℚ) (8780753440739,8780753440750) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (16739831/16000000:ℚ) (10742726917005,10742726917013) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_sharp box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt21 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw134,pw93,pw79] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw135 := cornerPower qLo qHi (2020151/32000000:ℚ) (125434109150,125434109157) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (3979849/32000000:ℚ) (367417454935,367417454947) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (32020151/32000000:ℚ) (10009982644160,10009982644163) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (30020151/32000000:ℚ) (9037279773027,9037279773036) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw88,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (1155297/16000000:ℚ) (155196548464,155196548472) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1844703/16000000:ℚ) (325835529639,325835529650) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (15155297/16000000:ℚ) (9176252739930,9176252739938) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (16155297/16000000:ℚ) (10154273586607,10154273586611) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw88,pw15,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (1189219/32000000:ℚ) (54160282298,54160282303) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2810781/32000000:ℚ) (211722837259,211722837268) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (31189219/32000000:ℚ) (9601406003322,9601406003328) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw143,pw144,pw145,pw145]⟩

private def pw146 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap7Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw147.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw148 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw149 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_sharp box_0011111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw127,pw149,pw149] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw150 := cornerPower qLo qHi (16961/8000000:ℚ) (578606334,578606337) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (483039/8000000:ℚ) (116885292471,116885292478) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (8016961/8000000:ℚ) (10033624017338,10033624017341) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (7516961/8000000:ℚ) (9060046478958,9060046478967) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw88,pw45,![pw150,pw151,pw152,pw153]⟩

private def gap8Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw154 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_sharp box_0011111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt22 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw89,pw121,pw93] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw155 := cornerPower qLo qHi (358287/32000000:ℚ) (8088475187,8088475191) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1641713/32000000:ℚ) (90288361930,90288361936) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (30358287/32000000:ℚ) (9199147934074,9199147934082) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (32358287/32000000:ℚ) (10178040072318,10178040072323) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw45,pw88,![pw155,pw156,pw157,pw158]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_sharp box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw89,pw93,pw122] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw159 := cornerPower qLo qHi (773753/32000000:ℚ) (27405177667,27405177671) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (2226247/32000000:ℚ) (146313516412,146313516419) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (30773753/32000000:ℚ) (9399482759519,9399482759526) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (31773753/32000000:ℚ) (9888171641571,9888171641575) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw146,pw88,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (173811/16000000:ℚ) (7710205117,7710205121) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (673811/16000000:ℚ) (66031976032,66031976037) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (15826189/16000000:ℚ) (9828370432807,9828370432811) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (15326189/16000000:ℚ) (9340791940403,9340791940411) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw146,pw45,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw168 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw168.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw169 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private def pw170 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw171 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_sharp box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt27 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw170,pw149,pw171] (by decide +kernel) (gx:=gap9Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def pw172 := cornerPower qLo qHi (47693/2000000:ℚ) (26808894701,26808894705) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (1952307/2000000:ℚ) (9624686815142,9624686815148) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw45,pw45,![pw172,pw172,pw173,pw173]⟩

private def gap10Cap : ℚ := 4*(pw167.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw167 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_sharp box_00111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt28 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw168,pw154,pw171,pw149] (by decide +kernel) (gx:=gap10Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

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

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw174 := cornerPower qLo qHi (445103/4000000:ℚ) (308021193655,308021193665) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1554897/4000000:ℚ) (2236646648636,2236646648661) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (6445103/4000000:ℚ) (21298865778030,21298865778141) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw174,pw175,pw176,pw174]⟩

private def pw177 := cornerPower qLo qHi (385829/4000000:ℚ) (245588974241,245588974250) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (5614171/4000000:ℚ) (17113826577704,17113826577769) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (1614171/4000000:ℚ) (2373284016602,2373284016628) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw177,pw177,pw178,pw179]⟩

private def gap11Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw180 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw181 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_sharp box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt32 pt9 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw180,pw72,pw181,pw41] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw182 := cornerPower qLo qHi (349717/8000000:ℚ) (70055846590,70055846596) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (1650283/8000000:ℚ) (819328727803,819328727820) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (10349717/8000000:ℚ) (15040414638726,15040414638770) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (4349717/8000000:ℚ) (3806913264327,3806913264355) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (96243/1600000:ℚ) (116186511082,116186511088) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (1903757/1600000:ℚ) (13171985533618,13171985533646) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (1103757/1600000:ℚ) (5551755423002,5551755423027) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw186,pw186,pw187,pw188]⟩

private def gap12Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw190 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_010100 : CornerCheck form profiles criticalQ box_010100 :=
  cornerCheck_sharp box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt34 pt17 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw90,pw43,pw190] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw191 := cornerPower qLo qHi (31789/3200000:ℚ) (6691465200,6691465204) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (368211/3200000:ℚ) (324814838206,324814838217) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3631789/3200000:ℚ) (12221552792966,12221552792985) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2431789/3200000:ℚ) (6471937136995,6471937137017) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw191,pw192,pw193,pw194]⟩

private def pw195 := cornerPower qLo qHi (671987/16000000:ℚ) (65748891651,65748891656) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (17328013/16000000:ℚ) (11347111480030,11347111480043) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (13328013/16000000:ℚ) (7485588932905,7485588932923) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw195,pw195,pw196,pw197]⟩

private def gap13Cap : ℚ := 4*(pw88.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw88 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01010100 : CornerCheck form profiles criticalQ box_01010100 :=
  cornerCheck_sharp box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt36 pt22 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw133,pw92,pw30] (by decide +kernel) (gx:=gap5Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half false false

private def pw198 := cornerPower qLo qHi (1087453/16000000:ℚ) (141001668395,141001668402) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (87453/16000000:ℚ) (2595778209,2595778212) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (16912547/16000000:ℚ) (10918933357765,10918933357774) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (13912547/16000000:ℚ) (8012566292887,8012566292902) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw88,pw15,![pw198,pw199,pw200,pw201]⟩

private theorem check_010101010 : CornerCheck form profiles criticalQ box_010101010 :=
  cornerCheck_sharp box_010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt37 pt27 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw148,pw128,pw19] (by decide +kernel) (gx:=gap7Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_010101011 : RayRectangle := box_01010101.half false true

private def box_0101010110 : RayRectangle := box_010101011.half true false

private def pw202 := cornerPower qLo qHi (1053531/32000000:ℚ) (44698080985,44698080989) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (32946469/32000000:ℚ) (10472825776588,10472825776594) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (28946469/32000000:ℚ) (8530371294434,8530371294447) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw202,pw202,pw203,pw204]⟩

private def pw205 := cornerPower qLo qHi (1884463/32000000:ℚ) (112345524607,112345524614) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (115537/32000000:ℚ) (1345370174,1345370177) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (32115537/32000000:ℚ) (10057285967165,10057285967169) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (30115537/32000000:ℚ) (9082834318914,9082834318923) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw45,pw88,![pw205,pw206,pw207,pw208]⟩

private def gap14Cap : ℚ := 4*(pw146.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw146 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010110 : CornerCheck form profiles criticalQ box_0101010110 :=
  cornerCheck_sharp box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt39 pt31 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw147,pw121,pw93] (by decide +kernel) (gx:=gap8Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0101010111 : RayRectangle := box_010101011.half true true

private def pw209 := cornerPower qLo qHi (1502919/16000000:ℚ) (235478484619,235478484628) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (497081/16000000:ℚ) (40772131738,40772131743) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (16497081/16000000:ℚ) (10496864557364,10496864557370) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (14497081/16000000:ℚ) (8552658476549,8552658476561) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw45,pw15,![pw209,pw210,pw211,pw212]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw147.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw147 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101010111 : CornerCheck form profiles criticalQ box_0101010111 :=
  cornerCheck_sharp box_0101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt38 pt40 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw148,pw169,pw20,pw19] (by decide +kernel) (gx:=gap8Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_010101011 : CornerCheck form profiles criticalQ box_010101011 :=
  cornerCheck_split box_010101011 true check_0101010110 check_0101010111

private theorem check_01010101 : CornerCheck form profiles criticalQ box_01010101 :=
  cornerCheck_split box_01010101 false check_010101010 check_010101011

private theorem check_0101010 : CornerCheck form profiles criticalQ box_0101010 :=
  cornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def pw213 := cornerPower qLo qHi (1312147/8000000:ℚ) (569684051148,569684051162) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (687853/8000000:ℚ) (204678823655,204678823663) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (8687853/8000000:ℚ) (11396651882379,11396651882392) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (6687853/8000000:ℚ) (7528088868988,7528088869005) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw45,pw17,![pw213,pw214,pw215,pw216]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw89.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw89 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw217 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_0101011 : CornerCheck form profiles criticalQ box_0101011 :=
  cornerCheck_sharp box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt35 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw89,pw217,pw30] (by decide +kernel) (gx:=gap4Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_010101 : CornerCheck form profiles criticalQ box_010101 :=
  cornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : CornerCheck form profiles criticalQ box_01010 :=
  cornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def pw218 := cornerPower qLo qHi (1216761/4000000:ℚ) (1516368192384,1516368192406) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (783239/4000000:ℚ) (754369188421,754369188437) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4783239/4000000:ℚ) (13276741529982,13276741530010) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (2783239/4000000:ℚ) (5627990618436,5627990618461) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw45,pw3,![pw218,pw219,pw220,pw221]⟩

private def gap17Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw40.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01011 : CornerCheck form profiles criticalQ box_01011 :=
  cornerCheck_sharp box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw134,pw55,pw190] (by decide +kernel) (gx:=gap17Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def pw222 := cornerPower qLo qHi (42267/250000:ℚ) (597731701995,597731702009) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (457733/250000:ℚ) (26081082380117,26081082380288) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw222,pw222,pw223,pw222]⟩

private def pw224 := cornerPower qLo qHi (292267/500000:ℚ) (4269747979082,4269747979109) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (207733/500000:ℚ) (2485381459658,2485381459684) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (707733/500000:ℚ) (17344826374507,17344826374574) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw45,pw0,![pw224,pw225,pw226,pw225]⟩

private def gap19Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw18.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw227 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw228 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw229 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private def pw230 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_011 : CornerCheck form profiles criticalQ box_011 :=
  cornerCheck_sharp box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt44 pt43 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw228,pw229,pw230] (by decide +kernel) (gx:=gap19Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_01 : CornerCheck form profiles criticalQ box_01 :=
  cornerCheck_split box_01 true check_010 check_011

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw231 := cornerPower qLo qHi (82277/250000:ℚ) (1717906511261,1717906511284) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (42723/250000:ℚ) (607984795233,607984795248) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (457277/250000:ℚ) (26039913349280,26039913349451) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw231,pw232,pw231,pw233]⟩

private def pw234 := cornerPower qLo qHi (195057/4000000:ℚ) (83308660300,83308660305) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (2195057/4000000:ℚ) (3863102959608,3863102959636) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (6195057/4000000:ℚ) (20004126877654,20004126877751) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw234,pw234,pw235,pw236]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw78,pw63,pw229] (by decide +kernel) (gx:=gap11Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw237 := cornerPower qLo qHi (610523/4000000:ℚ) (508280260104,508280260118) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (389477/4000000:ℚ) (249279477542,249279477551) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (2610523/4000000:ℚ) (5084578877635,5084578877661) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (5610523/4000000:ℚ) (17096204676641,17096204676705) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw237,pw238,pw239,pw240]⟩

private def pw241 := cornerPower qLo qHi (99671/8000000:ℚ) (9580879133,9580879136) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (6099671/8000000:ℚ) (6506050782027,6506050782049) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (10099671/8000000:ℚ) (14468567322629,14468567322668) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw241,pw241,pw242,pw243]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_sharp box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt20 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw40,pw73,pw55] (by decide +kernel) (gx:=gap12Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw244 := cornerPower qLo qHi (515137/8000000:ℚ) (129432872172,129432872179) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (484863/8000000:ℚ) (117585619088,117585619095) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (6515137/8000000:ℚ) (7222283715330,7222283715349) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (9515137/8000000:ℚ) (13163985443802,13163985443829) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw244,pw245,pw246,pw247]⟩

private def pw248 := cornerPower qLo qHi (91101/16000000:ℚ) (2769479670,2769479674) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (13908899/16000000:ℚ) (8009236589842,8009236589857) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (17908899/16000000:ℚ) (11955897363511,11955897363528) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw248,pw248,pw249,pw250]⟩

private def pw251 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_sharp box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw251,pw114,pw217] (by decide +kernel) (gx:=gap13Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw252 := cornerPower qLo qHi (64873/3200000:ℚ) (20726319342,20726319346) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (135127/3200000:ℚ) (66315509029,66315509034) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (2864873/3200000:ℚ) (8391722315032,8391722315045) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (3464873/3200000:ℚ) (11343325453661,11343325453674) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw88,pw15,![pw252,pw253,pw254,pw255]⟩

private def pw256 := cornerPower qLo qHi (94529/6400000:ℚ) (12547118907,12547118911) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (5905471/6400000:ℚ) (8803279660797,8803279660807) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (6705471/6400000:ℚ) (10766992346332,10766992346340) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw256,pw256,pw257,pw258]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_sharp box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt28 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw169,pw170,pw19,pw128] (by decide +kernel) (gx:=gap14Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def pw259 := cornerPower qLo qHi (79701/1600000:ℚ) (86166559457,86166559463) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (20299/1600000:ℚ) (9860257583,9860257586) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (1520299/1600000:ℚ) (9222064178088,9222064178096) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1620299/1600000:ℚ) (10201827057822,10201827057826) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw88,pw45,![pw259,pw260,pw261,pw262]⟩

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_sharp box_1001010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt31 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw147,pw93,pw20] (by decide +kernel) (gx:=gap14Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw263 := cornerPower qLo qHi (303119/4000000:ℚ) (167545893365,167545893373) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (196881/4000000:ℚ) (84546764204,84546764210) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (3696881/4000000:ℚ) (8825827174585,8825827174595) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (4196881/4000000:ℚ) (10791277975695,10791277975704) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw45,![pw263,pw264,pw265,pw266]⟩

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_sharp box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt54 pt51 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw147,pw19,pw79] (by decide +kernel) (gx:=gap15Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def pw267 := cornerPower qLo qHi (127713/1000000:ℚ) (383191758227,383191758238) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (122287/1000000:ℚ) (357710743140,357710743151) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (872287/1000000:ℚ) (8052808553628,8052808553643) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (1122287/1000000:ℚ) (12006401266418,12006401266435) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw17,pw45,![pw267,pw268,pw269,pw270]⟩

private def pw271 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_sharp box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt55 pt49 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw251,pw89,pw271,pw115] (by decide +kernel) (gx:=gap16Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def pw272 := cornerPower qLo qHi (463159/2000000:ℚ) (984177655427,984177655445) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (536841/2000000:ℚ) (1243638829672,1243638829692) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1536841/2000000:ℚ) (6586862744569,6586862744590) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (2536841/2000000:ℚ) (14577007685771,14577007685811) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw45,![pw272,pw273,pw274,pw275]⟩

private def pw276 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt56 pt47 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw119,pw120,pw73,pw276] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw277 := cornerPower qLo qHi (971/8000:ℚ) (353491678441,353491678452) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (16971/8000:ℚ) (32936420959431,32936420959698) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw277,pw277,pw277,pw278]⟩

private def pw279 := cornerPower qLo qHi (7029/16000:ℚ) (2715247918135,2715247918162) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (8971/16000:ℚ) (3996980303294,3996980303322) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (24971/16000:ℚ) (20248764746558,20248764746657) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw0,pw45,![pw279,pw280,pw280,pw281]⟩

private def pw282 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw283 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw284 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw285 := cornerPower (2-qHi) (2-qLo) (8/17:ℚ) (7313643154065,7313643154127) (by decide +kernel)

private theorem check_101 : CornerCheck form profiles criticalQ box_101 :=
  cornerCheck_sharp box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw283,pw284,pw285] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def pw286 := cornerPower qLo qHi (2647551/64000000:ℚ) (64189631994,64189631999) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (647551/64000000:ℚ) (6888882930,6888882934) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (63352449/64000000:ℚ) (9840108983707,9840108983711) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (61352449/64000000:ℚ) (9352312191920,9352312191928) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw45,pw146,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower qLo qHi (589277/16000000:ℚ) (53392466821,53392466826) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (89277/16000000:ℚ) (2682109933,2682109936) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (15410723/16000000:ℚ) (9422581797752,9422581797759) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (15910723/16000000:ℚ) (9911706505772,9911706505776) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw146,pw45,![pw290,pw291,pw292,pw293]⟩

private def pw294 := cornerPower qLo qHi (3478483/64000000:ℚ) (98936180023,98936180029) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (521517/64000000:ℚ) (4888252132,4888252135) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (62521517/64000000:ℚ) (9636335022656,9636335022661) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw146,pw146,![pw294,pw295,pw296,pw296]⟩

private def gap21Cap : ℚ := 4*(pw167.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw167 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000000 : CornerCheck form profiles criticalQ box_110000000000 :=
  cornerCheck_sharp box_110000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt60 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw147,pw168,pw171,pw171] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw297 := cornerPower qLo qHi (861883/12800000:ℚ) (138931817463,138931817470) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (338117/12800000:ℚ) (31528447303,31528447307) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (12338117/12800000:ℚ) (9434139161959,9434139161966) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (12738117/12800000:ℚ) (9923481679660,9923481679664) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw88,pw146,![pw297,pw298,pw299,pw300]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw168.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw168 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110000000001 : CornerCheck form profiles criticalQ box_110000000001 :=
  cornerCheck_sharp box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt62 pt54 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw154,pw168,pw93,pw149] (by decide +kernel) (gx:=gap22Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw301 := cornerPower qLo qHi (543079/6400000:ℚ) (200448488207,200448488215) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (256921/6400000:ℚ) (61205362771,61205362776) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (6256921/6400000:ℚ) (9647988429042,9647988429048) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw88,pw88,![pw301,pw302,pw303,pw303]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_sharp box_11000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt40 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw170,pw169,pw149,pw171] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw304 := cornerPower qLo qHi (383677/3200000:ℚ) (346702973706,346702973717) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (216323/3200000:ℚ) (139803786862,139803786869) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (3216323/3200000:ℚ) (10080968480953,10080968480957) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (3016323/3200000:ℚ) (9105643278997,9105643279005) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw88,pw15,![pw304,pw305,pw306,pw307]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_sharp box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt41 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw154,pw121,pw93] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw308 := cornerPower qLo qHi (3546327/32000000:ℚ) (306035969827,306035969837) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (2453673/32000000:ℚ) (170701977679,170701977687) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (30453673/32000000:ℚ) (9245001458263,9245001458271) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (32453673/32000000:ℚ) (10225634530591,10225634530595) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw15,pw88,![pw308,pw309,pw310,pw311]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_sharp box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt64 pt55 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw89,pw154,pw93,pw20] (by decide +kernel) (gx:=gap15Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw312 := cornerPower qLo qHi (2333851/16000000:ℚ) (473039147438,473039147450) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (1666149/16000000:ℚ) (277282906904,277282906913) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (15666149/16000000:ℚ) (9671310831855,9671310831860) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw312,pw313,pw314,pw314]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_sharp box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw127,pw148,pw149,pw149] (by decide +kernel) (gx:=gap15Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw315 := cornerPower qLo qHi (37997/200000:ℚ) (719113031445,719113031461) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (24503/200000:ℚ) (358768393778,358768393789) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (212003/200000:ℚ) (10967776404504,10967776404514) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (174503/200000:ℚ) (8056144929807,8056144929822) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw88,pw17,![pw315,pw316,pw317,pw318]⟩

private def pw319 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_sharp box_110000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw319,pw89,pw128,pw19] (by decide +kernel) (gx:=gap14Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw320 := cornerPower qLo qHi (1727613/8000000:ℚ) (881008251919,881008251936) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (1272387/8000000:ℚ) (542567507205,542567507219) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (8272387/8000000:ℚ) (10545003111386,10545003111393) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (7272387/8000000:ℚ) (8597297192309,8597297192321) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw15,pw17,![pw320,pw321,pw322,pw323]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_sharp box_110000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt68 pt67 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw134,pw133,pw20,pw93] (by decide +kernel) (gx:=gap15Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def box_110000100 : RayRectangle := box_11000010.half true false

private def pw324 := cornerPower qLo qHi (5208191/32000000:ℚ) (562750114443,562750114457) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (4791809/32000000:ℚ) (493128285287,493128285300) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (28791809/32000000:ℚ) (8458245663721,8458245663734) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (34791809/32000000:ℚ) (11417656778742,11417656778756) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw17,pw88,![pw324,pw325,pw326,pw327]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_sharp box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt66 pt56 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw133,pw127,pw19,pw79] (by decide +kernel) (gx:=gap16Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half true true

private def pw328 := cornerPower qLo qHi (3164783/16000000:ℚ) (766551537084,766551537100) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (2835217/16000000:ℚ) (643942814875,643942814890) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (14835217/16000000:ℚ) (8870986026354,8870986026364) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (16835217/16000000:ℚ) (10839909786900,10839909786909) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw17,pw15,![pw328,pw329,pw330,pw331]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_sharp box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw319,pw189,pw93,pw128] (by decide +kernel) (gx:=gap16Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 true check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw332 := cornerPower qLo qHi (2143079/8000000:ℚ) (1239707813698,1239707813719) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (1856921/8000000:ℚ) (987787984764,987787984783) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (7856921/8000000:ℚ) (9718017951689,9718017951694) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw17,pw17,![pw332,pw333,pw334,pw334]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw120,pw119,pw122,pw20] (by decide +kernel) (gx:=gap16Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw335 := cornerPower qLo qHi (712247/2000000:ℚ) (1946721466843,1946721466867) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (537753/2000000:ℚ) (1246989086588,1246989086609) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (2287753/2000000:ℚ) (12374530896419,12374530896440) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (1537753/2000000:ℚ) (6593059136381,6593059136402) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw335,pw336,pw337,pw338]⟩

private def pw339 := cornerPower (2-qHi) (2-qLo) (64/23:ℚ) (15292000512090,15292000512260) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt69 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw339,pw120,pw217,pw114] (by decide +kernel) (gx:=gap13Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw340 := cornerPower qLo qHi (1632227/4000000:ℚ) (2415498072330,2415498072356) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1367773/4000000:ℚ) (1825301547798,1825301547822) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (4367773/4000000:ℚ) (11495971416227,11495971416241) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3367773/4000000:ℚ) (7613354823087,7613354823104) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw17,pw3,![pw340,pw341,pw342,pw343]⟩

private def pw344 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw345 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt73 pt72 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw228,pw344,pw345,pw93] (by decide +kernel) (gx:=gap16Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw346 := cornerPower qLo qHi (4826647/16000000:ℚ) (1496468301474,1496468301497) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (5173353/16000000:ℚ) (1670386666166,1670386666189) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (13173353/16000000:ℚ) (7348381170622,7348381170641) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (19173353/16000000:ℚ) (13321199084202,13321199084230) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw346,pw347,pw348,pw349]⟩

private def pw350 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_sharp box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt56 pt71 pt57 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw113,pw90,pw271,pw350] (by decide +kernel) (gx:=gap18Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw351 := cornerPower qLo qHi (2974011/8000000:ℚ) (2083850027845,2083850027870) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (3025989/8000000:ℚ) (2141869198374,2141869198399) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (7025989/8000000:ℚ) (8140213914883,8140213914897) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (9025989/8000000:ℚ) (12107644568168,12107644568187) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw351,pw352,pw353,pw354]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_sharp box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt72 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw108,pw93,pw217] (by decide +kernel) (gx:=gap18Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half false false

private def box_11001100 : RayRectangle := box_1100110.half true false

private def pw355 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (5407533/16000000:ℚ) (1791806847800,1791806847823) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (4592467/16000000:ℚ) (1383034886232,1383034886254) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (16592467/16000000:ℚ) (10593222907578,10593222907585) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (14592467/16000000:ℚ) (8642021612745,8642021612757) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw17,pw355,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (511709/1600000:ℚ) (1641685401074,1641685401097) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (488291/1600000:ℚ) (1524210421596,1524210421618) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (1488291/1600000:ℚ) (8916229882367,8916229882376) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1688291/1600000:ℚ) (10888622255595,10888622255605) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw355,pw17,![pw360,pw361,pw362,pw363]⟩

private def pw364 := cornerPower qLo qHi (1247693/3200000:ℚ) (2247415587770,2247415587795) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (1152307/3200000:ℚ) (1981251076661,1981251076686) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (3152307/3200000:ℚ) (9764808069868,9764808069872) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw355,pw355,![pw364,pw365,pw366,pw366]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw40.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001100 : CornerCheck form profiles criticalQ box_11001100 :=
  cornerCheck_sharp box_11001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw108,pw99,pw122,pw20] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11001101 : RayRectangle := box_1100110.half true true

private def pw367 := cornerPower qLo qHi (45999/100000:ℚ) (2920578242200,2920578242227) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (41501/100000:ℚ) (2481059288704,2481059288730) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (104001/100000:ℚ) (10641523848938,10641523848945) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (91501/100000:ℚ) (8686831621488,8686831621499) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw355,pw3,![pw367,pw368,pw369,pw370]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw99.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11001101 : CornerCheck form profiles criticalQ box_11001101 :=
  cornerCheck_sharp box_11001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt74 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw228,pw128,pw171] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_split box_1100110 true check_11001100 check_11001101

private def box_1100111 : RayRectangle := box_110011.half false true

private def box_11001110 : RayRectangle := box_1100111.half true false

private def pw371 := cornerPower qLo qHi (7069397/16000000:ℚ) (2740022873803,2740022873830) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (6930603/16000000:ℚ) (2655250645228,2655250645255) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (14930603/16000000:ℚ) (8961558629460,8961558629470) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (16930603/16000000:ℚ) (10937415287135,10937415287144) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw3,pw355,![pw371,pw372,pw373,pw374]⟩

private theorem check_11001110 : CornerCheck form profiles criticalQ box_11001110 :=
  cornerCheck_sharp box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt79 pt76 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw282,pw91,pw171,pw92] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11001111 : RayRectangle := box_1100111.half true true

private def box_110011110 : RayRectangle := box_11001111.half false false

private def pw375 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (6653931/16000000:ℚ) (2489219592839,2489219592866) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (6346069/16000000:ℚ) (2309165071009,2309165071035) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (15346069/16000000:ℚ) (9360002923829,9360002923836) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (16346069/16000000:ℚ) (10344978766776,10344978766781) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw375,pw355,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (3887653/8000000:ℚ) (3186168951990,3186168952017) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (3612347/8000000:ℚ) (2836035194122,2836035194149) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8112347/8000000:ℚ) (10223494699681,10223494699685) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (7612347/8000000:ℚ) (9242939787804,9242939787812) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw375,pw3,![pw380,pw381,pw382,pw383]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) pw99.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw99 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110011110 : CornerCheck form profiles criticalQ box_110011110 :=
  cornerCheck_sharp box_110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt82 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw282,pw122,pw121] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110011111 : RayRectangle := box_11001111.half false true

private def pw384 := cornerPower qLo qHi (2047693/4000000:ℚ) (3460195195137,3460195195165) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (1952307/4000000:ℚ) (3208228938379,3208228938406) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (3952307/4000000:ℚ) (9811681082063,9811681082068) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw384,pw385,pw386,pw386]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) pw91.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw387 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_110011111 : CornerCheck form profiles criticalQ box_110011111 :=
  cornerCheck_sharp box_110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw387,pw18,pw149,pw20] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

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

private def pw388 := cornerPower qLo qHi (1376801/2000000:ℚ) (5533301649315,5533301649340) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (1123199/2000000:ℚ) (4007289657963,4007289657990) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (2623199/2000000:ℚ) (15371298339167,15371298339214) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw388,pw389,pw390,pw389]⟩

private def pw391 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt45 pt74 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw230,pw283,pw391,pw190] (by decide +kernel) (gx:=gap12Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw392 := cornerPower qLo qHi (4385829/8000000:ℚ) (3857128394656,3857128394683) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (3614171/8000000:ℚ) (2838305216345,2838305216373) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (9614171/8000000:ℚ) (13381803471920,13381803471949) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (5614171/8000000:ℚ) (5704608859253,5704608859277) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw17,pw7,![pw392,pw393,pw394,pw395]⟩

private def pw396 := cornerPower qLo qHi (960259/1600000:ℚ) (4452087943477,4452087943504) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (839741/1600000:ℚ) (3599570788043,3599570788071) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (1839741/1600000:ℚ) (12476905984325,12476905984346) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (1239741/1600000:ℚ) (6674266752087,6674266752108) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw355,pw7,![pw396,pw397,pw398,pw399]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw18.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw400 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_sharp box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt86 pt80 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw400,pw217,pw114] (by decide +kernel) (gx:=gap23Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw401 := cornerPower qLo qHi (5216761/8000000:ℚ) (5077966418320,5077966418346) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (4783239/8000000:ℚ) (4425580510000,4425580510027) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (8783239/8000000:ℚ) (11595608653941,11595608653956) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (6783239/8000000:ℚ) (7698974683102,7698974683119) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw401,pw402,pw403,pw404]⟩

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_sharp box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt87 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw71,pw72,pw345,pw171] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw405 := cornerPower qLo qHi (792267/1000000:ℚ) (6913774741191,6913774741211) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (707733/1000000:ℚ) (5781608791521,5781608791545) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (1207733/1000000:ℚ) (13487170728608,13487170728638) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw405,pw406,pw407,pw406]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw408 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private def pw409 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt86 pt85 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw408,pw54,pw409,pw29] (by decide +kernel) (gx:=gap18Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw410 := cornerPower qLo qHi (37087/64000:ℚ) (4211434284252,4211434284280) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (42913/64000:ℚ) (5307189809161,5307189809187) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (90913/64000:ℚ) (17443001468201,17443001468269) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw410,pw411,pw411,pw412]⟩

private def pw413 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private def pw414 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_sharp box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt76 pt59 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw227,pw413,pw414,pw276] (by decide +kernel) (gx:=gap20Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw415 := cornerPower qLo qHi (3804943/8000000:ℚ) (3079401373865,3079401373893) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (4195057/8000000:ℚ) (3594615159020,3594615159048) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (6195057/8000000:ℚ) (6668042292579,6668042292600) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (10195057/8000000:ℚ) (14685746600013,14685746600054) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw7,pw17,![pw415,pw416,pw417,pw418]⟩

private def pw419 := cornerPower qLo qHi (8731261/16000000:ℚ) (3829011668499,3829011668527) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (9268739/16000000:ℚ) (4209266795723,4209266795750) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (13268739/16000000:ℚ) (7432892870436,7432892870454) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (19268739/16000000:ℚ) (13426390406981,13426390407011) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw7,pw355,![pw419,pw420,pw421,pw422]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt76 pt81 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw227,pw271,pw350] (by decide +kernel) (gx:=gap27Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw423 := cornerPower qLo qHi (2463159/4000000:ℚ) (4637226813253,4637226813280) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (2536841/4000000:ℚ) (4859002561933,4859002561960) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (3536841/4000000:ℚ) (8227967034969,8227967034983) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (4536841/4000000:ℚ) (12209201290100,12209201290120) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw428 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private def pw429 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw427,pw428,pw171,pw429] (by decide +kernel) (gx:=gap27Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw430 := cornerPower qLo qHi (23029/32000:ℚ) (5936748395255,5936748395278) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (24971/32000:ℚ) (6749588248882,6749588248902) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (40971/32000:ℚ) (14794783484898,14794783484940) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw430,pw431,pw431,pw432]⟩

private def pw433 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt93 pt90 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw433,pw284,pw414,pw391] (by decide +kernel) (gx:=gap28Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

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

private def pw434 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (9312147/16000000:ℚ) (4240554137043,4240554137071) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (8687853/16000000:ℚ) (3798883960794,3798883960822) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (16687853/16000000:ℚ) (10689905838857,10689905838865) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (14687853/16000000:ℚ) (8731727102707,8731727102718) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw3,pw434,![pw435,pw436,pw437,pw438]⟩

private def pw439 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (4303119/8000000:ℚ) (3742476563057,3742476563085) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (4196881/8000000:ℚ) (3597092658565,3597092658592) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (7696881/8000000:ℚ) (9406150286722,9406150286729) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (8196881/8000000:ℚ) (10392859436556,10392859436562) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw439,pw3,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower qLo qHi (9727613/16000000:ℚ) (4544309397239,4544309397266) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (9272387/16000000:ℚ) (4211892885747,4211892885774) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (16272387/16000000:ℚ) (10271167380045,10271167380050) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (15272387/16000000:ℚ) (9288873626743,9288873626750) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw439,pw434,![pw444,pw445,pw446,pw447]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) pw18.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap30Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw18.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw18 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100000 : CornerCheck form profiles criticalQ box_111100000 :=
  cornerCheck_sharp box_111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt95 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw72,pw227,pw122,pw121] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111100001 : RayRectangle := box_11110000.half false true

private def pw448 := cornerPower qLo qHi (1127713/2000000:ℚ) (4032845163747,4032845163775) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (1122287/2000000:ℚ) (4002133755475,4002133755503) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (1872287/2000000:ℚ) (9006972154985,9006972154994) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (2122287/2000000:ℚ) (10986288787251,10986288787261) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw434,pw3,![pw448,pw449,pw450,pw451]⟩

private def pw452 := cornerPower qLo qHi (10143079/16000000:ℚ) (4855750865003,4855750865029) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (9856921/16000000:ℚ) (4640423727260,4640423727287) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (15856921/16000000:ℚ) (9858636884394,9858636884398) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw434,pw434,![pw452,pw453,pw454,pw454]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) pw283.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw283 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100001 : CornerCheck form profiles criticalQ box_111100001 :=
  cornerCheck_sharp box_111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw428,pw427,pw121,pw20] (by decide +kernel) (gx:=gap31Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_split box_11110000 false check_111100000 check_111100001

private def box_11110001 : RayRectangle := box_1111000.half true true

private def pw455 := cornerPower qLo qHi (5632227/8000000:ℚ) (5733715288133,5733715288158) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (5367773/8000000:ℚ) (5312911520187,5312911520213) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (8367773/8000000:ℚ) (10738368781119,10738368781127) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (7367773/8000000:ℚ) (8776707941103,8776707941114) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw434,pw7,![pw455,pw456,pw457,pw458]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw427.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_sharp box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt88 pt99 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw54,pw413,pw22,pw171] (by decide +kernel) (gx:=gap30Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 true check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half false true

private def box_11110010 : RayRectangle := box_1111001.half true false

private def pw459 := cornerPower qLo qHi (10974011/16000000:ℚ) (5501170598448,5501170598473) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (11025989/16000000:ℚ) (5542525701624,5542525701649) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (15025989/16000000:ℚ) (9052470346797,9052470346806) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (17025989/16000000:ℚ) (11035242662051,11035242662061) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw7,pw434,![pw459,pw460,pw461,pw462]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt93 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw41,pw230,pw171,pw92] (by decide +kernel) (gx:=gap32Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half true true

private def box_111100110 : RayRectangle := box_11110011.half false false

private def pw463 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (2111709/3200000:ℚ) (5174746219197,5174746219223) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (2088291/3200000:ℚ) (5084087270533,5084087270559) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (3088291/3200000:ℚ) (9452381359912,9452381359918) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (3288291/3200000:ℚ) (10440821658273,10440821658279) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw463,pw434,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (145999/200000:ℚ) (6072494692697,6072494692720) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (141501/200000:ℚ) (5778656955898,5778656955923) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (204001/200000:ℚ) (10318921864263,10318921864269) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (191501/200000:ℚ) (9334891451453,9334891451461) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw463,pw7,![pw468,pw469,pw470,pw471]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) pw427.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw427 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111100110 : CornerCheck form profiles criticalQ box_111100110 :=
  cornerCheck_sharp box_111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt99 pt100 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw433,pw54,pw122,pw121] (by decide +kernel) (gx:=gap33Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111100111 : RayRectangle := box_11110011.half false true

private def box_1111001110 : RayRectangle := box_111100111.half true false

private def pw472 := cornerPower qLo qHi (4447693/6400000:ℚ) (5616998785594,5616998785619) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (4352307/6400000:ℚ) (5427270438568,5427270438593) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (6352307/6400000:ℚ) (9882145799518,9882145799522) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw463,pw463,![pw472,pw473,pw474,pw474]⟩

private def pw475 := cornerPower qLo qHi (23069397/32000000:ℚ) (5953262855336,5953262855359) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (22930603/32000000:ℚ) (5896594191807,5896594191831) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (30930603/32000000:ℚ) (9475528254285,9475528254292) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (32930603/32000000:ℚ) (10464833320385,10464833320391) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw7,pw463,![pw475,pw476,pw477,pw478]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) pw41.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111001110 : CornerCheck form profiles criticalQ box_1111001110 :=
  cornerCheck_sharp box_1111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt104 pt101 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw433,pw54,pw171,pw31] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_1111001111 : RayRectangle := box_111100111.half true true

private def pw479 := cornerPower qLo qHi (6047693/8000000:ℚ) (6418398234959,6418398234981) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (5952307/8000000:ℚ) (6258689725874,6258689725897) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (7952307/8000000:ℚ) (9905675373421,9905675373424) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw479,pw480,pw481,pw481]⟩

private theorem check_1111001111 : CornerCheck form profiles criticalQ box_1111001111 :=
  cornerCheck_sharp box_1111001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt103 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw63,pw16,pw121,pw121] (by decide +kernel) (gx:=gap34Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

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

private def pw482 := cornerPower qLo qHi (3376801/4000000:ℚ) (7645727905533,7645727905550) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (3123199/4000000:ℚ) (6755840686572,6755840686593) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (4623199/4000000:ℚ) (12579592036429,12579592036452) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw434,pw0,![pw482,pw483,pw484,pw483]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_sharp box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt88 pt89 pt100 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw284,pw429,pw114] (by decide +kernel) (gx:=gap30Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half false true

private def pw485 := cornerPower qLo qHi (1792267/2000000:ℚ) (8404512660592,8404512660605) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (1707733/2000000:ℚ) (7784947414148,7784947414164) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (2207733/2000000:ℚ) (11695562878381,11695562878396) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw485,pw486,pw487,pw486]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_sharp box_1111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt107 pt106 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw29,pw345,pw171] (by decide +kernel) (gx:=gap32Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 false check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw488 := cornerPower qLo qHi (101087/128000:ℚ) (6878885894372,6878885894392) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (106913/128000:ℚ) (7517760706319,7517760706336) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (154913/128000:ℚ) (13531886778683,13531886778714) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw0,pw434,![pw488,pw489,pw489,pw490]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt101 pt94 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw408,pw190,pw19,pw350] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw491 := cornerPower qLo qHi (55029/64000:ℚ) (7871271991580,7871271991596) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (56971/64000:ℚ) (8316066938810,8316066938824) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (72971/64000:ℚ) (12311070747424,12311070747445) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw491,pw492,pw492,pw493]⟩

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt101 pt106 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw414,pw171,pw429] (by decide +kernel) (gx:=gap28Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def box_1111110000 : RayRectangle := box_111111000.half true false

private def box_11111100000 : RayRectangle := box_1111110000.half false false

private def pw494 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (25312147/32000000:ℚ) (6896322174961,6896322174981) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (24687853/32000000:ℚ) (6628687966928,6628687966950) (by decide +kernel)

private def pw497 := cornerPower qLo qHi (32687853/32000000:ℚ) (10342829751769,10342829751774) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (30687853/32000000:ℚ) (9357931824513,9357931824520) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw7,pw494,![pw495,pw496,pw497,pw498]⟩

private def pw499 := cornerPower qLo qHi (25/32:ℚ) (6762016379352,6762016379372) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (12303119/16000000:ℚ) (6593989290295,6593989290316) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (12196881/16000000:ℚ) (6503970673371,6503970673392) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (15696881/16000000:ℚ) (9701398043742,9701398043747) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (16196881/16000000:ℚ) (10195731351812,10195731351816) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw499,pw7,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (25727613/32000000:ℚ) (7076590026441,7076590026461) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (25272387/32000000:ℚ) (6879160711891,6879160711911) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (32272387/32000000:ℚ) (10135248983994,10135248983998) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (31272387/32000000:ℚ) (9642017036838,9642017036844) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw499,pw494,![pw504,pw505,pw506,pw507]⟩

private def gap35Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (25/32:ℚ) pw16.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((25/32:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap36Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw508 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private theorem check_11111100000 : CornerCheck form profiles criticalQ box_11111100000 :=
  cornerCheck_sharp box_11111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt106 pt111 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw508,pw408,pw121,pw149] (by decide +kernel) (gx:=gap35Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11111100001 : RayRectangle := box_1111110000.half false true

private def pw509 := cornerPower qLo qHi (3127713/4000000:ℚ) (6771323283284,6771323283305) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (3122287/4000000:ℚ) (6752714200648,6752714200669) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (3872287/4000000:ℚ) (9498696035993,9498696035999) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (4122287/4000000:ℚ) (10488865333662,10488865333668) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw494,pw7,![pw509,pw510,pw511,pw512]⟩

private def pw513 := cornerPower qLo qHi (26143079/32000000:ℚ) (7258568872313,7258568872332) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (25856921/32000000:ℚ) (7133045549962,7133045549982) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (31856921/32000000:ℚ) (9929225593240,9929225593244) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw494,pw494,![pw513,pw514,pw515,pw515]⟩

private def gap37Cap : ℚ := cornerBlendUpper qHi (25/32:ℚ) (13/16:ℚ) pw284.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((25/32:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw284 (B:=(25/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100001 : CornerCheck form profiles criticalQ box_11111100001 :=
  cornerCheck_sharp box_11111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt113 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw508,pw149,pw121] (by decide +kernel) (gx:=gap37Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_1111110000 : CornerCheck form profiles criticalQ box_1111110000 :=
  cornerCheck_split box_1111110000 false check_11111100000 check_11111100001

private def box_1111110001 : RayRectangle := box_111111000.half true true

private def pw516 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (13216761/16000000:ℚ) (7386796298235,7386796298253) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (12783239/16000000:ℚ) (7006470909955,7006470909975) (by decide +kernel)

private def pw519 := cornerPower qLo qHi (16783239/16000000:ℚ) (10786912579896,10786912579905) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (14783239/16000000:ℚ) (8821774021906,8821774021917) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw7,pw516,![pw517,pw518,pw519,pw520]⟩

private def pw521 := cornerPower qLo qHi (13632227/16000000:ℚ) (7758197448227,7758197448244) (by decide +kernel)

private def pw522 := cornerPower qLo qHi (13367773/16000000:ℚ) (7521013499573,7521013499590) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (16367773/16000000:ℚ) (10366758053031,10366758053036) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (15367773/16000000:ℚ) (9380993153323,9380993153330) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw494,pw516,![pw521,pw522,pw523,pw524]⟩

private def gap38Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw508.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw508 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111110001 : CornerCheck form profiles criticalQ box_1111110001 :=
  cornerCheck_sharp box_1111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt111 pt116 pt115 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw190,pw20,pw171] (by decide +kernel) (gx:=gap36Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_split box_111111000 true check_1111110000 check_1111110001

private def box_111111001 : RayRectangle := box_11111100.half false true

private def box_1111110010 : RayRectangle := box_111111001.half true false

private def pw525 := cornerPower qLo qHi (6463159/8000000:ℚ) (7131172079047,7131172079066) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (6536841/8000000:ℚ) (7260454625730,7260454625749) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (7536841/8000000:ℚ) (9098053093259,9098053093267) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (8536841/8000000:ℚ) (11084276818014,11084276818025) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw516,pw7,![pw525,pw526,pw527,pw528]⟩

private def pw529 := cornerPower qLo qHi (26974011/32000000:ℚ) (7627614443712,7627614443729) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (27025989/32000000:ℚ) (7650923591387,7650923591404) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (31025989/32000000:ℚ) (9521884691681,9521884691688) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (33025989/32000000:ℚ) (10512917685884,10512917685891) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw516,pw494,![pw529,pw530,pw531,pw532]⟩

private theorem check_1111110010 : CornerCheck form profiles criticalQ box_1111110010 :=
  cornerCheck_sharp box_1111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw190,pw29,pw171,pw31] (by decide +kernel) (gx:=gap38Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111110011 : RayRectangle := box_111111001.half true true

private def box_11111100110 : RayRectangle := box_1111110011.half false false

private def pw533 := cornerPower qLo qHi (27/32:ℚ) (7639265736443,7639265736460) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (5311709/6400000:ℚ) (7442247373650,7442247373668) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (5288291/6400000:ℚ) (7390310248854,7390310248872) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (6288291/6400000:ℚ) (9724767977619,9724767977624) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (6488291/6400000:ℚ) (10219533577342,10219533577346) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw533,pw494,![pw534,pw535,pw536,pw537]⟩

private def pw538 := cornerPower qLo qHi (345999/400000:ℚ) (7946408788039,7946408788054) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (341501/400000:ℚ) (7783300114553,7783300114569) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (404001/400000:ℚ) (10158999038208,10158999038212) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (391501/400000:ℚ) (9665334115197,9665334115203) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw533,pw516,![pw538,pw539,pw540,pw541]⟩

private def gap39Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (27/32:ℚ) pw508.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((27/32:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw508 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100110 : CornerCheck form profiles criticalQ box_11111100110 :=
  cornerCheck_sharp box_11111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt117 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw73,pw29,pw121,pw149] (by decide +kernel) (gx:=gap39Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111100111 : RayRectangle := box_1111110011.half false true

private def pw542 := cornerPower qLo qHi (14047693/16000000:ℚ) (8136279959440,8136279959454) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (13952307/16000000:ℚ) (8048890243498,8048890243513) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (15952307/16000000:ℚ) (9952796446143,9952796446147) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw516,pw516,![pw542,pw543,pw544,pw544]⟩

private def gap40Cap : ℚ := cornerBlendUpper qHi (27/32:ℚ) (7/8:ℚ) pw190.cert.values.hi

private theorem gap40 : MomentBlendGap criticalQ ((27/32:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentBlendGap_rational_separated pw190 (B:=(27/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111100111 : CornerCheck form profiles criticalQ box_11111100111 :=
  cornerCheck_sharp box_11111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt120 pt121 pt119 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw414,pw73,pw149,pw122] (by decide +kernel) (gx:=gap40Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111110011 : CornerCheck form profiles criticalQ box_1111110011 :=
  cornerCheck_split box_1111110011 false check_11111100110 check_11111100111

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_split box_111111001 true check_1111110010 check_1111110011

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def pw545 := cornerPower qLo qHi (3792267/4000000:ℚ) (9189471806073,9189471806081) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (3707733/4000000:ℚ) (8866925230871,8866925230881) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (4207733/4000000:ℚ) (10835537139745,10835537139753) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw516,pw0,![pw545,pw546,pw547,pw546]⟩

private def gap41Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw16.cert.values.hi

private theorem gap41 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap42Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw73.cert.values.hi

private theorem gap42 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt108 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw271,pw22,pw171] (by decide +kernel) (gx:=gap41Cap) (gy:=gap42Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw548 := cornerPower qLo qHi (119029/128000:ℚ) (8912161454272,8912161454282) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (120971/128000:ℚ) (9143720283231,9143720283240) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (136971/128000:ℚ) (11133391161991,11133391162002) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw0,pw516,![pw548,pw549,pw549,pw550]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt118 pt122 pt110 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw19,pw171,pw92] (by decide +kernel) (gx:=gap42Cap) (gy:=gap41Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap41) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def box_11111111000 : RayRectangle := box_1111111100.half false false

private def box_111111110000 : RayRectangle := box_11111111000.half true false

private def box_1111111100000 : RayRectangle := box_111111110000.half false false

private def pw551 := cornerPower qLo qHi (29/32:ℚ) (8555388077909,8555388077921) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (57312147/64000000:ℚ) (8395131891053,8395131891066) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (56687853/64000000:ℚ) (8250654116394,8250654116408) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (64687853/64000000:ℚ) (10170881757292,10170881757296) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (62687853/64000000:ℚ) (9677000447374,9677000447379) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw516,pw551,![pw552,pw553,pw554,pw555]⟩

private def pw556 := cornerPower qLo qHi (57/64:ℚ) (8322777298077,8322777298090) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (28303119/32000000:ℚ) (8231834776097,8231834776111) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (28196881/32000000:ℚ) (8182915060404,8182915060418) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (31696881/32000000:ℚ) (9850281421510,9850281421514) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (32196881/32000000:ℚ) (10097690642925,10097690642929) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw556,pw516,![pw557,pw558,pw559,pw560]⟩

private def pw561 := cornerPower qLo qHi (57727613/64000000:ℚ) (8491793549922,8491793549934) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (57272387/64000000:ℚ) (8385902818212,8385902818225) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (64272387/64000000:ℚ) (10067540668709,10067540668712) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (63272387/64000000:ℚ) (9820406483392,9820406483396) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw556,pw551,![pw561,pw562,pw563,pw564]⟩

private def pw565 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap43Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (57/64:ℚ) pw73.cert.values.hi

private theorem gap43 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((57/64:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap44Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (29/32:ℚ) pw73.cert.values.hi

private theorem gap44 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100000 : CornerCheck form profiles criticalQ box_1111111100000 :=
  cornerCheck_sharp box_1111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt122 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw30,pw30,pw149,pw149] (by decide +kernel) (gx:=gap43Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap43) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_1111111100001 : RayRectangle := box_111111110000.half false true

private def pw566 := cornerPower qLo qHi (7127713/8000000:ℚ) (8327800730358,8327800730371) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (7122287/8000000:ℚ) (8317754984578,8317754984591) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (7872287/8000000:ℚ) (9748158657303,9748158657308) (by decide +kernel)

private def pw569 := cornerPower qLo qHi (8122287/8000000:ℚ) (10243356280836,10243356280841) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw551,pw516,![pw566,pw567,pw568,pw569]⟩

private def pw570 := cornerPower qLo qHi (58143079/64000000:ℚ) (8588863012643,8588863012655) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (57856921/64000000:ℚ) (8521961413772,8521961413784) (by decide +kernel)

private def pw572 := cornerPower qLo qHi (63856921/64000000:ℚ) (9964589605998,9964589606001) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw551,pw551,![pw570,pw571,pw572,pw572]⟩

private def gap45Cap : ℚ := cornerBlendUpper qHi (57/64:ℚ) (29/32:ℚ) pw414.cert.values.hi

private theorem gap45 : MomentBlendGap criticalQ ((57/64:ℚ):ℝ) ((29/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentBlendGap_rational_separated pw414 (B:=(57/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100001 : CornerCheck form profiles criticalQ box_1111111100001 :=
  cornerCheck_sharp box_1111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt126 pt127 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw30,pw149,pw149] (by decide +kernel) (gx:=gap45Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_111111110000 : CornerCheck form profiles criticalQ box_111111110000 :=
  cornerCheck_split box_111111110000 false check_1111111100000 check_1111111100001

private def box_111111110001 : RayRectangle := box_11111111000.half true true

private def pw573 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (29216761/32000000:ℚ) (8656963649744,8656963649755) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (28783239/32000000:ℚ) (8454255659607,8454255659620) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (32783239/32000000:ℚ) (10390706755700,10390706755706) (by decide +kernel)

private def pw577 := cornerPower qLo qHi (30783239/32000000:ℚ) (9404075424382,9404075424389) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw516,pw573,![pw574,pw575,pw576,pw577]⟩

private def pw578 := cornerPower qLo qHi (29632227/32000000:ℚ) (8852887371542,8852887371553) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (29367773/32000000:ℚ) (8727990009057,8727990009068) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (32367773/32000000:ℚ) (10182769602268,10182769602272) (by decide +kernel)

private def pw581 := cornerPower qLo qHi (31367773/32000000:ℚ) (9688671972693,9688671972698) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw551,pw573,![pw578,pw579,pw580,pw581]⟩

private def gap46Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (15/16:ℚ) pw30.cert.values.hi

private theorem gap46 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111110001 : CornerCheck form profiles criticalQ box_111111110001 :=
  cornerCheck_sharp box_111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt130 pt129 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw114,pw121,pw171] (by decide +kernel) (gx:=gap44Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_11111111000 : CornerCheck form profiles criticalQ box_11111111000 :=
  cornerCheck_split box_11111111000 true check_111111110000 check_111111110001

private def box_11111111001 : RayRectangle := box_1111111100.half false true

private def box_111111110010 : RayRectangle := box_11111111001.half true false

private def pw582 := cornerPower qLo qHi (14463159/16000000:ℚ) (8520961080635,8520961080647) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (14536841/16000000:ℚ) (8589866280338,8589866280350) (by decide +kernel)

private def pw584 := cornerPower qLo qHi (15536841/16000000:ℚ) (9545094208028,9545094208034) (by decide +kernel)

private def pw585 := cornerPower qLo qHi (16536841/16000000:ℚ) (10536990364857,10536990364863) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw573,pw516,![pw582,pw583,pw584,pw585]⟩

private def pw586 := cornerPower qLo qHi (58974011/64000000:ℚ) (8784220513956,8784220513967) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (59025989/64000000:ℚ) (8796494709722,8796494709732) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (63025989/64000000:ℚ) (9759861772744,9759861772749) (by decide +kernel)

private def pw589 := cornerPower qLo qHi (65025989/64000000:ℚ) (10255275307918,10255275307922) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw573,pw551,![pw586,pw587,pw588,pw589]⟩

private theorem check_111111110010 : CornerCheck form profiles criticalQ box_111111110010 :=
  cornerCheck_sharp box_111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt128 pt129 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw271,pw171,pw122] (by decide +kernel) (gx:=gap46Cap) (gy:=gap44Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private def box_111111110011 : RayRectangle := box_11111111001.half true true

private def box_1111111100110 : RayRectangle := box_111111110011.half false false

private def pw590 := cornerPower qLo qHi (59/64:ℚ) (8790356821163,8790356821174) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (11711709/12800000:ℚ) (8686339067246,8686339067257) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (11688291/12800000:ℚ) (8658826496888,8658826496899) (by decide +kernel)

private def pw593 := cornerPower qLo qHi (12688291/12800000:ℚ) (9862029620366,9862029620370) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (12888291/12800000:ℚ) (10109546854903,10109546854906) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw590,pw551,![pw591,pw592,pw593,pw594]⟩

private def pw595 := cornerPower qLo qHi (745999/800000:ℚ) (8951454893660,8951454893670) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (741501/800000:ℚ) (8866061038115,8866061038125) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (804001/800000:ℚ) (10079383807887,10079383807891) (by decide +kernel)

private def pw598 := cornerPower qLo qHi (791501/800000:ℚ) (9832141524205,9832141524209) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw590,pw573,![pw595,pw596,pw597,pw598]⟩

private def gap47Cap : ℚ := cornerBlendUpper qHi (29/32:ℚ) (59/64:ℚ) pw30.cert.values.hi

private theorem gap47 : MomentBlendGap criticalQ ((29/32:ℚ):ℝ) ((59/64:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentBlendGap_rational_separated pw30 (B:=(29/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100110 : CornerCheck form profiles criticalQ box_1111111100110 :=
  cornerCheck_sharp box_1111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt129 pt131 pt134 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw271,pw271,pw149,pw149] (by decide +kernel) (gx:=gap47Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1111111100111 : RayRectangle := box_111111110011.half false true

private def pw599 := cornerPower qLo qHi (30047693/32000000:ℚ) (9050424628856,9050424628865) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (29952307/32000000:ℚ) (9004930238086,9004930238096) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (31952307/32000000:ℚ) (9976387919323,9976387919326) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw573,pw573,![pw599,pw600,pw601,pw601]⟩

private def gap48Cap : ℚ := cornerBlendUpper qHi (59/64:ℚ) (15/16:ℚ) pw114.cert.values.hi

private theorem gap48 : MomentBlendGap criticalQ ((59/64:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(59/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111100111 : CornerCheck form profiles criticalQ box_1111111100111 :=
  cornerCheck_sharp box_1111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt134 pt135 pt133 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw271,pw149,pw121] (by decide +kernel) (gx:=gap48Cap) (gy:=gap46Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap48) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_111111110011 : CornerCheck form profiles criticalQ box_111111110011 :=
  cornerCheck_split box_111111110011 false check_1111111100110 check_1111111100111

private theorem check_11111111001 : CornerCheck form profiles criticalQ box_11111111001 :=
  cornerCheck_split box_11111111001 true check_111111110010 check_111111110011

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_split box_1111111100 false check_11111111000 check_11111111001

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def pw602 := cornerPower qLo qHi (7792267/8000000:ℚ) (9591575769546,9591575769552) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (7707733/8000000:ℚ) (9427178624216,9427178624223) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (8207733/8000000:ℚ) (10414675847454,10414675847459) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw573,pw0,![pw602,pw603,pw604,pw603]⟩

private def gap49Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw73.cert.values.hi

private theorem gap49 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentBlendGap_rational_separated pw73 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap50Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw271.cert.values.hi

private theorem gap50 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap50Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt130 pt123 pt136 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw44,pw20,pw171] (by decide +kernel) (gx:=gap49Cap) (gy:=gap50Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw605 := cornerPower qLo qHi (247029/256000:ℚ) (9450302739384,9450302739390) (by decide +kernel)

private def pw606 := cornerPower qLo qHi (248971/256000:ℚ) (9568324571738,9568324571744) (by decide +kernel)

private def pw607 := cornerPower qLo qHi (264971/256000:ℚ) (10561083358409,10561083358416) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw0,pw573,![pw605,pw606,pw606,pw607]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt132 pt136 pt124 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw93,pw171,pw31] (by decide +kernel) (gx:=gap50Cap) (gy:=gap49Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap50) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def box_111111111100 : RayRectangle := box_11111111110.half true false

private def box_1111111111000 : RayRectangle := box_111111111100.half false false

private def box_11111111110000 : RayRectangle := box_1111111111000.half true false

private def box_111111111100000 : RayRectangle := box_11111111110000.half false false

private def pw608 := cornerPower qLo qHi (61/64:ℚ) (9267301907931,9267301907939) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (121312147/128000000:ℚ) (9184623751704,9184623751712) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (120687853/128000000:ℚ) (9109822202730,9109822202738) (by decide +kernel)

private def pw611 := cornerPower qLo qHi (128687853/128000000:ℚ) (10085307304339,10085307304343) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (126687853/128000000:ℚ) (9838010984047,9838010984051) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw573,pw608,![pw609,pw610,pw611,pw612]⟩

private def pw613 := cornerPower qLo qHi (121/128:ℚ) (9147194757498,9147194757506) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (60303119/64000000:ℚ) (9100059964529,9100059964538) (by decide +kernel)

private def pw615 := cornerPower qLo qHi (60196881/64000000:ℚ) (9074663137352,9074663137361) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (63696881/64000000:ℚ) (9925036517500,9925036517504) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (64196881/64000000:ℚ) (10048801507629,10048801507632) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw613,pw573,![pw614,pw615,pw616,pw617]⟩

private def pw618 := cornerPower qLo qHi (121727613/128000000:ℚ) (9234528993290,9234528993298) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (121272387/128000000:ℚ) (9179853065924,9179853065932) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (128272387/128000000:ℚ) (10033749360088,10033749360091) (by decide +kernel)

private def pw621 := cornerPower qLo qHi (127272387/128000000:ℚ) (9910053091390,9910053091394) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw613,pw608,![pw618,pw619,pw620,pw621]⟩

private def pw622 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap51Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (121/128:ℚ) pw271.cert.values.hi

private theorem gap51 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((121/128:ℚ):ℝ) (gap51Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap52Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (61/64:ℚ) pw271.cert.values.hi

private theorem gap52 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap52Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100000 : CornerCheck form profiles criticalQ box_111111111100000 :=
  cornerCheck_sharp box_111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt136 pt139 pt140 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw19,pw19,pw149,pw149] (by decide +kernel) (gx:=gap51Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap51) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_111111111100001 : RayRectangle := box_11111111110000.half false true

private def pw623 := cornerPower qLo qHi (15127713/16000000:ℚ) (9149795420691,9149795420699) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (15122287/16000000:ℚ) (9144594367168,9144594367176) (by decide +kernel)

private def pw625 := cornerPower qLo qHi (15872287/16000000:ℚ) (9873782986674,9873782986677) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (16122287/16000000:ℚ) (10121408200897,10121408200901) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw608,pw573,![pw623,pw624,pw625,pw626]⟩

private def pw627 := cornerPower qLo qHi (122143079/128000000:ℚ) (9284533971527,9284533971535) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (121856921/128000000:ℚ) (9250081662023,9250081662031) (by decide +kernel)

private def pw629 := cornerPower qLo qHi (127856921/128000000:ℚ) (9982289008037,9982289008041) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw608,pw608,![pw627,pw628,pw629,pw629]⟩

private def pw630 := cornerPower (2-qHi) (2-qLo) (128/121:ℚ) (10236161389717,10236161389726) (by decide +kernel)

private def gap53Cap : ℚ := cornerBlendUpper qHi (121/128:ℚ) (61/64:ℚ) pw630.cert.values.hi

private theorem gap53 : MomentBlendGap criticalQ ((121/128:ℚ):ℝ) ((61/64:ℚ):ℝ) (gap53Cap:ℝ) :=
  momentBlendGap_rational_separated pw630 (B:=(121/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100001 : CornerCheck form profiles criticalQ box_111111111100001 :=
  cornerCheck_sharp box_111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt140 pt141 pt142 pt143 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw19,pw149,pw149] (by decide +kernel) (gx:=gap53Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap53) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private theorem check_11111111110000 : CornerCheck form profiles criticalQ box_11111111110000 :=
  cornerCheck_split box_11111111110000 false check_111111111100000 check_111111111100001

private def box_11111111110001 : RayRectangle := box_1111111111000.half true true

private def pw631 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (61216761/64000000:ℚ) (9319550492436,9319550492443) (by decide +kernel)

private def pw633 := cornerPower qLo qHi (60783239/64000000:ℚ) (9215161816802,9215161816810) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (64783239/64000000:ℚ) (10194662571568,10194662571572) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (62783239/64000000:ℚ) (9700348689516,9700348689521) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw573,pw631,![pw632,pw633,pw634,pw635]⟩

private def pw636 := cornerPower qLo qHi (61632227/64000000:ℚ) (9419998081694,9419998081701) (by decide +kernel)

private def pw637 := cornerPower qLo qHi (61367773/64000000:ℚ) (9356014818818,9356014818825) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (64367773/64000000:ℚ) (10091232085102,10091232085106) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (63367773/64000000:ℚ) (9843881736578,9843881736582) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw608,pw631,![pw636,pw637,pw638,pw639]⟩

private def gap54Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (31/32:ℚ) pw19.cert.values.hi

private theorem gap54 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap54Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110001 : CornerCheck form profiles criticalQ box_11111111110001 :=
  cornerCheck_sharp box_11111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt139 pt144 pt143 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw44,pw149,pw171] (by decide +kernel) (gx:=gap52Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_1111111111000 : CornerCheck form profiles criticalQ box_1111111111000 :=
  cornerCheck_split box_1111111111000 true check_11111111110000 check_11111111110001

private def box_1111111111001 : RayRectangle := box_111111111100.half false true

private def box_11111111110010 : RayRectangle := box_1111111111001.half true false

private def pw640 := cornerPower qLo qHi (30463159/32000000:ℚ) (9249566123981,9249566123989) (by decide +kernel)

private def pw641 := cornerPower qLo qHi (30536841/32000000:ℚ) (9285050228012,9285050228020) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (31536841/32000000:ℚ) (9771570069747,9771570069751) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (32536841/32000000:ℚ) (10267199449812,10267199449817) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw631,pw573,![pw640,pw641,pw642,pw643]⟩

private def pw644 := cornerPower qLo qHi (122974011/128000000:ℚ) (9384842574860,9384842574867) (by decide +kernel)

private def pw645 := cornerPower qLo qHi (123025989/128000000:ℚ) (9391130478719,9391130478726) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (127025989/128000000:ℚ) (9879661607118,9879661607121) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (129025989/128000000:ℚ) (10127340798658,10127340798662) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw631,pw608,![pw644,pw645,pw646,pw647]⟩

private theorem check_11111111110010 : CornerCheck form profiles criticalQ box_11111111110010 :=
  cornerCheck_sharp box_11111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt142 pt143 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw44,pw171,pw121] (by decide +kernel) (gx:=gap54Cap) (gy:=gap52Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap52) hp (by decide +kernel)

private def box_11111111110011 : RayRectangle := box_1111111111001.half true true

private def box_111111111100110 : RayRectangle := box_11111111110011.half false false

private def pw648 := cornerPower qLo qHi (123/128:ℚ) (9387986332496,9387986332503) (by decide +kernel)

private def pw649 := cornerPower qLo qHi (24511709/25600000:ℚ) (9334638545473,9334638545480) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (24488291/25600000:ℚ) (9320507596805,9320507596813) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (25488291/25600000:ℚ) (9930926379681,9930926379684) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (25688291/25600000:ℚ) (10054718365749,10054718365752) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw648,pw608,![pw649,pw650,pw651,pw652]⟩

private def pw653 := cornerPower qLo qHi (1545999/1600000:ℚ) (9470370773872,9470370773878) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (1541501/1600000:ℚ) (9426736641634,9426736641641) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (1604001/1600000:ℚ) (10039662946239,10039662946243) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (1591501/1600000:ℚ) (9915939670965,9915939670968) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw648,pw631,![pw653,pw654,pw655,pw656]⟩

private def gap55Cap : ℚ := cornerBlendUpper qHi (61/64:ℚ) (123/128:ℚ) pw19.cert.values.hi

private theorem gap55 : MomentBlendGap criticalQ ((61/64:ℚ):ℝ) ((123/128:ℚ):ℝ) (gap55Cap:ℝ) :=
  momentBlendGap_rational_separated pw19 (B:=(61/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100110 : CornerCheck form profiles criticalQ box_111111111100110 :=
  cornerCheck_sharp box_111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt143 pt145 pt148 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw44,pw149,pw149] (by decide +kernel) (gx:=gap55Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap55) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private def box_111111111100111 : RayRectangle := box_11111111110011.half false true

private def pw657 := cornerPower qLo qHi (62047693/64000000:ℚ) (9520842546238,9520842546244) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (61952307/64000000:ℚ) (9497654827979,9497654827985) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (63952307/64000000:ℚ) (9988191384521,9988191384524) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw631,pw631,![pw657,pw658,pw659,pw659]⟩

private def pw660 := cornerPower (2-qHi) (2-qLo) (128/123:ℚ) (10166750483946,10166750483953) (by decide +kernel)

private def gap56Cap : ℚ := cornerBlendUpper qHi (123/128:ℚ) (31/32:ℚ) pw660.cert.values.hi

private theorem gap56 : MomentBlendGap criticalQ ((123/128:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap56Cap:ℝ) :=
  momentBlendGap_rational_separated pw660 (B:=(123/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111100111 : CornerCheck form profiles criticalQ box_111111111100111 :=
  cornerCheck_sharp box_111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt148 pt149 pt147 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw44,pw149,pw149] (by decide +kernel) (gx:=gap56Cap) (gy:=gap54Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap56) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap54) hp (by decide +kernel)

private theorem check_11111111110011 : CornerCheck form profiles criticalQ box_11111111110011 :=
  cornerCheck_split box_11111111110011 false check_111111111100110 check_111111111100111

private theorem check_1111111111001 : CornerCheck form profiles criticalQ box_1111111111001 :=
  cornerCheck_split box_1111111111001 true check_11111111110010 check_11111111110011

private theorem check_111111111100 : CornerCheck form profiles criticalQ box_111111111100 :=
  cornerCheck_split box_111111111100 false check_1111111111000 check_1111111111001

private def box_111111111101 : RayRectangle := box_11111111110.half true true

private def pw661 := cornerPower qLo qHi (15792267/16000000:ℚ) (9795002201932,9795002201936) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (15707733/16000000:ℚ) (9712030596207,9712030596212) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (16207733/16000000:ℚ) (10206560663626,10206560663631) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw631,pw0,![pw661,pw662,pw663,pw662]⟩

private def gap57Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw271.cert.values.hi

private theorem gap57 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap57Cap:ℝ) :=
  momentBlendGap_rational_separated pw271 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap58Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw44.cert.values.hi

private theorem gap58 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap58Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111101 : CornerCheck form profiles criticalQ box_111111111101 :=
  cornerCheck_sharp box_111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt144 pt137 pt150 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw93,pw121,pw171] (by decide +kernel) (gx:=gap57Cap) (gy:=gap58Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) hp (by decide +kernel)

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_split box_11111111110 true check_111111111100 check_111111111101

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw664 := cornerPower qLo qHi (503029/512000:ℚ) (9723717691129,9723717691134) (by decide +kernel)

private def pw665 := cornerPower qLo qHi (504971/512000:ℚ) (9783283546684,9783283546689) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (520971/512000:ℚ) (10279128704962,10279128704967) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw0,pw631,![pw664,pw665,pw665,pw666]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt146 pt150 pt138 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw171,pw171,pw122] (by decide +kernel) (gx:=gap58Cap) (gy:=gap57Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap58) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap57) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half false false

private def box_11111111111100 : RayRectangle := box_1111111111110.half true false

private def box_111111111111000 : RayRectangle := box_11111111111100.half false false

private def box_1111111111110000 : RayRectangle := box_111111111111000.half true false

private def box_11111111111100000 : RayRectangle := box_1111111111110000.half false false

private def pw667 := cornerPower qLo qHi (125/128:ℚ) (9631079216065,9631079216070) (by decide +kernel)

private def pw668 := cornerPower qLo qHi (249312147/256000000:ℚ) (9589113000510,9589113000515) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (248687853/256000000:ℚ) (9551083129754,9551083129760) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (256687853/256000000:ℚ) (10042620221517,10042620221520) (by decide +kernel)

private def pw671 := cornerPower qLo qHi (254687853/256000000:ℚ) (9918883444522,9918883444525) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw631,pw667,![pw668,pw669,pw670,pw671]⟩

private def pw672 := cornerPower qLo qHi (249/256:ℚ) (9570091093206,9570091093212) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (124303119/128000000:ℚ) (9546115544400,9546115544406) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (124196881/128000000:ℚ) (9533187437059,9533187437065) (by decide +kernel)

private def pw675 := cornerPower qLo qHi (127696881/128000000:ℚ) (9962492236138,9962492236141) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (128196881/128000000:ℚ) (10024389793381,10024389793384) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw672,pw631,![pw673,pw674,pw675,pw676]⟩

private def pw677 := cornerPower qLo qHi (249727613/256000000:ℚ) (9614452676362,9614452676367) (by decide +kernel)

private def pw678 := cornerPower qLo qHi (249272387/256000000:ℚ) (9586689293569,9586689293574) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (256272387/256000000:ℚ) (10016869434165,10016869434168) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (255272387/256000000:ℚ) (9954989052607,9954989052610) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw672,pw667,![pw677,pw678,pw679,pw680]⟩

private def pw681 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap59Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (249/256:ℚ) pw44.cert.values.hi

private theorem gap59 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((249/256:ℚ):ℝ) (gap59Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap60Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (125/128:ℚ) pw44.cert.values.hi

private theorem gap60 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap60Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100000 : CornerCheck form profiles criticalQ box_11111111111100000 :=
  cornerCheck_sharp box_11111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt150 pt153 pt154 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw93,pw149,pw149] (by decide +kernel) (gx:=gap59Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap59) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_11111111111100001 : RayRectangle := box_1111111111110000.half false true

private def pw682 := cornerPower qLo qHi (31127713/32000000:ℚ) (9571413260983,9571413260988) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (31122287/32000000:ℚ) (9568768992843,9568768992848) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (31872287/32000000:ℚ) (9936817531372,9936817531375) (by decide +kernel)

private def pw685 := cornerPower qLo qHi (32122287/32000000:ℚ) (10060636509202,10060636509205) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw667,pw631,![pw682,pw683,pw684,pw685]⟩

private def pw686 := cornerPower qLo qHi (250143079/256000000:ℚ) (9639817024505,9639817024511) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (249856921/256000000:ℚ) (9622344332408,9622344332414) (by decide +kernel)

private def pw688 := cornerPower qLo qHi (255856921/256000000:ℚ) (9991143055614,9991143055617) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw667,pw667,![pw686,pw687,pw688,pw688]⟩

private def pw689 := cornerPower (2-qHi) (2-qLo) (256/249:ℚ) (10115731841170,10115731841176) (by decide +kernel)

private def gap61Cap : ℚ := cornerBlendUpper qHi (249/256:ℚ) (125/128:ℚ) pw689.cert.values.hi

private theorem gap61 : MomentBlendGap criticalQ ((249/256:ℚ):ℝ) ((125/128:ℚ):ℝ) (gap61Cap:ℝ) :=
  momentBlendGap_rational_separated pw689 (B:=(249/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100001 : CornerCheck form profiles criticalQ box_11111111111100001 :=
  cornerCheck_sharp box_11111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt154 pt155 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw93,pw149,pw149] (by decide +kernel) (gx:=gap61Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap61) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private theorem check_1111111111110000 : CornerCheck form profiles criticalQ box_1111111111110000 :=
  cornerCheck_split box_1111111111110000 false check_11111111111100000 check_11111111111100001

private def box_1111111111110001 : RayRectangle := box_111111111111000.half true true

private def pw690 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw691 := cornerPower qLo qHi (125216761/128000000:ℚ) (9657563317332,9657563317337) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (124783239/128000000:ℚ) (9604621966036,9604621966041) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (128783239/128000000:ℚ) (10097158149979,10097158149983) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (126783239/128000000:ℚ) (9849753781594,9849753781598) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw631,pw690,![pw691,pw692,pw693,pw694]⟩

private def pw695 := cornerPower qLo qHi (125632227/128000000:ℚ) (9708400402362,9708400402367) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (125367773/128000000:ℚ) (9676029991534,9676029991539) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (128367773/128000000:ℚ) (10045577818228,10045577818232) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (127367773/128000000:ℚ) (9921827540559,9921827540562) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw667,pw690,![pw695,pw696,pw697,pw698]⟩

private def pw699 := cornerPower (2-qHi) (2-qLo) (128/125:ℚ) (10098918520065,10098918520070) (by decide +kernel)

private def gap62Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (63/64:ℚ) pw699.cert.values.hi

private theorem gap62 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap62Cap:ℝ) :=
  momentBlendGap_rational_separated pw699 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110001 : CornerCheck form profiles criticalQ box_1111111111110001 :=
  cornerCheck_sharp box_1111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt153 pt158 pt157 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw93,pw149,pw171] (by decide +kernel) (gx:=gap60Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_111111111111000 : CornerCheck form profiles criticalQ box_111111111111000 :=
  cornerCheck_split box_111111111111000 true check_1111111111110000 check_1111111111110001

private def box_111111111111001 : RayRectangle := box_11111111111100.half false true

private def box_1111111111110010 : RayRectangle := box_111111111111001.half true false

private def pw700 := cornerPower qLo qHi (62463159/64000000:ℚ) (9622082780948,9622082780953) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (62536841/64000000:ℚ) (9640078753775,9640078753780) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (63536841/64000000:ℚ) (9885541518820,9885541518824) (by decide +kernel)

private def pw703 := cornerPower qLo qHi (64536841/64000000:ℚ) (10133274679333,10133274679337) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw690,pw631,![pw700,pw701,pw702,pw703]⟩

private def pw704 := cornerPower qLo qHi (250974011/256000000:ℚ) (9690619669644,9690619669649) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (251025989/256000000:ℚ) (9693800845366,9693800845371) (by decide +kernel)

private def pw706 := cornerPower qLo qHi (255025989/256000000:ℚ) (9939763590721,9939763590724) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (257025989/256000000:ℚ) (10063596062866,10063596062870) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw690,pw667,![pw704,pw705,pw706,pw707]⟩

private theorem check_1111111111110010 : CornerCheck form profiles criticalQ box_1111111111110010 :=
  cornerCheck_sharp box_1111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt156 pt157 pt160 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw93,pw171,pw149] (by decide +kernel) (gx:=gap62Cap) (gy:=gap60Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap60) hp (by decide +kernel)

private def box_1111111111110011 : RayRectangle := box_111111111111001.half true true

private def box_11111111111100110 : RayRectangle := box_1111111111110011.half false false

private def pw708 := cornerPower qLo qHi (251/256:ℚ) (9692210209335,9692210209340) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (50111709/51200000:ℚ) (9665206027925,9665206027930) (by decide +kernel)

private def pw710 := cornerPower qLo qHi (50088291/51200000:ℚ) (9658048198785,9658048198790) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (51088291/51200000:ℚ) (9965441102306,9965441102309) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (51288291/51200000:ℚ) (10027345407624,10027345407627) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw708,pw667,![pw709,pw710,pw711,pw712]⟩

private def pw713 := cornerPower qLo qHi (3145999/3200000:ℚ) (9733855867653,9733855867658) (by decide +kernel)

private def pw714 := cornerPower qLo qHi (3141501/3200000:ℚ) (9711807162585,9711807162590) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (3204001/3200000:ℚ) (10019824229944,10019824229947) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (3191501/3200000:ℚ) (9957937098982,9957937098985) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw708,pw690,![pw713,pw714,pw715,pw716]⟩

private def gap63Cap : ℚ := cornerBlendUpper qHi (125/128:ℚ) (251/256:ℚ) pw699.cert.values.hi

private theorem gap63 : MomentBlendGap criticalQ ((125/128:ℚ):ℝ) ((251/256:ℚ):ℝ) (gap63Cap:ℝ) :=
  momentBlendGap_rational_separated pw699 (B:=(125/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100110 : CornerCheck form profiles criticalQ box_11111111111100110 :=
  cornerCheck_sharp box_11111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt157 pt159 pt162 pt163 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw93,pw149,pw149] (by decide +kernel) (gx:=gap63Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap63) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private def box_11111111111100111 : RayRectangle := box_1111111111110011.half false true

private def pw717 := cornerPower qLo qHi (126047693/128000000:ℚ) (9759335925622,9759335925626) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (125952307/128000000:ℚ) (9747633042989,9747633042993) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (127952307/128000000:ℚ) (9994095048575,9994095048578) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw690,pw690,![pw717,pw718,pw719,pw719]⟩

private def pw720 := cornerPower (2-qHi) (2-qLo) (256/251:ℚ) (10082200096491,10082200096496) (by decide +kernel)

private def gap64Cap : ℚ := cornerBlendUpper qHi (251/256:ℚ) (63/64:ℚ) pw720.cert.values.hi

private theorem gap64 : MomentBlendGap criticalQ ((251/256:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap64Cap:ℝ) :=
  momentBlendGap_rational_separated pw720 (B:=(251/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111100111 : CornerCheck form profiles criticalQ box_11111111111100111 :=
  cornerCheck_sharp box_11111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt162 pt163 pt161 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw93,pw149,pw149] (by decide +kernel) (gx:=gap64Cap) (gy:=gap62Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap64) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap62) hp (by decide +kernel)

private theorem check_1111111111110011 : CornerCheck form profiles criticalQ box_1111111111110011 :=
  cornerCheck_split box_1111111111110011 false check_11111111111100110 check_11111111111100111

private theorem check_111111111111001 : CornerCheck form profiles criticalQ box_111111111111001 :=
  cornerCheck_split box_111111111111001 true check_1111111111110010 check_1111111111110011

private theorem check_11111111111100 : CornerCheck form profiles criticalQ box_11111111111100 :=
  cornerCheck_split box_11111111111100 false check_111111111111000 check_111111111111001

private def box_11111111111101 : RayRectangle := box_1111111111110.half true true

private def pw721 := cornerPower qLo qHi (31792267/32000000:ℚ) (9897305215197,9897305215200) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (31707733/32000000:ℚ) (9855627118894,9855627118898) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (32207733/32000000:ℚ) (10103085498773,10103085498777) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw690,pw0,![pw721,pw722,pw723,pw722]⟩

private def gap65Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw44.cert.values.hi

private theorem gap65 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap65Cap:ℝ) :=
  momentBlendGap_rational_separated pw44 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap66Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw93.cert.values.hi

private theorem gap66 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap66Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111101 : CornerCheck form profiles criticalQ box_11111111111101 :=
  cornerCheck_sharp box_11111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt158 pt151 pt164 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw171] (by decide +kernel) (gx:=gap65Cap) (gy:=gap66Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) hp (by decide +kernel)

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_split box_1111111111110 true check_11111111111100 check_11111111111101

private def box_1111111111111 : RayRectangle := box_111111111111.half false true

private def box_11111111111110 : RayRectangle := box_1111111111111.half true false

private def pw724 := cornerPower qLo qHi (1015029/1024000:ℚ) (9861501748276,9861501748280) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (1016971/1024000:ℚ) (9891422721580,9891422721584) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (1032971/1024000:ℚ) (10139209842724,10139209842728) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw0,pw690,![pw724,pw725,pw725,pw726]⟩

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt160 pt164 pt152 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw171,pw121] (by decide +kernel) (gx:=gap66Cap) (gy:=gap65Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap66) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap65) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half true true

private def box_111111111111110 : RayRectangle := box_11111111111111.half false false

private def box_1111111111111100 : RayRectangle := box_111111111111110.half true false

private def box_11111111111111000 : RayRectangle := box_1111111111111100.half false false

private def box_111111111111110000 : RayRectangle := box_11111111111111000.half true false

private def box_1111111111111100000 : RayRectangle := box_111111111111110000.half false false

private def pw727 := cornerPower qLo qHi (253/256:ℚ) (9814899862368,9814899862372) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (505312147/512000000:ℚ) (9793761212642,9793761212647) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (504687853/512000000:ℚ) (9774590381670,9774590381675) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (512687853/512000000:ℚ) (10021301748445,10021301748448) (by decide +kernel)

private def pw731 := cornerPower qLo qHi (510687853/512000000:ℚ) (9959411242976,9959411242980) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw690,pw727,![pw728,pw729,pw730,pw731]⟩

private def pw732 := cornerPower qLo qHi (505/512:ℚ) (9784174064243,9784174064248) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (252303119/256000000:ℚ) (9772085171600,9772085171604) (by decide +kernel)

private def pw734 := cornerPower qLo qHi (252196881/256000000:ℚ) (9765564234522,9765564234527) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (255696881/256000000:ℚ) (9981239615619,9981239615622) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (256196881/256000000:ℚ) (10012192155708,10012192155711) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw732,pw690,![pw733,pw734,pw735,pw736]⟩

private def pw737 := cornerPower qLo qHi (505727613/512000000:ℚ) (9806527031173,9806527031178) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (505272387/512000000:ℚ) (9792539848557,9792539848562) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (512272387/512000000:ℚ) (10008433405323,10008433405326) (by decide +kernel)

private def pw740 := cornerPower qLo qHi (511272387/512000000:ℚ) (9977485158572,9977485158576) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw732,pw727,![pw737,pw738,pw739,pw740]⟩

private def pw741 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap67Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (505/512:ℚ) pw93.cert.values.hi

private theorem gap67 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((505/512:ℚ):ℝ) (gap67Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap68Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (253/256:ℚ) pw93.cert.values.hi

private theorem gap68 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap68Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100000 : CornerCheck form profiles criticalQ box_1111111111111100000 :=
  cornerCheck_sharp box_1111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt164 pt167 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap67Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap67) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_1111111111111100001 : RayRectangle := box_111111111111110000.half false true

private def pw742 := cornerPower qLo qHi (63127713/64000000:ℚ) (9784840559439,9784840559444) (by decide +kernel)

private def pw743 := cornerPower qLo qHi (63122287/64000000:ℚ) (9783507585803,9783507585807) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (63872287/64000000:ℚ) (9968390290559,9968390290562) (by decide +kernel)

private def pw745 := cornerPower qLo qHi (64122287/64000000:ℚ) (10030301343430,10030301343433) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw727,pw690,![pw742,pw743,pw744,pw745]⟩

private def pw746 := cornerPower qLo qHi (506143079/512000000:ℚ) (9819298985910,9819298985914) (by decide +kernel)

private def pw747 := cornerPower qLo qHi (505856921/512000000:ℚ) (9810501466411,9810501466415) (by decide +kernel)

private def pw748 := cornerPower qLo qHi (511856921/512000000:ℚ) (9995571165747,9995571165750) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw727,pw727,![pw746,pw747,pw748,pw748]⟩

private def pw749 := cornerPower (2-qHi) (2-qLo) (512/505:ℚ) (10057298405635,10057298405639) (by decide +kernel)

private def gap69Cap : ℚ := cornerBlendUpper qHi (505/512:ℚ) (253/256:ℚ) pw749.cert.values.hi

private theorem gap69 : MomentBlendGap criticalQ ((505/512:ℚ):ℝ) ((253/256:ℚ):ℝ) (gap69Cap:ℝ) :=
  momentBlendGap_rational_separated pw749 (B:=(505/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100001 : CornerCheck form profiles criticalQ box_1111111111111100001 :=
  cornerCheck_sharp box_1111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt168 pt169 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap69Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap69) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private theorem check_111111111111110000 : CornerCheck form profiles criticalQ box_111111111111110000 :=
  cornerCheck_split box_111111111111110000 false check_1111111111111100000 check_1111111111111100001

private def box_111111111111110001 : RayRectangle := box_11111111111111000.half true true

private def pw750 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw751 := cornerPower qLo qHi (253216761/256000000:ℚ) (9828231217305,9828231217309) (by decide +kernel)

private def pw752 := cornerPower qLo qHi (252783239/256000000:ℚ) (9801575187088,9801575187092) (by decide +kernel)

private def pw753 := cornerPower qLo qHi (256783239/256000000:ℚ) (10048535736350,10048535736354) (by decide +kernel)

private def pw754 := cornerPower qLo qHi (254783239/256000000:ℚ) (9924771959051,9924771959054) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw690,pw750,![pw751,pw752,pw753,pw754]⟩

private def pw755 := cornerPower qLo qHi (253632227/256000000:ℚ) (9853802099539,9853802099543) (by decide +kernel)

private def pw756 := cornerPower qLo qHi (253367773/256000000:ℚ) (9837522787392,9837522787396) (by decide +kernel)

private def pw757 := cornerPower qLo qHi (256367773/256000000:ℚ) (10022779347349,10022779347352) (by decide +kernel)

private def pw758 := cornerPower qLo qHi (255367773/256000000:ℚ) (9960885467505,9960885467508) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw727,pw750,![pw755,pw756,pw757,pw758]⟩

private def pw759 := cornerPower (2-qHi) (2-qLo) (256/253:ℚ) (10049044312208,10049044312213) (by decide +kernel)

private def gap70Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (127/128:ℚ) pw759.cert.values.hi

private theorem gap70 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap70Cap:ℝ) :=
  momentBlendGap_rational_separated pw759 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110001 : CornerCheck form profiles criticalQ box_111111111111110001 :=
  cornerCheck_sharp box_111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt167 pt172 pt171 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw171] (by decide +kernel) (gx:=gap68Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_11111111111111000 : CornerCheck form profiles criticalQ box_11111111111111000 :=
  cornerCheck_split box_11111111111111000 true check_111111111111110000 check_111111111111110001

private def box_11111111111111001 : RayRectangle := box_1111111111111100.half false true

private def box_111111111111110010 : RayRectangle := box_11111111111111001.half true false

private def pw760 := cornerPower qLo qHi (126463159/128000000:ℚ) (9810369752316,9810369752320) (by decide +kernel)

private def pw761 := cornerPower qLo qHi (126536841/128000000:ℚ) (9819430744238,9819430744242) (by decide +kernel)

private def pw762 := cornerPower qLo qHi (127536841/128000000:ℚ) (9942709972372,9942709972375) (by decide +kernel)

private def pw763 := cornerPower qLo qHi (128536841/128000000:ℚ) (10066555937790,10066555937793) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw750,pw690,![pw760,pw761,pw762,pw763]⟩

private def pw764 := cornerPower qLo qHi (506974011/512000000:ℚ) (9844861295639,9844861295643) (by decide +kernel)

private def pw765 := cornerPower qLo qHi (507025989/512000000:ℚ) (9846461131709,9846461131713) (by decide +kernel)

private def pw766 := cornerPower qLo qHi (511025989/512000000:ℚ) (9969865005459,9969865005462) (by decide +kernel)

private def pw767 := cornerPower qLo qHi (513025989/512000000:ℚ) (10031779431911,10031779431915) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw750,pw727,![pw764,pw765,pw766,pw767]⟩

private theorem check_111111111111110010 : CornerCheck form profiles criticalQ box_111111111111110010 :=
  cornerCheck_sharp box_111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt170 pt171 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw171,pw149] (by decide +kernel) (gx:=gap70Cap) (gy:=gap68Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap68) hp (by decide +kernel)

private def box_111111111111110011 : RayRectangle := box_11111111111111001.half true true

private def box_1111111111111100110 : RayRectangle := box_111111111111110011.half false false

private def pw768 := cornerPower qLo qHi (507/512:ℚ) (9845661201681,9845661201685) (by decide +kernel)

private def pw769 := cornerPower qLo qHi (101311709/102400000:ℚ) (9832077074761,9832077074765) (by decide +kernel)

private def pw770 := cornerPower qLo qHi (101288291/102400000:ℚ) (9828475229401,9828475229405) (by decide +kernel)

private def pw771 := cornerPower qLo qHi (102288291/102400000:ℚ) (9982715031773,9982715031776) (by decide +kernel)

private def pw772 := cornerPower qLo qHi (102488291/102400000:ℚ) (10013669258768,10013669258771) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw768,pw727,![pw769,pw770,pw771,pw772]⟩

private def pw773 := cornerPower qLo qHi (6345999/6400000:ℚ) (9866596734423,9866596734427) (by decide +kernel)

private def pw774 := cornerPower qLo qHi (6341501/6400000:ℚ) (9855514795040,9855514795044) (by decide +kernel)

private def pw775 := cornerPower qLo qHi (6404001/6400000:ℚ) (10009910303708,10009910303711) (by decide +kernel)

private def pw776 := cornerPower qLo qHi (6391501/6400000:ℚ) (9978960369886,9978960369889) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw768,pw750,![pw773,pw774,pw775,pw776]⟩

private def gap71Cap : ℚ := cornerBlendUpper qHi (253/256:ℚ) (507/512:ℚ) pw759.cert.values.hi

private theorem gap71 : MomentBlendGap criticalQ ((253/256:ℚ):ℝ) ((507/512:ℚ):ℝ) (gap71Cap:ℝ) :=
  momentBlendGap_rational_separated pw759 (B:=(253/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100110 : CornerCheck form profiles criticalQ box_1111111111111100110 :=
  cornerCheck_sharp box_1111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt171 pt173 pt176 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap71Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap71) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private def box_1111111111111100111 : RayRectangle := box_111111111111110011.half false true

private def pw777 := cornerPower qLo qHi (254047693/256000000:ℚ) (9879397495707,9879397495711) (by decide +kernel)

private def pw778 := cornerPower qLo qHi (253952307/256000000:ℚ) (9873518933275,9873518933279) (by decide +kernel)

private def pw779 := cornerPower qLo qHi (255952307/256000000:ℚ) (9997047363378,9997047363381) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw750,pw750,![pw777,pw778,pw779,pw779]⟩

private def pw780 := cornerPower (2-qHi) (2-qLo) (512/507:ℚ) (10040813269273,10040813269277) (by decide +kernel)

private def gap72Cap : ℚ := cornerBlendUpper qHi (507/512:ℚ) (127/128:ℚ) pw780.cert.values.hi

private theorem gap72 : MomentBlendGap criticalQ ((507/512:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap72Cap:ℝ) :=
  momentBlendGap_rational_separated pw780 (B:=(507/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111100111 : CornerCheck form profiles criticalQ box_1111111111111100111 :=
  cornerCheck_sharp box_1111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt176 pt177 pt175 pt178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap72Cap) (gy:=gap70Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap72) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap70) hp (by decide +kernel)

private theorem check_111111111111110011 : CornerCheck form profiles criticalQ box_111111111111110011 :=
  cornerCheck_split box_111111111111110011 false check_1111111111111100110 check_1111111111111100111

private theorem check_11111111111111001 : CornerCheck form profiles criticalQ box_11111111111111001 :=
  cornerCheck_split box_11111111111111001 true check_111111111111110010 check_111111111111110011

private theorem check_1111111111111100 : CornerCheck form profiles criticalQ box_1111111111111100 :=
  cornerCheck_split box_1111111111111100 false check_11111111111111000 check_11111111111111001

private def box_1111111111111101 : RayRectangle := box_111111111111110.half true true

private def pw781 := cornerPower qLo qHi (63792267/64000000:ℚ) (9948603702482,9948603702485) (by decide +kernel)

private def pw782 := cornerPower qLo qHi (63707733/64000000:ℚ) (9927716699972,9927716699976) (by decide +kernel)

private def pw783 := cornerPower qLo qHi (64207733/64000000:ℚ) (10051493975857,10051493975861) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw750,pw0,![pw781,pw782,pw783,pw782]⟩

private def gap73Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw93.cert.values.hi

private theorem gap73 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap73Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw784 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap74Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw784.cert.values.hi

private theorem gap74 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap74Cap:ℝ) :=
  momentBlendGap_rational_separated pw784 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111101 : CornerCheck form profiles criticalQ box_1111111111111101 :=
  cornerCheck_sharp box_1111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt172 pt165 pt178 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw171] (by decide +kernel) (gx:=gap73Cap) (gy:=gap74Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) hp (by decide +kernel)

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_split box_111111111111110 true check_1111111111111100 check_1111111111111101

private def box_111111111111111 : RayRectangle := box_11111111111111.half false true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half true false

private def pw785 := cornerPower qLo qHi (2039029/2048000:ℚ) (9930661763299,9930661763302) (by decide +kernel)

private def pw786 := cornerPower qLo qHi (2040971/2048000:ℚ) (9945656676301,9945656676304) (by decide +kernel)

private def pw787 := cornerPower qLo qHi (2056971/2048000:ℚ) (10069516133948,10069516133951) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw0,pw750,![pw785,pw786,pw786,pw787]⟩

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt174 pt178 pt166 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw171,pw149] (by decide +kernel) (gx:=gap74Cap) (gy:=gap73Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap74) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap73) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half true true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half false false

private def box_111111111111111100 : RayRectangle := box_11111111111111110.half true false

private def box_1111111111111111000 : RayRectangle := box_111111111111111100.half false false

private def box_11111111111111110000 : RayRectangle := box_1111111111111111000.half true false

private def box_111111111111111100000 : RayRectangle := box_11111111111111110000.half false false

private def pw788 := cornerPower qLo qHi (509/512:ℚ) (9907290387506,9907290387509) (by decide +kernel)

private def pw789 := cornerPower qLo qHi (1017312147/1024000000:ℚ) (9896682329225,9896682329229) (by decide +kernel)

private def pw790 := cornerPower qLo qHi (1016687853/1024000000:ℚ) (9887058108188,9887058108192) (by decide +kernel)

private def pw791 := cornerPower qLo qHi (1024687853/1024000000:ℚ) (10010648783061,10010648783064) (by decide +kernel)

private def pw792 := cornerPower qLo qHi (1022687853/1024000000:ℚ) (9979698005728,9979698005731) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw750,pw788,![pw789,pw790,pw791,pw792]⟩

private def pw793 := cornerPower qLo qHi (1017/1024:ℚ) (9891869786718,9891869786722) (by decide +kernel)

private def pw794 := cornerPower qLo qHi (508303119/512000000:ℚ) (9885800173100,9885800173104) (by decide +kernel)

private def pw795 := cornerPower qLo qHi (508196881/512000000:ℚ) (9882525549551,9882525549555) (by decide +kernel)

private def pw796 := cornerPower qLo qHi (511696881/512000000:ℚ) (9990618182596,9990618182599) (by decide +kernel)

private def pw797 := cornerPower qLo qHi (512196881/512000000:ℚ) (10006095392498,10006095392501) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw793,pw750,![pw794,pw795,pw796,pw797]⟩

private def pw798 := cornerPower qLo qHi (1017727613/1024000000:ℚ) (9903089137826,9903089137830) (by decide +kernel)

private def pw799 := cornerPower qLo qHi (1017272387/1024000000:ℚ) (9896069279358,9896069279361) (by decide +kernel)

private def pw800 := cornerPower qLo qHi (1024272387/1024000000:ℚ) (10004216374685,10004216374688) (by decide +kernel)

private def pw801 := cornerPower qLo qHi (1023272387/1024000000:ℚ) (9988740238044,9988740238047) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw793,pw788,![pw798,pw799,pw800,pw801]⟩

private def pw802 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap75Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1017/1024:ℚ) pw784.cert.values.hi

private theorem gap75 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1017/1024:ℚ):ℝ) (gap75Cap:ℝ) :=
  momentBlendGap_rational_separated pw784 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap76Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (509/512:ℚ) pw784.cert.values.hi

private theorem gap76 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap76Cap:ℝ) :=
  momentBlendGap_rational_separated pw784 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100000 : CornerCheck form profiles criticalQ box_111111111111111100000 :=
  cornerCheck_sharp box_111111111111111100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt178 pt181 pt182 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap75Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap75) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_111111111111111100001 : RayRectangle := box_11111111111111110000.half false true

private def pw803 := cornerPower qLo qHi (127127713/128000000:ℚ) (9892204381313,9892204381317) (by decide +kernel)

private def pw804 := cornerPower qLo qHi (127122287/128000000:ℚ) (9891535196301,9891535196304) (by decide +kernel)

private def pw805 := cornerPower qLo qHi (127872287/128000000:ℚ) (9984190528413,9984190528416) (by decide +kernel)

private def pw806 := cornerPower qLo qHi (128122287/128000000:ℚ) (10015146442248,10015146442251) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw788,pw750,![pw803,pw804,pw805,pw806]⟩

private def pw807 := cornerPower qLo qHi (1018143079/1024000000:ℚ) (9909497476548,9909497476551) (by decide +kernel)

private def pw808 := cornerPower qLo qHi (1017856921/1024000000:ℚ) (9905083479915,9905083479918) (by decide +kernel)

private def pw809 := cornerPower qLo qHi (1023856921/1024000000:ℚ) (9997785492363,9997785492366) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw788,pw788,![pw807,pw808,pw809,pw809]⟩

private def pw810 := cornerPower (2-qHi) (2-qLo) (1024/1017:ℚ) (10028509684893,10028509684897) (by decide +kernel)

private def gap77Cap : ℚ := cornerBlendUpper qHi (1017/1024:ℚ) (509/512:ℚ) pw810.cert.values.hi

private theorem gap77 : MomentBlendGap criticalQ ((1017/1024:ℚ):ℝ) ((509/512:ℚ):ℝ) (gap77Cap:ℝ) :=
  momentBlendGap_rational_separated pw810 (B:=(1017/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100001 : CornerCheck form profiles criticalQ box_111111111111111100001 :=
  cornerCheck_sharp box_111111111111111100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt182 pt183 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap77Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap77) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private theorem check_11111111111111110000 : CornerCheck form profiles criticalQ box_11111111111111110000 :=
  cornerCheck_split box_11111111111111110000 false check_111111111111111100000 check_111111111111111100001

private def box_11111111111111110001 : RayRectangle := box_1111111111111111000.half true true

private def pw811 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw812 := cornerPower qLo qHi (509216761/512000000:ℚ) (9913978311590,9913978311593) (by decide +kernel)

private def pw813 := cornerPower qLo qHi (508783239/512000000:ℚ) (9900604129244,9900604129248) (by decide +kernel)

private def pw814 := cornerPower qLo qHi (512783239/512000000:ℚ) (10024257026653,10024257026656) (by decide +kernel)

private def pw815 := cornerPower qLo qHi (510783239/512000000:ℚ) (9962359772564,9962359772567) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw750,pw811,![pw812,pw813,pw814,pw815]⟩

private def pw816 := cornerPower qLo qHi (509632227/512000000:ℚ) (9926801716852,9926801716855) (by decide +kernel)

private def pw817 := cornerPower qLo qHi (509367773/512000000:ℚ) (9918638606407,9918638606411) (by decide +kernel)

private def pw818 := cornerPower qLo qHi (512367773/512000000:ℚ) (10011387282521,10011387282524) (by decide +kernel)

private def pw819 := cornerPower qLo qHi (511367773/512000000:ℚ) (9980435661692,9980435661695) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw788,pw811,![pw816,pw817,pw818,pw819]⟩

private def pw820 := cornerPower (2-qHi) (2-qLo) (512/509:ℚ) (10024419897030,10024419897033) (by decide +kernel)

private def gap78Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (255/256:ℚ) pw820.cert.values.hi

private theorem gap78 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap78Cap:ℝ) :=
  momentBlendGap_rational_separated pw820 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110001 : CornerCheck form profiles criticalQ box_11111111111111110001 :=
  cornerCheck_sharp box_11111111111111110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt181 pt186 pt185 pt187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw171] (by decide +kernel) (gx:=gap76Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_1111111111111111000 : CornerCheck form profiles criticalQ box_1111111111111111000 :=
  cornerCheck_split box_1111111111111111000 true check_11111111111111110000 check_11111111111111110001

private def box_1111111111111111001 : RayRectangle := box_111111111111111100.half false true

private def box_11111111111111110010 : RayRectangle := box_1111111111111111001.half true false

private def pw821 := cornerPower qLo qHi (254463159/256000000:ℚ) (9905017389163,9905017389167) (by decide +kernel)

private def pw822 := cornerPower qLo qHi (254536841/256000000:ℚ) (9909563578330,9909563578334) (by decide +kernel)

private def pw823 := cornerPower qLo qHi (255536841/256000000:ℚ) (9971339800871,9971339800874) (by decide +kernel)

private def pw824 := cornerPower qLo qHi (256536841/256000000:ℚ) (10033257600774,10033257600777) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw811,pw750,![pw821,pw822,pw823,pw824]⟩

private def pw825 := cornerPower qLo qHi (1018974011/1024000000:ℚ) (9922318743315,9922318743318) (by decide +kernel)

private def pw826 := cornerPower qLo qHi (1019025989/1024000000:ℚ) (9923120966302,9923120966306) (by decide +kernel)

private def pw827 := cornerPower qLo qHi (1023025989/1024000000:ℚ) (9984928306913,9984928306916) (by decide +kernel)

private def pw828 := cornerPower qLo qHi (1025025989/1024000000:ℚ) (10015885064144,10015885064147) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw811,pw788,![pw825,pw826,pw827,pw828]⟩

private theorem check_11111111111111110010 : CornerCheck form profiles criticalQ box_11111111111111110010 :=
  cornerCheck_sharp box_11111111111111110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt184 pt185 pt188 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw171,pw149] (by decide +kernel) (gx:=gap78Cap) (gy:=gap76Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap76) hp (by decide +kernel)

private def box_11111111111111110011 : RayRectangle := box_1111111111111111001.half true true

private def box_111111111111111100110 : RayRectangle := box_11111111111111110011.half false false

private def pw829 := cornerPower qLo qHi (1019/1024:ℚ) (9922719851816,9922719851820) (by decide +kernel)

private def pw830 := cornerPower qLo qHi (203711709/204800000:ℚ) (9915907345130,9915907345134) (by decide +kernel)

private def pw831 := cornerPower qLo qHi (203688291/204800000:ℚ) (9914100709137,9914100709140) (by decide +kernel)

private def pw832 := cornerPower qLo qHi (204688291/204800000:ℚ) (9991356136354,9991356136357) (by decide +kernel)

private def pw833 := cornerPower qLo qHi (204888291/204800000:ℚ) (10006833767969,10006833767972) (by decide +kernel)

private def pt190 : CornerPoint qLo qHi := ⟨pw829,pw788,![pw830,pw831,pw832,pw833]⟩

private def pw834 := cornerPower qLo qHi (12745999/12800000:ℚ) (9933215713355,9933215713359) (by decide +kernel)

private def pw835 := cornerPower qLo qHi (12741501/12800000:ℚ) (9927660386720,9927660386724) (by decide +kernel)

private def pw836 := cornerPower qLo qHi (12804001/12800000:ℚ) (10004954698979,10004954698982) (by decide +kernel)

private def pw837 := cornerPower qLo qHi (12791501/12800000:ℚ) (9989478140605,9989478140608) (by decide +kernel)

private def pt191 : CornerPoint qLo qHi := ⟨pw829,pw811,![pw834,pw835,pw836,pw837]⟩

private def gap79Cap : ℚ := cornerBlendUpper qHi (509/512:ℚ) (1019/1024:ℚ) pw820.cert.values.hi

private theorem gap79 : MomentBlendGap criticalQ ((509/512:ℚ):ℝ) ((1019/1024:ℚ):ℝ) (gap79Cap:ℝ) :=
  momentBlendGap_rational_separated pw820 (B:=(509/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100110 : CornerCheck form profiles criticalQ box_111111111111111100110 :=
  cornerCheck_sharp box_111111111111111100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt185 pt187 pt190 pt191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap79Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap79) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private def box_111111111111111100111 : RayRectangle := box_11111111111111110011.half false true

private def pw838 := cornerPower qLo qHi (510047693/512000000:ℚ) (9939631238763,9939631238766) (by decide +kernel)

private def pw839 := cornerPower qLo qHi (509952307/512000000:ℚ) (9936685193893,9936685193897) (by decide +kernel)

private def pw840 := cornerPower qLo qHi (511952307/512000000:ℚ) (9998523641462,9998523641465) (by decide +kernel)

private def pt192 : CornerPoint qLo qHi := ⟨pw811,pw811,![pw838,pw839,pw840,pw840]⟩

private def pw841 := cornerPower (2-qHi) (2-qLo) (1024/1019:ℚ) (10020335790094,10020335790098) (by decide +kernel)

private def gap80Cap : ℚ := cornerBlendUpper qHi (1019/1024:ℚ) (255/256:ℚ) pw841.cert.values.hi

private theorem gap80 : MomentBlendGap criticalQ ((1019/1024:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap80Cap:ℝ) :=
  momentBlendGap_rational_separated pw841 (B:=(1019/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111100111 : CornerCheck form profiles criticalQ box_111111111111111100111 :=
  cornerCheck_sharp box_111111111111111100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt190 pt191 pt189 pt192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw149] (by decide +kernel) (gx:=gap80Cap) (gy:=gap78Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap80) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap78) hp (by decide +kernel)

private theorem check_11111111111111110011 : CornerCheck form profiles criticalQ box_11111111111111110011 :=
  cornerCheck_split box_11111111111111110011 false check_111111111111111100110 check_111111111111111100111

private theorem check_1111111111111111001 : CornerCheck form profiles criticalQ box_1111111111111111001 :=
  cornerCheck_split box_1111111111111111001 true check_11111111111111110010 check_11111111111111110011

private theorem check_111111111111111100 : CornerCheck form profiles criticalQ box_111111111111111100 :=
  cornerCheck_split box_111111111111111100 false check_1111111111111111000 check_1111111111111111001

private def box_111111111111111101 : RayRectangle := box_11111111111111110.half true true

private def pw842 := cornerPower qLo qHi (127792267/128000000:ℚ) (9974289633218,9974289633222) (by decide +kernel)

private def pw843 := cornerPower qLo qHi (127707733/128000000:ℚ) (9963834158151,9963834158154) (by decide +kernel)

private def pw844 := cornerPower qLo qHi (128207733/128000000:ℚ) (10025734786355,10025734786358) (by decide +kernel)

private def pt193 : CornerPoint qLo qHi := ⟨pw811,pw0,![pw842,pw843,pw844,pw843]⟩

private def gap81Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw784.cert.values.hi

private theorem gap81 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap81Cap:ℝ) :=
  momentBlendGap_rational_separated pw784 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw845 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap82Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw845.cert.values.hi

private theorem gap82 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap82Cap:ℝ) :=
  momentBlendGap_rational_separated pw845 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111101 : CornerCheck form profiles criticalQ box_111111111111111101 :=
  cornerCheck_sharp box_111111111111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt186 pt179 pt192 pt193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw149,pw171] (by decide +kernel) (gx:=gap81Cap) (gy:=gap82Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) hp (by decide +kernel)

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_split box_11111111111111110 true check_111111111111111100 check_111111111111111101

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half false true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half true false

private def pw846 := cornerPower qLo qHi (4087029/4096000:ℚ) (9965308624263,9965308624266) (by decide +kernel)

private def pw847 := cornerPower qLo qHi (4088971/4096000:ℚ) (9972814676792,9972814676795) (by decide +kernel)

private def pw848 := cornerPower qLo qHi (4104971/4096000:ℚ) (10034735850015,10034735850018) (by decide +kernel)

private def pt194 : CornerPoint qLo qHi := ⟨pw0,pw811,![pw846,pw847,pw847,pw848]⟩

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt188 pt192 pt180 pt194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw171,pw149] (by decide +kernel) (gx:=gap82Cap) (gy:=gap81Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap82) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap81) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half true true

private theorem check_111111111111111111 : CornerCheck form profiles criticalQ box_111111111111111111 :=
  cornerCheck_diagonal (f:=form) (ps:=profiles) (d:=diagRadius) box_111111111111111111 qOne qTwo hd₀ hd₁ (by decide +kernel) diagSound

private theorem check_11111111111111111 : CornerCheck form profiles criticalQ box_11111111111111111 :=
  cornerCheck_split box_11111111111111111 true check_111111111111111110 check_111111111111111111

private theorem check_1111111111111111 : CornerCheck form profiles criticalQ box_1111111111111111 :=
  cornerCheck_split box_1111111111111111 false check_11111111111111110 check_11111111111111111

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(16077307/100000000:ℚ), (10261017/25000000:ℚ), (343029/800000:ℚ)], ![(14077307/100000000:ℚ), (10261017/25000000:ℚ), (359029/800000:ℚ)], ![(13952307/100000000:ℚ), (10792267/25000000:ℚ), (343029/800000:ℚ)], ![(9952307/100000000:ℚ), (11292267/25000000:ℚ), (359029/800000:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)]]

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

end HlawkaHalfThinBandBox1101Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (279/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (59/160:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(49/100:ℚ), (37/100:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(49/100:ℚ), (41/100:ℚ), (1/20:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (271/800:ℚ), (73/800:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (287/800:ℚ), (73/800:ℚ), (1/20:ℚ)], ![(1/2:ℚ), (9/25:ℚ), (7/100:ℚ), (7/100:ℚ)], ![(1/2:ℚ), (2/5:ℚ), (1/20:ℚ), (1/20:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(16077307/100000000:ℚ), (10261017/25000000:ℚ), (343029/800000:ℚ)], ![(14077307/100000000:ℚ), (10261017/25000000:ℚ), (359029/800000:ℚ)], ![(13952307/100000000:ℚ), (10792267/25000000:ℚ), (343029/800000:ℚ)], ![(9952307/100000000:ℚ), (11292267/25000000:ℚ), (359029/800000:ℚ)], ![(129/800:ℚ), (327/800:ℚ), (43/100:ℚ)], ![(113/800:ℚ), (327/800:ℚ), (9/20:ℚ)], ![(7/50:ℚ), (43/100:ℚ), (43/100:ℚ)], ![(1/10:ℚ), (9/20:ℚ), (9/20:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 0 HlawkaHalfThinBandBox1101Chart0.center x y,?_⟩
  intro j
  have H := HlawkaHalfThinBandBox1101Chart0.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

