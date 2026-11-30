-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_half_thin_band_g13
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:50.501858+00:00
-- url     : https://prove2.me/submissions/71fdf9b7-0908-4276-a544-a9a84b139a07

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

namespace HlawkaHalfThinBandBox010Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(36373/40000:ℚ), (43913/50000:ℚ), (-157517/200000:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)] ![(1076373/4000000:ℚ), (1343913/5000000:ℚ), (9242483/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)] ![(1036373/4000000:ℚ), (1293913/5000000:ℚ), (9642483/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)] ![(846373/4000000:ℚ), (1631413/5000000:ℚ), (9242483/20000000:ℚ)],
  cornerProfileOf 0 ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)] ![(846373/4000000:ℚ), (1531413/5000000:ℚ), (9642483/20000000:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)] ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (49/200:ℚ), (49/200:ℚ), (1/100:ℚ)] ![(51/200:ℚ), (51/200:ℚ), (49/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)] ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)],
  cornerProfileOf 0 ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)] ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)]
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

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (36373/40000:ℚ) (8601444096612,8601444096624) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (43627/40000:ℚ) (11474815984688,11474815984702) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (369943/800000:ℚ) (2945158088265,2945158088293) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (830057/800000:ℚ) (10602000428480,10602000428487) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (769943/800000:ℚ) (9411088024594,9411088024601) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (87889/100000:ℚ) (8149638062987,8149638063001) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (62111/100000:ℚ) (4700887551227,4700887551254) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (137889/100000:ℚ) (16639842781843,16639842781903) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (69119/160000:ℚ) (2643902582780,2643902582807) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (90881/160000:ℚ) (4079988114969,4079988114996) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (149119/160000:ℚ) (8943772670155,8943772670164) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (64/89:ℚ) (8720923285107,8720923285141) (by decide +kernel)

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_sharp box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (169691/200000:ℚ) (7706893285377,7706893285394) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (30309/200000:ℚ) (502561463999,502561464012) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (369691/200000:ℚ) (26477810723110,26477810723286) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (321247/800000:ℚ) (2354817055005,2354817055031) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (78753/800000:ℚ) (253643355465,253643355474) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (721247/800000:ℚ) (8485300548439,8485300548452) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (1121247/800000:ℚ) (17075499781866,17075499781930) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (64/119:ℚ) (7730411260646,7730411260700) (by decide +kernel)

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_sharp box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw31 := cornerPower qLo qHi (382369/1600000:ℚ) (1034494482554,1034494482573) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1617631/1600000:ℚ) (10175215006367,10175215006371) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (1582369/1600000:ℚ) (9825910799539,9825910799544) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw31,pw32,pw33,pw31]⟩

private def pw34 := cornerPower qLo qHi (333673/1600000:ℚ) (833602957211,833602957228) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (866327/1600000:ℚ) (3781860897072,3781860897100) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (1533673/1600000:ℚ) (9350976392574,9350976392581) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (1133673/1600000:ℚ) (5792134085326,5792134085350) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw40 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private def pw42 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_sharp box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw41,pw42,pw29] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw43 := cornerPower qLo qHi (407221/3200000:ℚ) (381023420488,381023420499) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (3192779/3200000:ℚ) (9964257943365,9964257943368) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (3207221/3200000:ℚ) (10035789267486,10035789267490) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw43,pw44,pw45,pw43]⟩

private def pw46 := cornerPower qLo qHi (309829/3200000:ℚ) (247060765759,247060765768) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (1690171/3200000:ℚ) (3635948753507,3635948753534) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (3109829/3200000:ℚ) (9557077699792,9557077699798) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (1909829/3200000:ℚ) (4412878260698,4412878260725) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw46,pw47,pw48,pw49]⟩

private def pw50 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw51.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_sharp box_001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw52,pw52,pw53] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private def pw54 := cornerPower qLo qHi (6213/400000:ℚ) (13588933906,13588933910) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (393787/400000:ℚ) (9754936522841,9754936522845) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (406213/400000:ℚ) (10247300316899,10247300316903) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw54,pw55,pw56,pw54]⟩

private def pw57 := cornerPower qLo qHi (5961/400000:ℚ) (12725774499,12725774502) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (205961/400000:ℚ) (3492166451344,3492166451372) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (394039/400000:ℚ) (9764832618336,9764832618341) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (194039/400000:ℚ) (3177245724503,3177245724531) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw57,pw58,pw59,pw60]⟩

private def gap4Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_sharp box_001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt10 pt9 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw42,pw52,pw62] (by decide +kernel) (gx:=gap0Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw63 := cornerPower qLo qHi (284977/1600000:ℚ) (649189482702,649189482717) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (115023/1600000:ℚ) (154119090083,154119090091) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (1484977/1600000:ℚ) (8884782690252,8884782690262) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (1884977/1600000:ℚ) (12966634102039,12966634102065) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw63,pw64,pw65,pw66]⟩

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_sharp box_00110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw17,pw69] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw70 := cornerPower qLo qHi (12373/64000:ℚ) (739272242706,739272242722) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (19627/64000:ℚ) (1536022076734,1536022076757) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (60373/64000:ℚ) (9116779712659,9116779712668) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw70,pw71,pw72,pw72]⟩

private def pw73 := cornerPower qLo qHi (261133/3200000:ℚ) (188410013637,188410013645) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (938867/3200000:ℚ) (1431972614304,1431972614326) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (3061133/3200000:ℚ) (9320973916311,9320973916319) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2661133/3200000:ℚ) (7465704869881,7465704869899) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private def pw79 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_sharp box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt9 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw78,pw79,pw80] (by decide +kernel) (gx:=gap2Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw81 := cornerPower qLo qHi (753/25000:ℚ) (38818805308,38818805312) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (7003/25000:ℚ) (1330641765428,1330641765450) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (24247/25000:ℚ) (9526832599120,9526832599126) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (17997/25000:ℚ) (5939674198162,5939674198185) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw81,pw82,pw83,pw84]⟩

private def pw85 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_sharp box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw86,pw42,pw87] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw88 := cornerPower qLo qHi (212437/3200000:ℚ) (135844249480,135844249487) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (187563/3200000:ℚ) (111512036906,111512036912) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3012437/3200000:ℚ) (9087057067798,9087057067807) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (3412437/3200000:ℚ) (11072449176656,11072449176666) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw88,pw89,pw90,pw91]⟩

private def gap5Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_sharp box_0011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt14 pt12 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw17,pw94] (by decide +kernel) (gx:=gap5Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw95 := cornerPower qLo qHi (47357/640000:ℚ) (161335921782,161335921790) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (112643/640000:ℚ) (637065671933,637065671948) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (607357/640000:ℚ) (9203741220175,9203741220183) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw95,pw96,pw97,pw97]⟩

private def pw98 := cornerPower qLo qHi (30183/800000:ℚ) (55472680793,55472680798) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (130183/800000:ℚ) (562600957116,562600957130) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (769817/800000:ℚ) (9408647124472,9408647124478) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (669817/800000:ℚ) (7546503639307,7546503639324) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw98,pw99,pw100,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_sharp box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw103,pw79,pw80] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def pw104 := cornerPower qLo qHi (3627/80000:ℚ) (74222508492,74222508497) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (76373/80000:ℚ) (9291007039779,9291007039787) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw104,pw104,pw105,pw105]⟩

private def pw106 := cornerPower (2-qHi) (2-qLo) (64/5:ℚ) (28809363080913,28809363081699) (by decide +kernel)

private def pw107 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw108 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_sharp box_00111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt18 pt16 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw106,pw107,pw17,pw108] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def pw109 := cornerPower qLo qHi (40901/50000:ℚ) (7273343316657,7273343316676) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (15901/50000:ℚ) (1627080103065,1627080103088) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (115901/50000:ℚ) (37905046757731,37905046758074) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw109,pw110,pw109,pw111]⟩

private def pw112 := cornerPower qLo qHi (296899/800000:ℚ) (2078276649223,2078276649248) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (696899/800000:ℚ) (8035794391398,8035794391413) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (1496899/800000:ℚ) (26994312842540,26994312842723) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw112,pw112,pw113,pw114]⟩

private def gap6Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw117 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw118 := cornerPower (2-qHi) (2-qLo) (64/149:ℚ) (7041717942690,7041717942756) (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_sharp box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw116,pw117,pw118] (by decide +kernel) (gx:=gap6Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw119 := cornerPower qLo qHi (157517/200000:ℚ) (6849128670017,6849128670038) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (557517/200000:ℚ) (50777331391619,50777331392177) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw119,pw119,pw119,pw120]⟩

private def pw121 := cornerPower qLo qHi (272551/800000:ℚ) (1814699158592,1814699158616) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (672551/800000:ℚ) (7595382940891,7595382940908) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (1872551/800000:ℚ) (38494250074121,38494250074473) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw121,pw122,pw122,pw123]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw125 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/179:ℚ) (6525502064785,6525502064860) (by decide +kernel)

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_sharp box_0101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt21 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw87,pw125,pw126] (by decide +kernel) (gx:=gap7Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw127 := cornerPower qLo qHi (236281/1600000:ℚ) (482375926996,482375927009) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (636281/1600000:ℚ) (2318827479958,2318827479984) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (1436281/1600000:ℚ) (8427447561851,8427447561863) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2636281/1600000:ℚ) (22066504285794,22066504285914) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw132 := cornerPower (2-qHi) (2-qLo) (8/15:ℚ) (7703609050871,7703609050926) (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_sharp box_01100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw131,pw29,pw132] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def pw133 := cornerPower qLo qHi (260629/1600000:ℚ) (563501945531,563501945545) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (1460629/1600000:ℚ) (8655000223883,8655000223894) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (2260629/1600000:ℚ) (17294883080155,17294883080222) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw133,pw133,pw134,pw135]⟩

private def pw136 := cornerPower qLo qHi (12111/200000:ℚ) (117423070321,117423070327) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (37889/200000:ℚ) (715876131588,715876131603) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (187889/200000:ℚ) (9057370260389,9057370260398) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (237889/200000:ℚ) (13164912993853,13164912993880) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw136,pw137,pw138,pw139]⟩

private def gap8Cap : ℚ := 4*(pw38.cert.values.hi)

private theorem gap8 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw140 := cornerPower (2-qHi) (2-qLo) (64/91:ℚ) (8640856229289,8640856229325) (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_sharp box_011010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt19 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw92,pw17,pw140] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_011011 : RayRectangle := box_01101.half false true

private def pw141 := cornerPower qLo qHi (30309/400000:ℚ) (167520487998,167520488006) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (169691/400000:ℚ) (2568964428457,2568964428484) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (369691/400000:ℚ) (8825936907757,8825936907768) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (569691/400000:ℚ) (17515298290168,17515298290237) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw141,pw142,pw143,pw144]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw145 := cornerPower (2-qHi) (2-qLo) (64/11:ℚ) (20768991272557,20768991272950) (by decide +kernel)

private def pw146 := cornerPower (2-qHi) (2-qLo) (32/53:ℚ) (8110629035285,8110629035332) (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_sharp box_011011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt24 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw67,pw80,pw146] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw147 := cornerPower qLo qHi (42483/400000:ℚ) (286083288004,286083288014) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (357517/400000:ℚ) (8369740781987,8369740782000) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (757517/400000:ℚ) (27514488398475,27514488398666) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw147,pw148,pw148,pw149]⟩

private def pw150 := cornerPower (2-qHi) (2-qLo) (32/75:ℚ) (7022195970531,7022195970598) (by decide +kernel)

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_sharp box_0111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt27 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw116,pw117,pw29,pw150] (by decide +kernel) (gx:=gap7Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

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

private def box_100000 : RayRectangle := box_10000.half true false

private def pw151 := cornerPower qLo qHi (307813/3200000:ℚ) (244517667226,244517667235) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (3107813/3200000:ℚ) (9547259863934,9547259863940) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (3292187/3200000:ℚ) (10460435055353,10460435055359) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw151,pw152,pw153,pw151]⟩

private def pw154 := cornerPower qLo qHi (81041/640000:ℚ) (378038028979,378038028991) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (321041/640000:ℚ) (3350536616090,3350536616118) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (638959/640000:ℚ) (9974231861829,9974231861833) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (238959/640000:ℚ) (2098279618285,2098279618310) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw154,pw155,pw156,pw157]⟩

private def gap10Cap : ℚ := 4*(pw50.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw50 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private theorem check_100000 : CornerCheck form profiles criticalQ box_100000 :=
  cornerCheck_sharp box_100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt29 pt11 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw42,pw158,pw14] (by decide +kernel) (gx:=gap0Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100001 : RayRectangle := box_10000.half true true

private def pw159 := cornerPower qLo qHi (66533/320000:ℚ) (829615154655,829615154672) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (306533/320000:ℚ) (9341237261489,9341237261497) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (333467/320000:ℚ) (10675184753430,10675184753438) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw159,pw160,pw161,pw159]⟩

private def pw162 := cornerPower qLo qHi (381361/1600000:ℚ) (1030175415784,1030175415803) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (781361/1600000:ℚ) (3211082714364,3211082714391) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (1618639/1600000:ℚ) (10185266319330,10185266319334) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (418639/1600000:ℚ) (1194283857606,1194283857626) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw162,pw163,pw164,pw165]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw51.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw51 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100001 : CornerCheck form profiles criticalQ box_100001 :=
  cornerCheck_sharp box_100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw79,pw41,pw116] (by decide +kernel) (gx:=gap0Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_split box_10000 true check_100000 check_100001

private def box_10001 : RayRectangle := box_1000.half true true

private def pw166 := cornerPower qLo qHi (345091/800000:ℚ) (2637793975505,2637793975532) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (745091/800000:ℚ) (8934192319335,8934192319345) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (854909/800000:ℚ) (11109494895803,11109494895814) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (369439/800000:ℚ) (2938801117624,2938801117652) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (830561/800000:ℚ) (10612205276529,10612205276536) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (30561/800000:ℚ) (56577809060,56577809065) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw169,pw169,pw170,pw171]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_sharp box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt32 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw17,pw108,pw67] (by decide +kernel) (gx:=gap0Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def box_10010000 : RayRectangle := box_1001000.half true false

private def pw172 := cornerPower qLo qHi (452893/6400000:ℚ) (150314512023,150314512030) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3252893/6400000:ℚ) (3421081029022,3421081029050) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (6347107/6400000:ℚ) (9869327272943,9869327272947) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (2747107/6400000:ℚ) (2617196326980,2617196327007) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw50,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (110057/1280000:ℚ) (204680356436,204680356444) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (350057/1280000:ℚ) (1281012176375,1281012176395) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1249943/1280000:ℚ) (9630383145936,9630383145942) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (849943/1280000:ℚ) (5225907298129,5225907298155) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw50,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap12Cap : ℚ := 4*(pw180.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw180 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw181 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private def pw182 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private theorem check_10010000 : CornerCheck form profiles criticalQ box_10010000 :=
  cornerCheck_sharp box_10010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt35 pt15 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw181,pw42,pw182] (by decide +kernel) (gx:=gap2Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010001 : RayRectangle := box_1001000.half true true

private def pw183 := cornerPower qLo qHi (453901/3200000:ℚ) (452535336498,452535336510) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (853901/3200000:ℚ) (1232082309456,1232082309476) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (3146099/3200000:ℚ) (9734346266409,9734346266414) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1946099/3200000:ℚ) (4546443484660,4546443484687) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw187.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw188 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw189 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_10010001 : CornerCheck form profiles criticalQ box_10010001 :=
  cornerCheck_sharp box_10010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt30 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw181,pw42,pw189] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_split box_1001000 true check_10010000 check_10010001

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw190 := cornerPower qLo qHi (405709/1600000:ℚ) (1136350692575,1136350692594) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (1594291/1600000:ℚ) (9943505605660,9943505605664) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (794291/1600000:ℚ) (3295709808693,3295709808720) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw190,pw190,pw191,pw192]⟩

private def pw193 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_sharp box_1001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt32 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw181,pw52,pw62] (by decide +kernel) (gx:=gap2Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def box_100101000 : RayRectangle := box_10010100.half true false

private def pw194 := cornerPower qLo qHi (598981/6400000:ℚ) (234122416495,234122416504) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (998981/6400000:ℚ) (526663469545,526663469558) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (6201019/6400000:ℚ) (9511723320696,9511723320702) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (5001019/6400000:ℚ) (6764200744684,6764200744705) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw38,pw50,![pw194,pw195,pw196,pw197]⟩

private def pw198 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private theorem check_100101000 : CornerCheck form profiles criticalQ box_100101000 :=
  cornerCheck_sharp box_100101000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt36 pt18 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw102,pw198,pw79,pw87] (by decide +kernel) (gx:=gap3Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101001 : RayRectangle := box_10010100.half true true

private def pw199 := cornerPower qLo qHi (478249/3200000:ℚ) (491609132167,491609132180) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3121751/3200000:ℚ) (9615213432197,9615213432203) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (2321751/3200000:ℚ) (6013956753034,6013956753057) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw199,pw199,pw200,pw201]⟩

private def pw202 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_100101001 : CornerCheck form profiles criticalQ box_100101001 :=
  cornerCheck_sharp box_100101001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw198,pw79,pw202] (by decide +kernel) (gx:=gap3Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_split box_10010100 true check_100101000 check_100101001

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw203 := cornerPower qLo qHi (647677/6400000:ℚ) (264999606461,264999606470) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (247677/6400000:ℚ) (57751929927,57751929932) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (6152323/6400000:ℚ) (9393607331504,9393607331511) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (5752323/6400000:ℚ) (8444191088136,8444191088149) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw19,pw50,![pw203,pw204,pw205,pw206]⟩

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_sharp box_100101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt39 pt19 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw145,pw79,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw207 := cornerPower qLo qHi (623329/6400000:ℚ) (249384606422,249384606431) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (6176671/6400000:ℚ) (9452597235658,9452597235664) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (5376671/6400000:ℚ) (7587023286706,7587023286723) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw50,pw50,![pw207,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (490423/3200000:ℚ) (511590646381,511590646394) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (290423/3200000:ℚ) (222987495422,222987495431) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3109577/3200000:ℚ) (9555850266647,9555850266653) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (2509577/3200000:ℚ) (6803119117916,6803119117937) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw50,pw38,![pw210,pw211,pw212,pw213]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw187.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw187 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_sharp box_1001010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw188,pw188,pw79,pw87] (by decide +kernel) (gx:=gap14Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw214 := cornerPower qLo qHi (502597/3200000:ℚ) (531864446349,531864446363) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (102597/3200000:ℚ) (42858971802,42858971806) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3097403/3200000:ℚ) (9496622895116,9496622895123) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (2697403/3200000:ℚ) (7627622959324,7627622959341) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw19,pw38,![pw214,pw215,pw216,pw217]⟩

private def gap15Cap : ℚ := 4*(pw180.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw180 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_sharp box_1001010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt41 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw85,pw79,pw117] (by decide +kernel) (gx:=gap15Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw218 := cornerPower qLo qHi (417883/1600000:ℚ) (1190867375407,1190867375427) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (217883/1600000:ℚ) (424215274620,424215274632) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (1582117/1600000:ℚ) (9823430727172,9823430727177) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (982117/1600000:ℚ) (4613775865881,4613775865908) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw218,pw219,pw220,pw221]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_sharp box_10010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt40 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw198,pw42,pw182] (by decide +kernel) (gx:=gap3Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw222 := cornerPower qLo qHi (42397/160000:ℚ) (1218477833696,1218477833717) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (12397/160000:ℚ) (173547473147,173547473154) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (157603/160000:ℚ) (9763595403880,9763595403885) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (107603/160000:ℚ) (5332341194536,5332341194562) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw50,pw13,![pw222,pw223,pw224,pw225]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_sharp box_100101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw193,pw188,pw42,pw202] (by decide +kernel) (gx:=gap14Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half false false

private def pw226 := cornerPower qLo qHi (49651/320000:ℚ) (521691198046,521691198060) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (19651/320000:ℚ) (120059741484,120059741491) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (310349/320000:ℚ) (9526219592829,9526219592835) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (260349/320000:ℚ) (7211021120765,7211021120784) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw180,pw38,![pw226,pw227,pw228,pw229]⟩

private def pw230 := cornerPower qLo qHi (854027/3200000:ℚ) (1232370473957,1232370473977) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (154027/3200000:ℚ) (81607055754,81607055759) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3145973/3200000:ℚ) (9733728365470,9733728365475) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (2245973/3200000:ℚ) (5705835299413,5705835299438) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw180,pw13,![pw230,pw231,pw232,pw233]⟩

private def pw234 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw235 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw235.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw235 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_sharp box_1001011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw102,pw42,pw124] (by decide +kernel) (gx:=gap16Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half false true

private def pw236 := cornerPower qLo qHi (430057/1600000:ℚ) (1246321157609,1246321157630) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (30057/1600000:ℚ) (18368698399,18368698402) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (1569943/1600000:ℚ) (9703895111983,9703895111988) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (1169943/1600000:ℚ) (6088579490785,6088579490808) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw236,pw237,pw238,pw239]⟩

private def gap17Cap : ℚ := 4*(pw234.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw234 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_sharp box_1001011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt44 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw187,pw79,pw87] (by decide +kernel) (gx:=gap17Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_split box_100101111 false check_1001011110 check_1001011111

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

private def pw240 := cornerPower qLo qHi (381613/800000:ℚ) (3093763671573,3093763671600) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (181613/800000:ℚ) (953617925200,953617925219) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (818387/800000:ℚ) (10366724925730,10366724925736) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (218387/800000:ℚ) (1277314861456,1277314861477) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw240,pw241,pw242,pw243]⟩

private def pw244 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_sharp box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt34 pt38 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw244,pw14,pw41,pw14] (by decide +kernel) (gx:=gap2Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw245 := cornerPower qLo qHi (3877/8000:ℚ) (3172342081859,3172342081886) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (877/8000:ℚ) (300810318017,300810318027) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (8123/8000:ℚ) (10244781506450,10244781506455) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (3123/8000:ℚ) (2251719478765,2251719478791) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw245,pw246,pw247,pw248]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_sharp box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt50 pt45 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw193,pw158,pw28] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half false false

private def pw249 := cornerPower qLo qHi (781487/1600000:ℚ) (3211903462266,3211903462293) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (81487/1600000:ℚ) (89246936437,89246936443) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1618513/1600000:ℚ) (10184009704914,10184009704918) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (718513/1600000:ℚ) (2811458998734,2811458998761) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw249,pw250,pw251,pw252]⟩

private def pw253 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_sharp box_10011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt51 pt46 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw52,pw253] (by decide +kernel) (gx:=gap14Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10011111 : RayRectangle := box_1001111.half false true

private def box_100111110 : RayRectangle := box_10011111.half true false

private def pw254 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (1205457/3200000:ℚ) (2128034503773,2128034503798) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (205457/3200000:ℚ) (128838213256,128838213263) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (3194543/3200000:ℚ) (9972984920625,9972984920628) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (1794543/3200000:ℚ) (3998191455011,3998191455039) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw50,pw254,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (1217631/3200000:ℚ) (2162197690456,2162197690481) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (17631/3200000:ℚ) (2628881128,2628881131) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3182369/3200000:ℚ) (9912814351595,9912814351599) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (1982369/3200000:ℚ) (4681472878441,4681472878468) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw19,pw254,![pw259,pw260,pw261,pw262]⟩

private def gap18Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap18 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw263 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_sharp box_100111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt53 pt49 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw263,pw106,pw42,pw182] (by decide +kernel) (gx:=gap15Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_100111111 : RayRectangle := box_10011111.half true true

private def pw264 := cornerPower qLo qHi (393787/800000:ℚ) (3251645507611,3251645507639) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (6213/800000:ℚ) (4529644634,4529644638) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (806213/800000:ℚ) (10123371452287,10123371452291) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (406213/800000:ℚ) (3415766772298,3415766772326) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw264,pw265,pw266,pw267]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw116.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw116 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_sharp box_100111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw106,pw52,pw28] (by decide +kernel) (gx:=gap15Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 true check_100111110 check_100111111

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_split box_1001111 false check_10011110 check_10011111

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

private def pw268 := cornerPower qLo qHi (43913/50000:ℚ) (8140381020243,8140381020258) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (56087/50000:ℚ) (11997127560491,11997127560509) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw268,pw268,pw269,pw268]⟩

private def pw270 := cornerPower qLo qHi (181739/200000:ℚ) (8592000797214,8592000797225) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (81739/200000:ℚ) (2421489006327,2421489006353) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (218261/200000:ℚ) (11485323094511,11485323094525) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw270,pw271,pw272,pw271]⟩

private def pw273 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt56 pt34 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw29,pw273,pw27] (by decide +kernel) (gx:=gap0Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw274 := cornerPower qLo qHi (73913/80000:ℚ) (8821169654980,8821169654990) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (13913/80000:ℚ) (625104754454,625104754468) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (86087/80000:ℚ) (11232520774389,11232520774401) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw274,pw275,pw276,pw275]⟩

private def pw277 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt57 pt50 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw40,pw16,pw277] (by decide +kernel) (gx:=gap2Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw278 := cornerPower qLo qHi (93913/100000:ℚ) (9052557239878,9052557239887) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (6087/100000:ℚ) (118392670644,118392670650) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (106087/100000:ℚ) (10981801121800,10981801121810) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw278,pw279,pw280,pw279]⟩

private def pw281 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt50 pt58 pt55 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw281,pw108,pw181] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def pw282 := cornerPower qLo qHi (42357/800000:ℚ) (94913208917,94913208923) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (57643/800000:ℚ) (154677993462,154677993469) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (757643/800000:ℚ) (9173914144970,9173914144979) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (857643/800000:ℚ) (11165858372863,11165858372874) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw38,pw19,![pw282,pw283,pw284,pw285]⟩

private def pw286 := cornerPower qLo qHi (696373/6400000:ℚ) (297266052155,297266052165) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (503627/6400000:ℚ) (177864352681,177864352689) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (6103627/6400000:ℚ) (9276036960793,9276036960801) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (6503627/6400000:ℚ) (10257845317782,10257845317787) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw38,pw50,![pw286,pw287,pw288,pw289]⟩

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_sharp box_110000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt41 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw102,pw17,pw108] (by decide +kernel) (gx:=gap10Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw290 := cornerPower qLo qHi (105389/640000:ℚ) (573277163765,573277163779) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (54611/640000:ℚ) (202224527268,202224527276) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (614611/640000:ℚ) (9378576420395,9378576420402) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw290,pw291,pw292,pw292]⟩

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_sharp box_110000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt44 pt61 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw145,pw102,pw17,pw158] (by decide +kernel) (gx:=gap10Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw293 := cornerPower qLo qHi (551293/3200000:ℚ) (615824769363,615824769378) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (648707/3200000:ℚ) (797003596695,797003596711) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (3048707/3200000:ℚ) (9261075793008,9261075793016) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (3448707/3200000:ℚ) (11259556864631,11259556864643) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw293,pw294,pw295,pw296]⟩

private def pw297 := cornerPower (2-qHi) (2-qLo) (64/77:ℚ) (9261216282757,9261216282779) (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_sharp box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt62 pt26 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw92,pw17,pw297] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw298 := cornerPower qLo qHi (514771/3200000:ℚ) (552427572183,552427572197) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (85229/3200000:ℚ) (31943121029,31943121033) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (3085229/3200000:ℚ) (9437531538867,9437531538874) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2885229/3200000:ℚ) (8486424040126,8486424040139) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw50,pw38,![pw298,pw299,pw300,pw301]⟩

private def pw302 := cornerPower qLo qHi (27259/100000:ℚ) (1274395973425,1274395973446) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (3991/100000:ℚ) (60641089719,60641089724) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (97741/100000:ℚ) (9644330068526,9644330068531) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (78991/100000:ℚ) (6881202771784,6881202771804) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw50,pw13,![pw302,pw303,pw304,pw305]⟩

private def pw306 := cornerPower (2-qHi) (2-qLo) (64/3:ℚ) (35613053098947,35613053100112) (by decide +kernel)

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_sharp box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt49 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw306,pw79,pw117] (by decide +kernel) (gx:=gap12Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw307 := cornerPower qLo qHi (442231/1600000:ℚ) (1302700934667,1302700934688) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (157769/1600000:ℚ) (254314959237,254314959246) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (1557769/1600000:ℚ) (9584900491748,9584900491754) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1357769/1600000:ℚ) (7709061933710,7709061933726) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw307,pw308,pw309,pw310]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_sharp box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw198,pw85,pw79,pw17] (by decide +kernel) (gx:=gap13Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw311 := cornerPower qLo qHi (90881/320000:ℚ) (1359996038321,1359996038343) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (69119/320000:ℚ) (881300860925,881300860943) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (309119/320000:ℚ) (9466448617231,9466448617237) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw311,pw312,pw313,pw313]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_sharp box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw103,pw77,pw79,pw108] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw314 := cornerPower qLo qHi (599989/3200000:ℚ) (704241572292,704241572308) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (1400011/3200000:ℚ) (2697547447888,2697547447915) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (3000011/3200000:ℚ) (9027719321153,9027719321162) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (4200011/3200000:ℚ) (15388092342300,15388092342348) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private def pw319 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_sharp box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt63 pt27 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw107,pw318,pw80,pw319] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw320 := cornerPower qLo qHi (478753/1600000:ℚ) (1477291565428,1477291565450) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (721247/1600000:ℚ) (2828433516144,2828433516171) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1521247/1600000:ℚ) (9231180206118,9231180206126) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1921247/1600000:ℚ) (13364300226581,13364300226610) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw320,pw321,pw322,pw323]⟩

private def pw324 := cornerPower (2-qHi) (2-qLo) (64/85:ℚ) (8888965357682,8888965357712) (by decide +kernel)

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_sharp box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt67 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw93,pw318,pw17,pw324] (by decide +kernel) (gx:=gap9Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half false false

private def box_110010000 : RayRectangle := box_11001000.half true false

private def pw325 := cornerPower qLo qHi (245961/640000:ℚ) (2196561268846,2196561268871) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (34039/640000:ℚ) (95595123725,95595123731) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (634039/640000:ℚ) (9852778278707,9852778278711) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (434039/640000:ℚ) (5403736219027,5403736219052) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw50,pw254,![pw325,pw326,pw327,pw328]⟩

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_sharp box_110010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt54 pt65 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw263,pw187,pw42,pw202] (by decide +kernel) (gx:=gap12Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110010001 : RayRectangle := box_11001000.half true true

private def pw329 := cornerPower qLo qHi (793661/1600000:ℚ) (3291567637046,3291567637074) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (106339/1600000:ℚ) (136088587578,136088587585) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (1606339/1600000:ℚ) (10062866957581,10062866957584) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (906339/1600000:ℚ) (4062419727453,4062419727481) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw50,pw3,![pw329,pw330,pw331,pw332]⟩

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_sharp box_110010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw106,pw52,pw253] (by decide +kernel) (gx:=gap12Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 true check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half false true

private def pw333 := cornerPower qLo qHi (199937/400000:ℚ) (3331669276038,3331669276066) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (50063/400000:ℚ) (371110292068,371110292079) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (400063/400000:ℚ) (10002496430929,10002496430932) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (250063/400000:ℚ) (4749533134152,4749533134179) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw333,pw334,pw335,pw336]⟩

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_sharp box_11001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt71 pt66 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw61,pw52,pw115] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 false check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw337 := cornerPower qLo qHi (1241979/3200000:ℚ) (2231124413215,2231124413240) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (358021/3200000:ℚ) (310683314501,310683314512) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3158021/3200000:ℚ) (9792876916082,9792876916086) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (2358021/3200000:ℚ) (6163541314644,6163541314667) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw38,pw254,![pw337,pw338,pw339,pw340]⟩

private def pw341 := cornerPower qLo qHi (1266327/3200000:ℚ) (2300846154148,2300846154173) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (733673/3200000:ℚ) (968685483548,968685483566) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (3133673/3200000:ℚ) (9673479183947,9673479183952) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (2733673/3200000:ℚ) (7790819674726,7790819674742) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw254,![pw341,pw342,pw343,pw344]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_sharp box_11001010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt73 pt67 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw131,pw281,pw42,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw345 := cornerPower qLo qHi (405961/800000:ℚ) (3412408815461,3412408815489) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (194039/800000:ℚ) (1059081908166,1059081908185) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (794039/800000:ℚ) (9882158127979,9882158127983) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (594039/800000:ℚ) (6238841139802,6238841139824) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw345,pw346,pw347,pw348]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_sharp box_11001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt72 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw181,pw39,pw52,pw115] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw349 := cornerPower qLo qHi (1315023/3200000:ℚ) (2442649338316,2442649338342) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1484977/3200000:ℚ) (2961594230082,2961594230109) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (3084977/3200000:ℚ) (9436309794999,9436309795006) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (3484977/3200000:ℚ) (11447819210109,11447819210122) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw3,pw254,![pw349,pw350,pw351,pw352]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_sharp box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt74 pt69 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw277,pw40,pw79,pw297] (by decide +kernel) (gx:=gap9Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw353 := cornerPower qLo qHi (83627/160000:ℚ) (3576017404281,3576017404309) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (76373/160000:ℚ) (3097002346591,3097002346618) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (156373/160000:ℚ) (9643098511271,9643098511276) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw353,pw354,pw355,pw355]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_sharp box_1100111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt74 pt75 pt76 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw244,pw42,pw16] (by decide +kernel) (gx:=gap9Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw356 := cornerPower qLo qHi (527449/1600000:ℚ) (1722439395271,1722439395295) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (1472551/1600000:ℚ) (8767235573810,8767235573821) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2672551/1600000:ℚ) (22549617778870,22549617778997) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw356,pw357,pw357,pw358]⟩

private def pw359 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw360 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_sharp box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt69 pt28 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw359,pw15,pw80,pw360] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw361 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (503101/1600000:ℚ) (1598130097946,1598130097969) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (1096899/1600000:ℚ) (5497181811778,5497181811803) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (1496899/1600000:ℚ) (8998104280903,8998104280912) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2296899/1600000:ℚ) (17736741995507,17736741995578) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw361,pw13,![pw362,pw363,pw364,pw365]⟩

private def pw366 := cornerPower qLo qHi (430309/800000:ℚ) (3742436587745,3742436587772) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (569691/800000:ℚ) (5838432763408,5838432763433) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (769691/800000:ℚ) (9406206458039,9406206458046) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (969691/800000:ℚ) (13564791446031,13564791446062) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw361,pw3,![pw366,pw367,pw368,pw369]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt77 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw53,pw79,pw319] (by decide +kernel) (gx:=gap20Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw370 := cornerPower qLo qHi (442483/800000:ℚ) (3911633080325,3911633080352) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (757517/800000:ℚ) (9171496132883,9171496132892) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (1157517/800000:ℚ) (17959210818030,17959210818104) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw370,pw371,pw371,pw372]⟩

private def pw373 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap21Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw373.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw374 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw375 := cornerPower (2-qHi) (2-qLo) (64/107:ℚ) (8079082658196,8079082658243) (by decide +kernel)

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_sharp box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt80 pt78 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw374,pw80,pw17,pw375] (by decide +kernel) (gx:=gap21Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half false false

private def box_1110000 : RayRectangle := box_111000.half true false

private def pw376 := cornerPower qLo qHi (1145091/1600000:ℚ) (5884867343292,5884867343316) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (54909/1600000:ℚ) (47737508242,47737508246) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (1654909/1600000:ℚ) (10549363442144,10549363442151) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (454909/1600000:ℚ) (1362387618316,1362387618338) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw19,pw361,![pw376,pw377,pw378,pw379]⟩

private def pw380 := cornerPower qLo qHi (231453/320000:ℚ) (5984338080856,5984338080880) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (48547/320000:ℚ) (503425715343,503425715356) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (328547/320000:ℚ) (10426628550101,10426628550107) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (128547/320000:ℚ) (2356217196001,2356217196027) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw38,pw361,![pw380,pw381,pw382,pw383]⟩

private def pw384 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt82 pt72 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw188,pw41,pw384] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half true true

private def pw385 := cornerPower qLo qHi (757391/800000:ℚ) (9169078356054,9169078356063) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (142609/800000:ℚ) (650059855069,650059855084) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (842609/800000:ℚ) (10857226144796,10857226144805) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw385,pw386,pw387,pw386]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt59 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw107,pw388,pw131] (by decide +kernel) (gx:=gap10Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 true check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def box_1110010 : RayRectangle := box_111001.half true false

private def pw389 := cornerPower qLo qHi (1169439/1600000:ℚ) (6084422815702,6084422815725) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (430561/1600000:ℚ) (1248636964213,1248636964233) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (1630561/1600000:ℚ) (10304424571427,10304424571432) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (830561/1600000:ℚ) (3537401758842,3537401758870) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw361,![pw389,pw390,pw391,pw392]⟩

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_sharp box_1110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt72 pt83 pt75 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw182,pw198,pw158,pw373] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110011 : RayRectangle := box_111001.half true true

private def pw393 := cornerPower qLo qHi (381739/400000:ℚ) (9286148558265,9286148558272) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (118261/400000:ℚ) (1449467930674,1449467930696) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (418261/400000:ℚ) (10733176484758,10733176484766) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw393,pw394,pw395,pw394]⟩

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_sharp box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt83 pt84 pt85 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw103,pw388,pw86] (by decide +kernel) (gx:=gap11Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 true check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half false false

private def pw396 := cornerPower qLo qHi (25753/50000:ℚ) (3493859651641,3493859651668) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (17997/50000:ℚ) (1979891399386,1979891399410) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (49247/50000:ℚ) (9762358247283,9762358247288) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (42997/50000:ℚ) (7872895302984,7872895302999) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw254,pw3,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (1181613/1600000:ℚ) (6185118886808,6185118886830) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (618387/1600000:ℚ) (2216322553447,2216322553473) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (1618387/1600000:ℚ) (10182753147722,10182753147726) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (1018387/1600000:ℚ) (4886737911148,4886737911174) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw254,pw361,![pw400,pw401,pw402,pw403]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_sharp box_1110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt85 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw263,pw158,pw125] (by decide +kernel) (gx:=gap18Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half false true

private def box_11101010 : RayRectangle := box_1110101.half true false

private def pw404 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (2005709/3200000:ℚ) (4769134280564,4769134280591) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (1194291/3200000:ℚ) (2096876914706,2096876914731) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (3194291/3200000:ℚ) (9971738036958,9971738036961) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (2394291/3200000:ℚ) (6314477893192,6314477893214) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw254,pw404,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (2030057/3200000:ℚ) (4861219640067,4861219640094) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (1569943/3200000:ℚ) (3234631703992,3234631704020) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (3169943/3200000:ℚ) (9851536963237,9851536963241) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (2769943/3200000:ℚ) (7955287947313,7955287947328) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw3,pw404,![pw409,pw410,pw411,pw412]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_sharp box_11101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt89 pt77 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw384,pw14,pw42,pw79] (by decide +kernel) (gx:=gap19Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half true true

private def pw413 := cornerPower qLo qHi (1193787/1600000:ℚ) (6286423672067,6286423672090) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (806213/1600000:ℚ) (3374457150760,3374457150788) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (1606213/1600000:ℚ) (10061615938021,10061615938024) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (1206213/1600000:ℚ) (6390450513275,6390450513297) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw361,![pw413,pw414,pw415,pw416]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw28.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw28 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_sharp box_11101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt88 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw373,pw181,pw52,pw125] (by decide +kernel) (gx:=gap19Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 true check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def pw417 := cornerPower qLo qHi (193913/200000:ℚ) (9521928956434,9521928956440) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (106087/200000:ℚ) (3660600373933,3660600373961) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (206087/200000:ℚ) (10486659464512,10486659464518) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw417,pw418,pw419,pw418]⟩

private def pw420 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_sharp box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt86 pt91 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw86,pw41,pw420] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def box_111100 : RayRectangle := box_11110.half false false

private def box_1111000 : RayRectangle := box_111100.half true false

private def pw421 := cornerPower qLo qHi (2078753/3200000:ℚ) (5047332190483,5047332190509) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (2321247/3200000:ℚ) (6011887723872,6011887723895) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (3121247/3200000:ℚ) (9612753123007,9612753123013) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (3521247/3200000:ℚ) (11637231210133,11637231210148) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw361,pw404,![pw421,pw422,pw423,pw424]⟩

private def pw425 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw426 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_sharp box_1111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt90 pt80 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw425,pw182,pw42,pw426] (by decide +kernel) (gx:=gap20Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw427 := cornerPower qLo qHi (410881/640000:ℚ) (4953953343489,4953953343515) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (389119/640000:ℚ) (4544577433714,4544577433741) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (629119/640000:ℚ) (9731874749511,9731874749515) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw404,pw404,![pw427,pw428,pw429,pw429]⟩

private def pw430 := cornerPower qLo qHi (1205961/1600000:ℚ) (6388334587326,6388334587349) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (994039/1600000:ℚ) (4702859518541,4702859518568) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (1594039/1600000:ℚ) (9941014619113,9941014619117) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (1394039/1600000:ℚ) (8037996744628,8037996744643) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw404,pw361,![pw430,pw431,pw432,pw433]⟩

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_sharp box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt91 pt94 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw420,pw28,pw52,pw79] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw434 := cornerPower qLo qHi (243627/320000:ℚ) (6490849085457,6490849085478) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (236373/320000:ℚ) (6187209720125,6187209720148) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (316373/320000:ℚ) (9820950885870,9820950885874) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw361,pw361,![pw434,pw435,pw436,pw436]⟩

private def pw437 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_sharp box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt95 pt93 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw420,pw373,pw42,pw437] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def pw438 := cornerPower qLo qHi (1242483/1600000:ℚ) (6697678821591,6697678821612) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (1557517/1600000:ℚ) (9582443048289,9582443048295) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (1957517/1600000:ℚ) (13766382355786,13766382355819) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw0,pw361,![pw438,pw439,pw439,pw440]⟩

private def pw441 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw442 := cornerPower (2-qHi) (2-qLo) (64/93:ℚ) (8563241246963,8563241247000) (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_sharp box_111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt96 pt81 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw441,pw79,pw42,pw442] (by decide +kernel) (gx:=gap21Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw443 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (2745091/3200000:ℚ) (7842458403098,7842458403114) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (1654909/3200000:ℚ) (3516454480714,3516454480741) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (3254909/3200000:ℚ) (10273326395837,10273326395842) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (2054909/3200000:ℚ) (4955879743786,4955879743812) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw443,![pw444,pw445,pw446,pw447]⟩

private def pw448 := cornerPower qLo qHi (2769439/3200000:ℚ) (7952993851849,7952993851864) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (2030561/3200000:ℚ) (4863132653737,4863132653763) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (3230561/3200000:ℚ) (10151791131812,10151791131816) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (2430561/3200000:ℚ) (6466757949829,6466757949851) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw404,pw443,![pw448,pw449,pw450,pw451]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw373.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_sharp box_11111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt91 pt98 pt95 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw384,pw158,pw125] (by decide +kernel) (gx:=gap22Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw452 := cornerPower qLo qHi (2793787/3200000:ℚ) (8064099231607,8064099231622) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (2406213/3200000:ℚ) (6364384750182,6364384750204) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (3206213/3200000:ℚ) (10030790507965,10030790507968) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (2806213/3200000:ℚ) (8121020839804,8121020839818) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw361,pw443,![pw452,pw453,pw454,pw455]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_sharp box_11111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt95 pt99 pt96 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw125,pw420,pw52,pw42] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw456 := cornerPower qLo qHi (393913/400000:ℚ) (9759884107673,9759884107677) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (306087/400000:ℚ) (6543399163744,6543399163766) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (406087/400000:ℚ) (10242262924539,10242262924543) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw361,pw0,![pw456,pw457,pw458,pw457]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw125.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt92 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw420,pw158,pw27] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def box_111111000 : RayRectangle := box_11111100.half true false

private def pw459 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (5230057/6400000:ℚ) (7261740210270,7261740210288) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (4769943/6400000:ℚ) (6275566467136,6275566467159) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (6369943/6400000:ℚ) (9925666035071,9925666035074) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (5969943/6400000:ℚ) (8956093453649,8956093453658) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw361,pw459,![pw460,pw461,pw462,pw463]⟩

private def pw464 := cornerPower qLo qHi (1230309/1600000:ℚ) (6593964655457,6593964655479) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (1369691/1600000:ℚ) (7816623300852,7816623300868) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (1569691/1600000:ℚ) (9701426451579,9701426451584) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (1769691/1600000:ℚ) (11732366787227,11732366787242) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw443,pw361,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (5278753/6400000:ℚ) (7369195086849,7369195086867) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (5521247/6400000:ℚ) (7912907172142,7912907172157) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (6321247/6400000:ℚ) (9805671013882,9805671013886) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (6721247/6400000:ℚ) (10807169545013,10807169545021) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw443,pw459,![pw468,pw469,pw470,pw471]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) pw373.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw373 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_sharp box_111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw124,pw125,pw42,pw437] (by decide +kernel) (gx:=gap24Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half true true

private def pw472 := cornerPower qLo qHi (563627/640000:ℚ) (8175772475575,8175772475589) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (556373/640000:ℚ) (8009625393955,8009625393970) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (636373/640000:ℚ) (9910326205669,9910326205672) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw443,pw443,![pw472,pw473,pw474,pw474]⟩

private def pw475 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) pw475.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw475 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_sharp box_111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt100 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw125,pw52,pw388] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 true check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw476 := cornerPower qLo qHi (2842483/3200000:ℚ) (8288011542286,8288011542300) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (3157517/3200000:ℚ) (9790399924462,9790399924466) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (3557517/3200000:ℚ) (11827787934892,11827787934909) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw0,pw443,![pw476,pw477,pw477,pw478]⟩

private def pw479 := cornerPower (2-qHi) (2-qLo) (64/79:ℚ) (9163175764539,9163175764562) (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_sharp box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt105 pt97 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw42,pw42,pw479] (by decide +kernel) (gx:=gap25Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def box_1111111000 : RayRectangle := box_111111100.half false false

private def pw480 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (5945091/6400000:ℚ) (8897073432219,8897073432229) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (4854909/6400000:ℚ) (6453662873841,6453662873863) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (6454909/6400000:ℚ) (10136323176848,10136323176852) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (5254909/6400000:ℚ) (7316507013425,7316507013444) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw361,pw480,![pw481,pw482,pw483,pw484]⟩

private def pw485 := cornerPower qLo qHi (2805961/3200000:ℚ) (8119864998744,8119864998759) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (2594039/3200000:ℚ) (7169575750711,7169575750731) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (3194039/3200000:ℚ) (9970491210831,9970491210835) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (2994039/3200000:ℚ) (8999252367871,8999252367880) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw459,pw443,![pw485,pw486,pw487,pw488]⟩

private def pw489 := cornerPower qLo qHi (5969439/6400000:ℚ) (8954895093837,8954895093846) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (5230561/6400000:ℚ) (7262849375007,7262849375026) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (6430561/6400000:ℚ) (10075790070387,10075790070390) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (5630561/6400000:ℚ) (8162650859008,8162650859022) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw459,pw480,![pw489,pw490,pw491,pw492]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw125.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw125 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111000 : CornerCheck form profiles criticalQ box_1111111000 :=
  cornerCheck_sharp box_1111111000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt100 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw124,pw52,pw29] (by decide +kernel) (gx:=gap26Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111001 : RayRectangle := box_111111100.half false true

private def pw493 := cornerPower qLo qHi (5993787/6400000:ℚ) (9012854878906,9012854878915) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (5606213/6400000:ℚ) (8106776586684,8106776586699) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (6406213/6400000:ℚ) (10015390886964,10015390886968) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (6006213/6400000:ℚ) (9042487808948,9042487808957) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw443,pw480,![pw493,pw494,pw495,pw496]⟩

private theorem check_1111111001 : CornerCheck form profiles criticalQ box_1111111001 :=
  cornerCheck_sharp box_1111111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt109 pt105 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw29,pw27,pw52,pw42] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_split box_111111100 false check_1111111000 check_1111111001

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw497 := cornerPower qLo qHi (793913/800000:ℚ) (9879672824976,9879672824980) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (706087/800000:ℚ) (8204359385549,8204359385563) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (806087/800000:ℚ) (10120863928511,10120863928515) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw443,pw0,![pw497,pw498,pw499,pw498]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw29.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_sharp box_111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt101 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw27,pw52,pw80] (by decide +kernel) (gx:=gap24Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def box_1111111100 : RayRectangle := box_111111110.half false false

private def pw500 := cornerPower qLo qHi (2830309/3200000:ℚ) (8231821407704,8231821407718) (by decide +kernel)

private def pw501 := cornerPower qLo qHi (2969691/3200000:ℚ) (8883535707121,8883535707131) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (3169691/3200000:ℚ) (9850295705489,9850295705493) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (3369691/3200000:ℚ) (10853422674891,10853422674900) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw480,pw443,![pw500,pw501,pw502,pw503]⟩

private def pw504 := cornerPower qLo qHi (1203627/1280000:ℚ) (9070952554277,9070952554286) (by decide +kernel)

private def pw505 := cornerPower qLo qHi (1196373/1280000:ℚ) (8984457622526,8984457622536) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (1276373/1280000:ℚ) (9955125837601,9955125837604) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw480,pw480,![pw504,pw505,pw506,pw506]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_sharp box_1111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt110 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw29,pw52,pw388] (by decide +kernel) (gx:=gap28Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half false true

private def pw507 := cornerPower qLo qHi (6042483/6400000:ℚ) (9129187888137,9129187888145) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (6357517/6400000:ℚ) (9894995134453,9894995134457) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (6757517/6400000:ℚ) (10899748668072,10899748668082) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw480,![pw507,pw508,pw508,pw509]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_sharp box_1111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt113 pt106 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw42,pw42,pw273] (by decide +kernel) (gx:=gap29Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 false check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def box_11111111100 : RayRectangle := box_1111111110.half true false

private def pw510 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (12345091/12800000:ℚ) (9442592458718,9442592458725) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (11254909/12800000:ℚ) (8155514120077,8155514120091) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (12854909/12800000:ℚ) (10068076432871,10068076432874) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (11654909/12800000:ℚ) (8619663466400,8619663466411) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw443,pw510,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (12393787/12800000:ℚ) (9501695485076,9501695485082) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (12006213/12800000:ℚ) (9035076211144,9035076211153) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (12806213/12800000:ℚ) (10007694351507,10007694351510) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (12406213/12800000:ℚ) (9516798885525,9516798885531) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw480,pw510,![pw515,pw516,pw517,pw518]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw29.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw29 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111100 : CornerCheck form profiles criticalQ box_11111111100 :=
  cornerCheck_sharp box_11111111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt110 pt115 pt113 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw80,pw52,pw42] (by decide +kernel) (gx:=gap28Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111101 : RayRectangle := box_1111111110.half true true

private def pw519 := cornerPower qLo qHi (1593913/1600000:ℚ) (9939769212218,9939769212222) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (1506087/1600000:ℚ) (9085799680895,9085799680904) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (1606087/1600000:ℚ) (10060364975866,10060364975869) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw480,pw0,![pw519,pw520,pw521,pw520]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw17.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111101 : CornerCheck form profiles criticalQ box_11111111101 :=
  cornerCheck_sharp box_11111111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt115 pt111 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw80,pw52,pw79] (by decide +kernel) (gx:=gap28Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_split box_1111111110 true check_11111111100 check_11111111101

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def box_11111111110 : RayRectangle := box_1111111111.half true false

private def pw522 := cornerPower qLo qHi (12442483/12800000:ℚ) (9560934507696,9560934507702) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (12757517/12800000:ℚ) (9947446431207,9947446431211) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (13157517/12800000:ℚ) (10446298801969,10446298801975) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw0,pw510,![pw522,pw523,pw523,pw524]⟩

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt116 pt114 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw42,pw52,pw388] (by decide +kernel) (gx:=gap29Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half true true

private def box_111111111110 : RayRectangle := box_11111111111.half false false

private def pw525 := cornerPower qLo qHi (2483627/2560000:ℚ) (9531298010704,9531298010710) (by decide +kernel)

private def pw526 := cornerPower qLo qHi (2476373/2560000:ℚ) (9487213004069,9487213004075) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (2556373/2560000:ℚ) (9977553607982,9977553607985) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw510,pw510,![pw525,pw526,pw527,pw527]⟩

private def pw528 := cornerPower qLo qHi (3193913/3200000:ℚ) (9969867819346,9969867819349) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (3106087/3200000:ℚ) (9538857275517,9538857275523) (by decide +kernel)

private def pw530 := cornerPower qLo qHi (3206087/3200000:ℚ) (10030165727655,10030165727658) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw510,pw0,![pw528,pw529,pw530,pw529]⟩

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt116 pt117 pt119 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw79,pw52,pw42] (by decide +kernel) (gx:=gap30Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half false true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw531 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (25193787/25600000:ℚ) (9749672754848,9749672754852) (by decide +kernel)

private def pw533 := cornerPower qLo qHi (24806213/25600000:ℚ) (9513022205431,9513022205437) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (25606213/25600000:ℚ) (10003846902732,10003846902735) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (25206213/25600000:ℚ) (9757295467829,9757295467833) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw510,pw531,![pw532,pw533,pw534,pw535]⟩

private def pw536 := cornerPower qLo qHi (25242483/25600000:ℚ) (9779557822845,9779557822850) (by decide +kernel)

private def pw537 := cornerPower qLo qHi (25557517/25600000:ℚ) (9973710440427,9973710440431) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (25957517/25600000:ℚ) (10222250452773,10222250452778) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw0,pw531,![pw536,pw537,pw537,pw538]⟩

private def pw539 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw17.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw17 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt119 pt121 pt118 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw42,pw52,pw158] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw540 := cornerPower qLo qHi (5043627/5120000:ℚ) (9764611069233,9764611069238) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (5036373/5120000:ℚ) (9742361286945,9742361286950) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (5116373/5120000:ℚ) (9988774476971,9988774476974) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw531,pw531,![pw540,pw541,pw542,pw542]⟩

private def pw543 := cornerPower qLo qHi (6393913/6400000:ℚ) (9984929714641,9984929714644) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (6306087/6400000:ℚ) (9768424304686,9768424304690) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (6406087/6400000:ℚ) (10015078672106,10015078672109) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw531,pw0,![pw543,pw544,pw545,pw544]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw79.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt121 pt120 pt123 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw42,pw52,pw42] (by decide +kernel) (gx:=gap32Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw546 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (50793787/51200000:ℚ) (9874543610598,9874543610602) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (50406213/51200000:ℚ) (9755389583458,9755389583462) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (51206213/51200000:ℚ) (10001923383107,10001923383110) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (50806213/51200000:ℚ) (9878372632511,9878372632515) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw531,pw546,![pw547,pw548,pw549,pw550]⟩

private def pw551 := cornerPower qLo qHi (50842483/51200000:ℚ) (9889552220258,9889552220262) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (51157517/51200000:ℚ) (9986852027520,9986852027524) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (51557517/51200000:ℚ) (10110899845407,10110899845411) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw0,pw546,![pw551,pw552,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw79.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw79 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt123 pt125 pt122 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw42,pw52,pw52] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw555 := cornerPower qLo qHi (10163627/10240000:ℚ) (9882046863822,9882046863826) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (10156373/10240000:ℚ) (9870870409278,9870870409282) (by decide +kernel)

private def pw557 := cornerPower qLo qHi (10236373/10240000:ℚ) (9994386656816,9994386656819) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw546,pw546,![pw555,pw556,pw557,pw557]⟩

private def pw558 := cornerPower qLo qHi (12793913/12800000:ℚ) (9992463808769,9992463808772) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (12706087/12800000:ℚ) (9883961843021,9883961843025) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (12806087/12800000:ℚ) (10007538287915,10007538287918) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw546,pw0,![pw558,pw559,pw560,pw559]⟩

private def pw561 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw561.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw561 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt125 pt124 pt127 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw42,pw52,pw42] (by decide +kernel) (gx:=gap34Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (49/200:ℚ), (49/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(1076373/4000000:ℚ), (1343913/5000000:ℚ), (9242483/20000000:ℚ)], ![(1036373/4000000:ℚ), (1293913/5000000:ℚ), (9642483/20000000:ℚ)], ![(846373/4000000:ℚ), (1631413/5000000:ℚ), (9242483/20000000:ℚ)], ![(846373/4000000:ℚ), (1531413/5000000:ℚ), (9642483/20000000:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)], ![(51/200:ℚ), (51/200:ℚ), (49/100:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)]]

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

end HlawkaHalfThinBandBox010Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaHalfThinBandBox001000Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(971053/1000000:ℚ), (72231/100000:ℚ), (-693363/1000000:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(9221053/100000000:ℚ), (4347231/10000000:ℚ), (47306637/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (339/800:ℚ), (53/800:ℚ), (1/50:ℚ)] ![(8596053/100000000:ℚ), (4409731/10000000:ℚ), (47306637/100000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)] ![(8596053/100000000:ℚ), (4347231/10000000:ℚ), (47931637/100000000:ℚ)],
  cornerProfileOf 2 ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(13171053/160000000:ℚ), (6912231/16000000:ℚ), (77706637/160000000:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)] ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)] ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)] ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)],
  cornerProfileOf 2 ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)] ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)]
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

private def pw1 := cornerPower qLo qHi (693363/1000000:ℚ) (5596656005730,5596656005755) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (2693363/1000000:ℚ) (48084074841761,48084074842272) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (52013/62500:ℚ) (7474300098504,7474300098522) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (10487/62500:ℚ) (590597362038,590597362053) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (114513/62500:ℚ) (26109896911975,26109896912147) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (72231/100000:ℚ) (5971483646965,5971483646988) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (127769/100000:ℚ) (14746210186827,14746210186869) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (172231/200000:ℚ) (7890532964030,7890532964046) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (27769/200000:ℚ) (437464274878,437464274890) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (227769/200000:ℚ) (12288370706812,12288370706832) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (64/47:ℚ) (11367084963319,11367084963360) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (64/173:ℚ) (6618496777371,6618496777445) (by decide +kernel)

private theorem check_0 : CornerCheck form profiles criticalQ box_0 :=
  cornerCheck_sharp box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw17 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (3467677/4000000:ℚ) (7974408525440,7974408525455) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (1532323/4000000:ℚ) (2185399290784,2185399290810) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (6467677/4000000:ℚ) (21417224040892,21417224041004) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw18,pw19,pw18,pw20]⟩

private def pw21 := cornerPower qLo qHi (1693363/2000000:ℚ) (7681375966191,7681375966208) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (306637/2000000:ℚ) (511915076056,511915076070) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw21,pw22,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (3525571/4000000:ℚ) (8186451102858,8186451102872) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (1474429/4000000:ℚ) (2055985238307,2055985238332) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (474429/4000000:ℚ) (340801133164,340801133174) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (2525571/4000000:ℚ) (4824833601260,4824833601287) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw17,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw27.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw28 := cornerPower (2-qHi) (2-qLo) (64/57:ℚ) (10492488708195,10492488708211) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (64/25:ℚ) (14771850181237,14771850181388) (by decide +kernel)

private def pw30 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_sharp box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw29,pw13,pw30] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw31 := cornerPower qLo qHi (1803261/2000000:ℚ) (8486370894469,8486370894482) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (1196739/2000000:ℚ) (4431032542089,4431032542116) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2803261/2000000:ℚ) (17076885291392,17076885291457) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw31,pw32,pw31,pw33]⟩

private def pw34 := cornerPower qLo qHi (218539/250000:ℚ) (8080173100832,8080173100847) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (93961/250000:ℚ) (2120327846549,2120327846574) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (93539/250000:ℚ) (2105254294325,2105254294350) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (281039/250000:ℚ) (12038107791817,12038107791835) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (3635469/4000000:ℚ) (8594582334899,8594582334910) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (2364531/4000000:ℚ) (4346396273642,4346396273669) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (1635469/4000000:ℚ) (2423106769438,2423106769464) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw38,pw39,pw40,pw38]⟩

private def pw41 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw41.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw43 := cornerPower (2-qHi) (2-qLo) (64/59:ℚ) (10343378781811,10343378781823) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (64/39:ℚ) (12282335152517,12282335152585) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (8/13:ℚ) (8175003486338,8175003486383) (by decide +kernel)

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_sharp box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw44,pw45,pw46] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw47 := cornerPower qLo qHi (114513/125000:ℚ) (8703298970711,8703298970722) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (72987/125000:ℚ) (4262363949126,4262363949153) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (10487/125000:ℚ) (196865787345,196865787353) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (52013/125000:ℚ) (2491433366166,2491433366192) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw47,pw48,pw49,pw50]⟩

private def gap5Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw52 := cornerPower (2-qHi) (2-qLo) (64/27:ℚ) (14307467972778,14307467972912) (by decide +kernel)

private def pw53 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_sharp box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw51,pw52,pw53] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw54 := cornerPower qLo qHi (716693/800000:ℚ) (8400540391659,8400540391672) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (283307/800000:ℚ) (1929510318416,1929510318441) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (883307/800000:ℚ) (11700051076615,11700051076630) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw17,![pw54,pw55,pw56,pw55]⟩

private def gap6Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap6 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw57 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (64/73:ℚ) (9468551800136,9468551800152) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (64/55:ℚ) (10649191605936,10649191605956) (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_sharp box_1010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw58,pw59] (by decide +kernel) (gx:=gap6Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw60 := cornerPower qLo qHi (1777259/2000000:ℚ) (8293240777664,8293240777678) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (722741/2000000:ℚ) (1992377371610,1992377371635) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1222741/2000000:ℚ) (4584591163332,4584591163359) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (277259/2000000:ℚ) (436388599134,436388599146) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw17,![pw60,pw61,pw62,pw63]⟩

private def pw64 := cornerPower qLo qHi (3693363/4000000:ℚ) (8812519141713,8812519141724) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (2306637/4000000:ℚ) (4178938664110,4178938664138) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (306637/4000000:ℚ) (170638358684,170638358692) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw64,pw65,pw65,pw66]⟩

private def gap7Cap : ℚ := 4*(pw17.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw17 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw69 := cornerPower (2-qHi) (2-qLo) (64/41:ℚ) (12030028075179,12030028075239) (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_sharp box_10110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw51,pw68,pw69] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw70 := cornerPower qLo qHi (372231/400000:ℚ) (8922241206169,8922241206179) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (227769/400000:ℚ) (4096123568941,4096123568968) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (427769/400000:ℚ) (11122452881592,11122452881603) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw70,pw71,pw72,pw71]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw41.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw73 := cornerPower (2-qHi) (2-qLo) (64/37:ℚ) (12553646575276,12553646575352) (by decide +kernel)

private def pw74 := cornerPower (2-qHi) (2-qLo) (64/71:ℚ) (9578351800554,9578351800568) (by decide +kernel)

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_sharp box_10111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw73,pw74,pw73] (by decide +kernel) (gx:=gap8Cap) (gy:=gap4Cap)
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

private def pw75 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (3745367/4000000:ℚ) (9009995554088,9009995554097) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (3254633/4000000:ℚ) (7211971129634,7211971129652) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (4745367/4000000:ℚ) (13110515644799,13110515644826) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw76,pw77,pw76,pw78]⟩

private def pw79 := cornerPower qLo qHi (1887157/2000000:ℚ) (9120615215806,9120615215815) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (1612843/2000000:ℚ) (7110570212176,7110570212196) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (887157/2000000:ℚ) (2757156778317,2757156778343) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (1387157/2000000:ℚ) (5599413240162,5599413240187) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw12,pw75,![pw79,pw80,pw81,pw82]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw41.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw83 := cornerPower (2-qHi) (2-qLo) (64/61:ℚ) (10201254666726,10201254666734) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (64/53:ℚ) (10814172047102,10814172047126) (by decide +kernel)

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_sharp box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt15 pt9 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw84,pw67,pw85] (by decide +kernel) (gx:=gap3Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw86 := cornerPower qLo qHi (971053/1000000:ℚ) (9545101024107,9545101024113) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (1028947/1000000:ℚ) (10462668098112,10462668098119) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw86,pw87,pw86,pw86]⟩

private def pw88 := cornerPower qLo qHi (3913159/4000000:ℚ) (9658092268249,9658092268254) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (4086841/4000000:ℚ) (10346277784566,10346277784571) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1913159/4000000:ℚ) (3106864862050,3106864862077) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw88,pw89,pw90,pw90]⟩

private def pw91 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw91.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw92 := cornerPower (2-qHi) (2-qLo) (64/63:ℚ) (10065575659940,10065575659944) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw94 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_sharp box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw92,pw94] (by decide +kernel) (gx:=gap3Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half false false

private def pw95 := cornerPower qLo qHi (1459977/1600000:ℚ) (8648877607581,8648877607592) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (940023/1600000:ℚ) (4304304426184,4304304426211) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (259977/1600000:ℚ) (561269292290,561269292303) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (1059977/1600000:ℚ) (5206805962267,5206805962292) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (303103/320000:ℚ) (9176111669494,9176111669502) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (256897/320000:ℚ) (7060068718713,7060068718733) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (63103/320000:ℚ) (762856736494,762856736510) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (143103/320000:ℚ) (2792888776140,2792888776167) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw17,pw75,![pw99,pw100,pw101,pw102]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw104 := cornerPower (2-qHi) (2-qLo) (64/29:ℚ) (13889365662745,13889365662866) (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_sharp box_110100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt16 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw103,pw104,pw43] (by decide +kernel) (gx:=gap11Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half false true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw105 := cornerPower qLo qHi (14628717/16000000:ℚ) (8676072540800,8676072540812) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9371283/16000000:ℚ) (4283315242146,4283315242173) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (628717/16000000:ℚ) (59166248932,59166248937) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (8628717/16000000:ℚ) (3757981615750,3757981615778) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (15184097/16000000:ℚ) (9203906465517,9203906465525) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (12815903/16000000:ℚ) (7034867821521,7034867821541) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (1184097/16000000:ℚ) (161373072976,161373072984) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (5184097/16000000:ℚ) (1675888323505,1675888323528) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw27,pw75,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw114.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (64/13:ℚ) (19377786041772,19377786042104) (by decide +kernel)

private def pw116 := cornerPower (2-qHi) (2-qLo) (64/43:ℚ) (11794560344144,11794560344197) (by decide +kernel)

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_sharp box_1101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw103,pw115,pw116] (by decide +kernel) (gx:=gap12Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw117 := cornerPower qLo qHi (3803261/4000000:ℚ) (9231732274876,9231732274884) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (3196739/4000000:ℚ) (7009700198847,7009700198867) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (196739/4000000:ℚ) (84450134892,84450134898) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (803261/4000000:ℚ) (785161323941,785161323957) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw75,![pw117,pw118,pw119,pw120]⟩

private def gap13Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw121 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw122 := cornerPower (2-qHi) (2-qLo) (64/35:ℚ) (12846543145016,12846543145101) (by decide +kernel)

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_sharp box_1101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt10 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw103,pw121,pw122] (by decide +kernel) (gx:=gap13Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 false check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw123 := cornerPower qLo qHi (1571053/1600000:ℚ) (9714771732353,9714771732358) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (1628947/1600000:ℚ) (10288263005150,10288263005155) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (371053/1600000:ℚ) (986392142552,986392142571) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw123,pw124,pw125,pw125]⟩

private def pw126 := cornerPower (2-qHi) (2-qLo) (64/31:ℚ) (13510187977112,13510187977219) (by decide +kernel)

private def pw127 := cornerPower (2-qHi) (2-qLo) (64/45:ℚ) (11574100048402,11574100048449) (by decide +kernel)

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_sharp box_110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt18 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw126,pw127] (by decide +kernel) (gx:=gap11Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def box_1101110 : RayRectangle := box_110111.half false false

private def pw128 := cornerPower qLo qHi (15739477/16000000:ℚ) (9743157342696,9743157342701) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (16260523/16000000:ℚ) (10259300787198,10259300787203) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (1739477/16000000:ℚ) (296872240685,296872240695) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw128,pw129,pw130,pw130]⟩

private def pw131 := cornerPower (2-qHi) (2-qLo) (64/15:ℚ) (18260406639208,18260406639494) (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_sharp box_1101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt24 pt22 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw93,pw131,pw104] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def pw132 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (15461787/16000000:ℚ) (9472115549581,9472115549588) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (14538213/16000000:ℚ) (8591151275386,8591151275398) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (1461787/16000000:ℚ) (225346122234,225346122243) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (3461787/16000000:ℚ) (883661229717,883661229734) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw27,pw132,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (7745367/8000000:ℚ) (9500237635778,9500237635785) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (7254633/8000000:ℚ) (8564054985314,8564054985326) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (254633/8000000:ℚ) (42367544292,42367544297) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (745367/8000000:ℚ) (232459729029,232459729038) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw132,![pw137,pw138,pw139,pw140]⟩

private def gap14Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw91.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw91 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw141 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (64/21:ℚ) (15880414359611,15880414359802) (by decide +kernel)

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_sharp box_11011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw43,pw121,pw142] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11011111 : RayRectangle := box_1101111.half true true

private def pw143 := cornerPower qLo qHi (1971053/2000000:ℚ) (9771573507409,9771573507414) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (2028947/2000000:ℚ) (10230368713389,10230368713394) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (28947/2000000:ℚ) (12150050370,12150050373) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw143,pw144,pw145,pw145]⟩

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw13.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw146 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw147 := cornerPower (2-qHi) (2-qLo) (64/7:ℚ) (25054459750038,25054459750632) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_sharp box_11011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt27 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw93,pw147,pw148] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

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

private def pw149 := cornerPower qLo qHi (14686611/16000000:ℚ) (8730556871480,8730556871491) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (9313389/16000000:ℚ) (4241450595807,4241450595834) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (3313389/16000000:ℚ) (824379657760,824379657776) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (4686611/16000000:ℚ) (1428240002799,1428240002821) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw27,pw12,![pw149,pw150,pw151,pw152]⟩

private def pw153 := cornerPower qLo qHi (15241991/16000000:ℚ) (9259589073064,9259589073072) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (12758009/16000000:ℚ) (6984565881933,6984565881953) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (2758009/16000000:ℚ) (616371586475,616371586490) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1241991/16000000:ℚ) (174056077875,174056077882) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw27,pw75,![pw153,pw154,pw155,pw156]⟩

private def gap16Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_sharp box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt23 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw83,pw103,pw148,pw52] (by decide +kernel) (gx:=gap16Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw157 := cornerPower qLo qHi (7357779/8000000:ℚ) (8757846217350,8757846217361) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (4642221/8000000:ℚ) (4220575231087,4220575231114) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (2642221/8000000:ℚ) (1727593252412,1727593252436) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (1357779/8000000:ℚ) (601402679011,601402679025) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw17,pw12,![pw157,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (7635469/8000000:ℚ) (9287476835643,9287476835651) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (6364531/8000000:ℚ) (6959464902122,6959464902142) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (2364531/8000000:ℚ) (1448798757879,1448798757901) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (364531/8000000:ℚ) (74817260248,74817260253) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw17,pw75,![pw161,pw162,pw163,pw164]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw114.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw166 := cornerPower (2-qHi) (2-qLo) (64/19:ℚ) (16553953194433,16553953194651) (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_sharp box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt30 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw103,pw165,pw166] (by decide +kernel) (gx:=gap17Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half false true

private def pw167 := cornerPower qLo qHi (239513/250000:ℚ) (9343345156539,9343345156546) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (197987/250000:ℚ) (6909363079687,6909363079707) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (135487/250000:ℚ) (3787326972171,3787326972199) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (72987/250000:ℚ) (1420787983040,1420787983062) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw12,pw75,![pw167,pw168,pw169,pw170]⟩

private def pw171 := cornerPower (2-qHi) (2-qLo) (64/51:ℚ) (10988205271658,10988205271688) (by decide +kernel)

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_sharp box_111001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt32 pt13 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw171,pw73,pw166] (by decide +kernel) (gx:=gap4Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half false false

private def box_11101000 : RayRectangle := box_1110100.half true false

private def box_111010000 : RayRectangle := box_11101000.half false false

private def pw172 := cornerPower qLo qHi (6091007/6400000:ℚ) (9245656801895,9245656801903) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (5108993/6400000:ℚ) (6997128875214,6997128875233) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (708993/6400000:ℚ) (305849700646,305849700656) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (891007/6400000:ℚ) (439337647968,439337647980) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw113,pw75,![pw172,pw173,pw174,pw175]⟩

private def pw176 := cornerPower qLo qHi (6202083/6400000:ℚ) (9514310214261,9514310214267) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (5797917/6400000:ℚ) (8550518690161,8550518690173) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (597917/6400000:ℚ) (233463599461,233463599470) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (202083/6400000:ℚ) (41833645962,41833645967) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw113,pw132,![pw176,pw177,pw178,pw179]⟩

private def pw180 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap18Cap : ℚ := 4*(pw180.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw180 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_111010000 : CornerCheck form profiles criticalQ box_111010000 :=
  cornerCheck_sharp box_111010000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt27 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw43,pw114,pw115] (by decide +kernel) (gx:=gap18Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_111010001 : RayRectangle := box_11101000.half false true

private def pw181 := cornerPower qLo qHi (15519681/16000000:ℚ) (9528390479026,9528390479032) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (14480319/16000000:ℚ) (8536990299294,8536990299307) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2480319/16000000:ℚ) (520948315960,520948315974) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (480319/16000000:ℚ) (38614605583,38614605587) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw27,pw132,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw185.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw185 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw186 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw187 := cornerPower (2-qHi) (2-qLo) (64/9:ℚ) (22572829167519,22572829167994) (by decide +kernel)

private theorem check_111010001 : CornerCheck form profiles criticalQ box_111010001 :=
  cornerCheck_sharp box_111010001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt35 pt30 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw45,pw186,pw187] (by decide +kernel) (gx:=gap19Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11101000 : CornerCheck form profiles criticalQ box_11101000 :=
  cornerCheck_split box_11101000 false check_111010000 check_111010001

private def box_11101001 : RayRectangle := box_1110100.half true true

private def box_111010010 : RayRectangle := box_11101001.half false false

private def pw188 := cornerPower qLo qHi (6313159/6400000:ℚ) (9785793040373,9785793040378) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (6486841/6400000:ℚ) (10215913987505,10215913987510) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (486841/6400000:ℚ) (168560309986,168560309994) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw113,pw0,![pw188,pw189,pw190,pw190]⟩

private def pw191 := cornerPower (2-qHi) (2-qLo) (64/65:ℚ) (9935858403017,9935858403022) (by decide +kernel)

private theorem check_111010010 : CornerCheck form profiles criticalQ box_111010010 :=
  cornerCheck_sharp box_111010010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt28 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw121,pw121] (by decide +kernel) (gx:=gap18Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_111010011 : RayRectangle := box_11101001.half false true

private def pw192 := cornerPower qLo qHi (15797371/16000000:ℚ) (9800020203200,9800020203204) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (16202629/16000000:ℚ) (10201466806024,10201466806029) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2202629/16000000:ℚ) (431582836868,431582836880) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw192,pw193,pw194,pw194]⟩

private def pw195 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private theorem check_111010011 : CornerCheck form profiles criticalQ box_111010011 :=
  cornerCheck_sharp box_111010011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw195,pw187] (by decide +kernel) (gx:=gap19Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101001 : CornerCheck form profiles criticalQ box_11101001 :=
  cornerCheck_split box_11101001 false check_111010010 check_111010011

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_split box_1110100 true check_11101000 check_11101001

private def box_1110101 : RayRectangle := box_111010.half false true

private def pw196 := cornerPower qLo qHi (7913159/8000000:ℚ) (9828497406837,9828497406841) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (8086841/8000000:ℚ) (10172595087460,10172595087464) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (2086841/8000000:ℚ) (1188542981727,1188542981747) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw17,pw0,![pw196,pw197,pw198,pw198]⟩

private def pw199 := cornerPower (2-qHi) (2-qLo) (64/17:ℚ) (17336043031982,17336043032230) (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_sharp box_1110101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt38 pt32 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw166,pw199] (by decide +kernel) (gx:=gap17Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 false check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw200 := cornerPower qLo qHi (3887157/4000000:ℚ) (9556574055502,9556574055508) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (3612843/4000000:ℚ) (8509957243535,8509957243547) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1112843/4000000:ℚ) (1316295747384,1316295747405) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (612843/4000000:ℚ) (511344976976,511344976989) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw17,pw132,![pw200,pw201,pw202,pw203]⟩

private def pw204 := cornerPower qLo qHi (7803261/8000000:ℚ) (9613033313162,9613033313168) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (7196739/8000000:ℚ) (8455986127989,8455986128002) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (4196739/8000000:ℚ) (3596899760439,3596899760467) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (3196739/8000000:ℚ) (2336566732947,2336566732973) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw12,pw132,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_sharp box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt40 pt33 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw45,pw122,pw208] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1110111 : RayRectangle := box_111011.half true true

private def pw209 := cornerPower qLo qHi (3971053/4000000:ℚ) (9885543245023,9885543245027) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (4028947/4000000:ℚ) (10114942306440,10114942306444) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (2028947/4000000:ℚ) (3410122904461,3410122904489) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw209,pw210,pw211,pw211]⟩

private def pw212 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw213 := cornerPower (2-qHi) (2-qLo) (64/33:ℚ) (13164130878489,13164130878585) (by decide +kernel)

private theorem check_1110111 : CornerCheck form profiles criticalQ box_1110111 :=
  cornerCheck_sharp box_1110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt39 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw212,pw213] (by decide +kernel) (gx:=gap4Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw214 := cornerPower qLo qHi (772231/800000:ℚ) (9455452302907,9455452302914) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (627769/800000:ℚ) (6809560870400,6809560870421) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (827769/800000:ℚ) (10555719239584,10555719239590) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw75,![pw214,pw215,pw216,pw215]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (64/69:ℚ) (9692617878891,9692617878902) (by decide +kernel)

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_sharp box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt33 pt14 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw141,pw171,pw217,pw171] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half false false

private def pw218 := cornerPower qLo qHi (7693363/8000000:ℚ) (9399337043352,9399337043359) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (6306637/8000000:ℚ) (6859394984310,6859394984330) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (4306637/8000000:ℚ) (3747327150997,3747327151024) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw75,pw75,![pw218,pw219,pw219,pw220]⟩

private def pw221 := cornerPower qLo qHi (489513/500000:ℚ) (9669615219427,9669615219432) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (447987/500000:ℚ) (8402141849817,8402141849830) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (385487/500000:ℚ) (6621588862053,6621588862074) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (322987/500000:ℚ) (5002625039094,5002625039121) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw75,pw132,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_sharp box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt41 pt44 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw45,pw171,pw225] (by decide +kernel) (gx:=gap9Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half false true

private def pw226 := cornerPower qLo qHi (1572231/1600000:ℚ) (9726319585958,9726319585962) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (1427769/1600000:ℚ) (8348424621364,8348424621377) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (1627769/1600000:ℚ) (10276473176100,10276473176105) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw132,![pw226,pw227,pw228,pw227]⟩

private def pw229 := cornerPower (2-qHi) (2-qLo) (64/67:ℚ) (9811669256003,9811669256011) (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_sharp box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt45 pt43 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw92,pw45,pw229,pw45] (by decide +kernel) (gx:=gap10Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 false check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw230 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (15745367/16000000:ℚ) (9748936855555,9748936855560) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (15254633/16000000:ℚ) (9271764666025,9271764666033) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (8254633/16000000:ℚ) (3503051886363,3503051886391) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (7254633/16000000:ℚ) (2854684995103,2854684995130) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw12,pw230,![pw231,pw232,pw233,pw234]⟩

private def pw235 := cornerPower qLo qHi (15803261/16000000:ℚ) (9805812139740,9805812139744) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (15196739/16000000:ℚ) (9216054995686,9216054995694) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (12196739/16000000:ℚ) (6503850658339,6503850658361) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (11196739/16000000:ℚ) (5679181588925,5679181588950) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw75,pw230,![pw235,pw236,pw237,pw238]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw13.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw239 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_sharp box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt45 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw141,pw239,pw127] (by decide +kernel) (gx:=gap9Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half false false

private def pw240 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (7887157/8000000:ℚ) (9777359234474,9777359234479) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (7612843/8000000:ℚ) (9243894341781,9243894341789) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (5112843/8000000:ℚ) (4918579053467,4918579053494) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (4612843/8000000:ℚ) (4178319877167,4178319877195) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw240,pw230,![pw241,pw242,pw243,pw244]⟩

private def pw245 := cornerPower qLo qHi (15913159/16000000:ℚ) (9914111833409,9914111833412) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (16086841/16000000:ℚ) (10086161288982,10086161288985) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (10086841/16000000:ℚ) (4813148858132,4813148858159) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw240,pw0,![pw245,pw246,pw247,pw247]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw41.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap22Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw67.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_sharp box_111111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt42 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw69,pw69] (by decide +kernel) (gx:=gap21Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half false true

private def pw248 := cornerPower qLo qHi (7971053/8000000:ℚ) (9942710837312,9942710837316) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (8028947/8000000:ℚ) (10057410550318,10057410550321) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (6028947/8000000:ℚ) (6386893890529,6386893890551) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw75,pw0,![pw248,pw249,pw250,pw250]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw68.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw68 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw251 := cornerPower (2-qHi) (2-qLo) (64/49:ℚ) (11172173339964,11172173339999) (by decide +kernel)

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_sharp box_111111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw251,pw251] (by decide +kernel) (gx:=gap23Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 false check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw252 := cornerPower qLo qHi (3172231/3200000:ℚ) (9862809436490,9862809436494) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (3027769/3200000:ℚ) (9160469335912,9160469335920) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (3227769/3200000:ℚ) (10137888746302,10137888746305) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw230,![pw252,pw253,pw254,pw253]⟩

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_sharp box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt48 pt46 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw83,pw93,pw83] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def pw255 := cornerPower qLo qHi (989513/1000000:ℚ) (9834295548131,9834295548135) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (947987/1000000:ℚ) (9188246652215,9188246652223) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (885487/1000000:ℚ) (8246805486182,8246805486196) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (822987/1000000:ℚ) (7343465151033,7343465151052) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw132,pw230,![pw255,pw256,pw257,pw258]⟩

private def pw259 := cornerPower qLo qHi (15971053/16000000:ℚ) (9971340233800,9971340233804) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (16028947/16000000:ℚ) (10028690113090,10028690113093) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (14028947/16000000:ℚ) (8119077960774,8119077960789) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw132,pw0,![pw259,pw260,pw261,pw261]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_sharp box_111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt51 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw28,pw28] (by decide +kernel) (gx:=gap14Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw262 := cornerPower qLo qHi (31/32:ℚ) (9509246078619,9509246078626) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (31803261/32000000:ℚ) (9902730394691,9902730394694) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (31196739/32000000:ℚ) (9605075426426,9605075426432) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (28196739/32000000:ℚ) (8182849745293,8182849745307) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (27196739/32000000:ℚ) (7727679720392,7727679720408) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw132,pw262,![pw263,pw264,pw265,pw266]⟩

private def pw267 := cornerPower qLo qHi (6372231/6400000:ℚ) (9931317287990,9931317287993) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (6227769/6400000:ℚ) (9576839094517,9576839094523) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (6427769/6400000:ℚ) (10068857257223,10068857257226) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw262,![pw267,pw268,pw269,pw268]⟩

private def pw270 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap24Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) pw67.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_sharp box_1111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt55 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw92,pw191,pw92] (by decide +kernel) (gx:=gap15Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def box_11111111110 : RayRectangle := box_1111111111.half false false

private def pw271 := cornerPower qLo qHi (1989513/2000000:ℚ) (9917020039693,9917020039696) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (1947987/2000000:ℚ) (9590953425396,9590953425402) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (1885487/2000000:ℚ) (9107826140943,9107826140951) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (1822987/2000000:ℚ) (8633977789952,8633977789964) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw230,pw262,![pw271,pw272,pw273,pw274]⟩

private def pw275 := cornerPower qLo qHi (31971053/32000000:ℚ) (9985666322113,9985666322116) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (32028947/32000000:ℚ) (10014341264606,10014341264609) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (30028947/32000000:ℚ) (9041477036985,9041477036995) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw230,pw0,![pw275,pw276,pw277,pw277]⟩

private def gap25Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) pw141.cert.values.hi

private theorem gap25 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111110 : CornerCheck form profiles criticalQ box_11111111110 :=
  cornerCheck_sharp box_11111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt54 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw83,pw83] (by decide +kernel) (gx:=gap20Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_11111111111 : RayRectangle := box_1111111111.half false true

private def box_111111111110 : RayRectangle := box_11111111111.half true false

private def pw278 := cornerPower qLo qHi (63/64:ℚ) (9753483836499,9753483836504) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (63803261/64000000:ℚ) (9951321334869,9951321334872) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (63196739/64000000:ℚ) (9801803621234,9801803621238) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (60196739/64000000:ℚ) (9074629208938,9074629208947) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (59196739/64000000:ℚ) (8836860478328,8836860478338) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw230,pw278,![pw279,pw280,pw281,pw282]⟩

private def pw283 := cornerPower qLo qHi (12772231/12800000:ℚ) (9965636806182,9965636806185) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (12627769/12800000:ℚ) (9787575502473,9787575502478) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (12827769/12800000:ℚ) (10034406830089,10034406830092) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw0,pw278,![pw283,pw284,pw285,pw284]⟩

private def pw286 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def gap26Cap : ℚ := cornerBlendUpper qHi (31/32:ℚ) (63/64:ℚ) pw141.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((31/32:ℚ):ℝ) ((63/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw141 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111110 : CornerCheck form profiles criticalQ box_111111111110 :=
  cornerCheck_sharp box_111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt57 pt59 pt56 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap22Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_111111111111 : RayRectangle := box_11111111111.half true true

private def box_1111111111110 : RayRectangle := box_111111111111.half true false

private def pw287 := cornerPower qLo qHi (127/128:ℚ) (9876458053070,9876458053074) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (127745367/128000000:ℚ) (9968488369448,9968488369451) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (127254633/128000000:ℚ) (9907862107023,9907862107026) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (120254633/128000000:ℚ) (9058047525276,9058047525285) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (119254633/128000000:ℚ) (8938952676496,8938952676506) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw230,pw287,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (25572231/25600000:ℚ) (9982812946099,9982812946102) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (25427769/25600000:ℚ) (9893577335855,9893577335859) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (25627769/25600000:ℚ) (10017197962964,10017197962967) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw0,pw287,![pw292,pw293,pw294,pw293]⟩

private def pw295 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap27Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (127/128:ℚ) pw92.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((127/128:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111110 : CornerCheck form profiles criticalQ box_1111111111110 :=
  cornerCheck_sharp box_1111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt59 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap22Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel)

private def box_1111111111111 : RayRectangle := box_111111111111.half true true

private def box_11111111111110 : RayRectangle := box_1111111111111.half false false

private def pw296 := cornerPower qLo qHi (127803261/128000000:ℚ) (9975649708828,9975649708831) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (127196739/128000000:ℚ) (9900718770618,9900718770621) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (124196739/128000000:ℚ) (9533170161399,9533170161406) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (123196739/128000000:ℚ) (9411797455017,9411797455024) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw262,pw287,![pw296,pw297,pw298,pw299]⟩

private def pw300 := cornerPower qLo qHi (63971053/64000000:ℚ) (9992832212537,9992832212540) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (64028947/64000000:ℚ) (10007169684140,10007169684143) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (62028947/64000000:ℚ) (9516283867695,9516283867702) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw262,pw0,![pw300,pw301,pw302,pw302]⟩

private def pw303 := cornerPower (2-qHi) (2-qLo) (128/127:ℚ) (10032605167183,10032605167187) (by decide +kernel)

private def gap28Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (1:ℚ) pw303.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((1:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111110 : CornerCheck form profiles criticalQ box_11111111111110 :=
  cornerCheck_sharp box_11111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt61 pt58 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw92,pw92] (by decide +kernel) (gx:=gap24Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_11111111111111 : RayRectangle := box_1111111111111.half false true

private def box_111111111111110 : RayRectangle := box_11111111111111.half true false

private def pw304 := cornerPower qLo qHi (255/256:ℚ) (9938158176039,9938158176042) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (255745367/256000000:ℚ) (9984239596486,9984239596489) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (255254633/256000000:ℚ) (9953891707277,9953891707280) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (248254633/256000000:ℚ) (9524725633415,9524725633421) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (247254633/256000000:ℚ) (9463987442539,9463987442546) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw262,pw304,![pw305,pw306,pw307,pw308]⟩

private def pw309 := cornerPower qLo qHi (51172231/51200000:ℚ) (9991405109109,9991405109112) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (51027769/51200000:ℚ) (9946736137934,9946736137937) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (51227769/51200000:ℚ) (10008597618155,10008597618158) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw0,pw304,![pw309,pw310,pw311,pw310]⟩

private def pw312 := cornerPower qLo qHi (1/512:ℚ) (508052633,508052636) (by decide +kernel)

private def gap29Cap : ℚ := cornerBlendUpper qHi (127/128:ℚ) (255/256:ℚ) pw303.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((127/128:ℚ):ℝ) ((255/256:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw303 (B:=(127/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111110 : CornerCheck form profiles criticalQ box_111111111111110 :=
  cornerCheck_sharp box_111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt63 pt65 pt62 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap25Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_111111111111111 : RayRectangle := box_11111111111111.half true true

private def box_1111111111111110 : RayRectangle := box_111111111111111.half false false

private def pw313 := cornerPower qLo qHi (255803261/256000000:ℚ) (9987822115637,9987822115640) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (255196739/256000000:ℚ) (9950313685211,9950313685214) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (252196739/256000000:ℚ) (9765555519572,9765555519577) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (251196739/256000000:ℚ) (9704253858488,9704253858493) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw278,pw304,![pw313,pw314,pw315,pw316]⟩

private def pw317 := cornerPower qLo qHi (127971053/128000000:ℚ) (9996415869161,9996415869164) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (128028947/128000000:ℚ) (10003584605006,10003584605009) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (126028947/128000000:ℚ) (9757035574781,9757035574785) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw278,pw0,![pw317,pw318,pw319,pw319]⟩

private def pw320 := cornerPower (2-qHi) (2-qLo) (256/255:ℚ) (10016257350632,10016257350636) (by decide +kernel)

private def gap30Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (1:ℚ) pw320.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111110 : CornerCheck form profiles criticalQ box_1111111111111110 :=
  cornerCheck_sharp box_1111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt65 pt64 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw146,pw146] (by decide +kernel) (gx:=gap26Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111111111111111 : RayRectangle := box_111111111111111.half false true

private def box_11111111111111110 : RayRectangle := box_1111111111111111.half true false

private def pw321 := cornerPower qLo qHi (511/512:ℚ) (9969061389799,9969061389802) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (511745367/512000000:ℚ) (9992118651420,9992118651423) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (511254633/512000000:ℚ) (9976936023037,9976936023040) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (504254633/512000000:ℚ) (9761295204105,9761295204109) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (503254633/512000000:ℚ) (9730631508387,9730631508391) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw278,pw321,![pw322,pw323,pw324,pw325]⟩

private def pw326 := cornerPower qLo qHi (102372231/102400000:ℚ) (9995702213607,9995702213610) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (102227769/102400000:ℚ) (9973354945661,9973354945664) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (102427769/102400000:ℚ) (10004298468207,10004298468210) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw0,pw321,![pw326,pw327,pw328,pw327]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (63/64:ℚ) (1:ℚ) pw92.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((63/64:ℚ):ℝ) ((1:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw92 (B:=(63/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw329 := cornerPower qLo qHi (1/1024:ℚ) (169350877,169350880) (by decide +kernel)

private def gap32Cap : ℚ := cornerBlendUpper qHi (255/256:ℚ) (511/512:ℚ) pw320.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((255/256:ℚ):ℝ) ((511/512:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw320 (B:=(255/256:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111110 : CornerCheck form profiles criticalQ box_11111111111111110 :=
  cornerCheck_sharp box_11111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt69 pt66 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_11111111111111111 : RayRectangle := box_1111111111111111.half true true

private def box_111111111111111110 : RayRectangle := box_11111111111111111.half false false

private def pw330 := cornerPower qLo qHi (511803261/512000000:ℚ) (9993910373233,9993910373236) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (511196739/512000000:ℚ) (9975145425039,9975145425042) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (508196739/512000000:ℚ) (9882521172886,9882521172890) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (507196739/512000000:ℚ) (9851717338307,9851717338311) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw287,pw321,![pw330,pw331,pw332,pw333]⟩

private def pw334 := cornerPower qLo qHi (255971053/256000000:ℚ) (9998207875306,9998207875309) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (256028947/256000000:ℚ) (10001792243234,10001792243237) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (254028947/256000000:ℚ) (9878242092855,9878242092859) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw287,pw0,![pw334,pw335,pw336,pw336]⟩

private def pw337 := cornerPower (2-qHi) (2-qLo) (512/511:ℚ) (10008117420535,10008117420538) (by decide +kernel)

private def gap33Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1:ℚ) pw337.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw337 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111110 :=
  cornerCheck_sharp box_111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt68 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw146,pw146] (by decide +kernel) (gx:=gap27Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private def box_111111111111111111 : RayRectangle := box_11111111111111111.half false true

private def box_1111111111111111110 : RayRectangle := box_111111111111111111.half true false

private def pw338 := cornerPower qLo qHi (1023/1024:ℚ) (9984526272140,9984526272143) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (1023745367/1024000000:ℚ) (9996059039033,9996059039036) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (1023254633/1024000000:ℚ) (9988465554611,9988465554614) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (1016254633/1024000000:ℚ) (9880381547375,9880381547379) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1015254633/1024000000:ℚ) (9864976425355,9864976425358) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw287,pw338,![pw339,pw340,pw341,pw342]⟩

private def pw343 := cornerPower qLo qHi (204772231/204800000:ℚ) (9997851021571,9997851021574) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (204627769/204800000:ℚ) (9986674193150,9986674193153) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (204827769/204800000:ℚ) (10002149148880,10002149148883) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw338,![pw343,pw344,pw345,pw344]⟩

private def pw346 := cornerPower qLo qHi (1/2048:ℚ) (56450291,56450294) (by decide +kernel)

private def gap34Cap : ℚ := cornerBlendUpper qHi (511/512:ℚ) (1023/1024:ℚ) pw337.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((511/512:ℚ):ℝ) ((1023/1024:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw337 (B:=(511/512:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111110 :=
  cornerCheck_sharp box_1111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt73 pt70 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap28Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1111111111111111111 : RayRectangle := box_111111111111111111.half true true

private def box_11111111111111111110 : RayRectangle := box_1111111111111111111.half false false

private def pw347 := cornerPower qLo qHi (1023803261/1024000000:ℚ) (9996955015483,9996955015486) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (1023196739/1024000000:ℚ) (9987569859058,9987569859061) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (1020196739/1024000000:ℚ) (9941196539209,9941196539212) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (1019196739/1024000000:ℚ) (9925756472321,9925756472325) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw304,pw338,![pw347,pw348,pw349,pw350]⟩

private def pw351 := cornerPower qLo qHi (511971053/512000000:ℚ) (9999103922834,9999103922837) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (512028947/512000000:ℚ) (10000896106799,10000896106802) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (510028947/512000000:ℚ) (9939052233621,9939052233625) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw304,pw0,![pw351,pw352,pw353,pw353]⟩

private def pw354 := cornerPower (2-qHi) (2-qLo) (1024/1023:ℚ) (10004055903215,10004055903218) (by decide +kernel)

private def gap35Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (1:ℚ) pw354.cert.values.hi

private theorem gap35 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentBlendGap_rational_separated pw354 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111110 :=
  cornerCheck_sharp box_11111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt73 pt72 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw146,pw146] (by decide +kernel) (gx:=gap29Cap) (gy:=gap35Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_11111111111111111111 : RayRectangle := box_1111111111111111111.half false true

private def box_111111111111111111110 : RayRectangle := box_11111111111111111111.half true false

private def pw355 := cornerPower qLo qHi (2047/2048:ℚ) (9992262030604,9992262030607) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (2047745367/2048000000:ℚ) (9998029447851,9998029447854) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (2047254633/2048000000:ℚ) (9994232163171,9994232163174) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (2040254633/2048000000:ℚ) (9940124365075,9940124365078) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (2039254633/2048000000:ℚ) (9932403531880,9932403531884) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw304,pw355,![pw356,pw357,pw358,pw359]⟩

private def pw360 := cornerPower qLo qHi (409572231/409600000:ℚ) (9998925489477,9998925489480) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (409427769/409600000:ℚ) (9993336276797,9993336276801) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (409627769/409600000:ℚ) (10001074553133,10001074553136) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw0,pw355,![pw360,pw361,pw362,pw361]⟩

private def pw363 := cornerPower qLo qHi (1/4096:ℚ) (18816763,18816766) (by decide +kernel)

private def gap36Cap : ℚ := cornerBlendUpper qHi (1023/1024:ℚ) (2047/2048:ℚ) pw354.cert.values.hi

private theorem gap36 : MomentBlendGap criticalQ ((1023/1024:ℚ):ℝ) ((2047/2048:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentBlendGap_rational_separated pw354 (B:=(1023/1024:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt74 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap30Cap) (gy:=gap36Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_111111111111111111111 : RayRectangle := box_11111111111111111111.half true true

private def box_1111111111111111111110 : RayRectangle := box_111111111111111111111.half false false

private def pw364 := cornerPower qLo qHi (2047803261/2048000000:ℚ) (9998477464959,9998477464962) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (2047196739/2048000000:ℚ) (9993784216279,9993784216282) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (2044196739/2048000000:ℚ) (9970582270174,9970582270177) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (2043196739/2048000000:ℚ) (9962852711918,9962852711921) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw321,pw355,![pw364,pw365,pw366,pw367]⟩

private def pw368 := cornerPower qLo qHi (1023971053/1024000000:ℚ) (9999551957712,9999551957715) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (1024028947/1024000000:ℚ) (10000448049694,10000448049697) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (1022028947/1024000000:ℚ) (9969508927396,9969508927399) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw321,pw0,![pw368,pw369,pw370,pw370]⟩

private def pw371 := cornerPower (2-qHi) (2-qLo) (2048/2047:ℚ) (10002027250672,10002027250675) (by decide +kernel)

private def gap37Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (1:ℚ) pw371.cert.values.hi

private theorem gap37 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((1:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentBlendGap_rational_separated pw371 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111111111111111111110 : CornerCheck form profiles criticalQ box_1111111111111111111110 :=
  cornerCheck_sharp box_1111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt77 pt76 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw146,pw146] (by decide +kernel) (gx:=gap32Cap) (gy:=gap37Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_1111111111111111111111 : RayRectangle := box_111111111111111111111.half false true

private def box_11111111111111111111110 : RayRectangle := box_1111111111111111111111.half true false

private def pw372 := cornerPower qLo qHi (4095/4096:ℚ) (9996130738963,9996130738966) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (4095745367/4096000000:ℚ) (9999014706009,9999014706012) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (4095254633/4096000000:ℚ) (9997115928063,9997115928066) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (4088254633/4096000000:ℚ) (9970045593454,9970045593457) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (4087254633/4096000000:ℚ) (9966180614567,9966180614570) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw321,pw372,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (819172231/819200000:ℚ) (9999462739411,9999462739414) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (819027769/819200000:ℚ) (9996667933472,9996667933475) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (819227769/819200000:ℚ) (10000537271239,10000537271242) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw372,![pw377,pw378,pw379,pw378]⟩

private def pw380 := cornerPower qLo qHi (1/8192:ℚ) (6272253,6272256) (by decide +kernel)

private def gap38Cap : ℚ := cornerBlendUpper qHi (2047/2048:ℚ) (4095/4096:ℚ) pw371.cert.values.hi

private theorem gap38 : MomentBlendGap criticalQ ((2047/2048:ℚ):ℝ) ((4095/4096:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentBlendGap_rational_separated pw371 (B:=(2047/2048:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11111111111111111111110 : CornerCheck form profiles criticalQ box_11111111111111111111110 :=
  cornerCheck_sharp box_11111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt79 pt81 pt78 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw146,pw191,pw146] (by decide +kernel) (gx:=gap33Cap) (gy:=gap38Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111111111111111111111 : RayRectangle := box_1111111111111111111111.half true true

private def box_111111111111111111111110 : RayRectangle := box_11111111111111111111111.half false false

private def pw381 := cornerPower qLo qHi (4095803261/4096000000:ℚ) (9999238721784,9999238721787) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (4095196739/4096000000:ℚ) (9996891929841,9996891929844) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (4092196739/4096000000:ℚ) (9985287136773,9985287136776) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (4091196739/4096000000:ℚ) (9981419978010,9981419978013) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw338,pw372,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (2047971053/2048000000:ℚ) (9999775977929,9999775977932) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (2048028947/2048000000:ℚ) (10000224023920,10000224023923) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (2046028947/2048000000:ℚ) (9984750168063,9984750168066) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw338,pw0,![pw385,pw386,pw387,pw387]⟩

private def pw388 := cornerPower (2-qHi) (2-qLo) (4096/4095:ℚ) (10001013450205,10001013450208) (by decide +kernel)

private def gap39Cap : ℚ := cornerBlendUpper qHi (4095/4096:ℚ) (1:ℚ) pw388.cert.values.hi

private theorem gap39 : MomentBlendGap criticalQ ((4095/4096:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentBlendGap_rational_separated pw388 (B:=(4095/4096:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111111111111111111111110 : CornerCheck form profiles criticalQ box_111111111111111111111110 :=
  cornerCheck_sharp box_111111111111111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt80 pt83 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw146,pw191,pw146,pw146] (by decide +kernel) (gx:=gap34Cap) (gy:=gap39Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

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

def weights : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (53/800:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(9221053/100000000:ℚ), (4347231/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4409731/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4347231/10000000:ℚ), (47931637/100000000:ℚ)], ![(13171053/160000000:ℚ), (6912231/16000000:ℚ), (77706637/160000000:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)]]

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

end HlawkaHalfThinBandBox001000Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (6/25:ℚ), (6/25:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (1/4:ℚ), (1/4:ℚ), (1/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (73/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (119/400:ℚ), (81/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (47/200:ℚ), (47/200:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (49/200:ℚ), (49/200:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (69/400:ℚ), (3/100:ℚ)], ![(1/2:ℚ), (119/400:ℚ), (77/400:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(1076373/4000000:ℚ), (1343913/5000000:ℚ), (9242483/20000000:ℚ)], ![(1036373/4000000:ℚ), (1293913/5000000:ℚ), (9642483/20000000:ℚ)], ![(846373/4000000:ℚ), (1631413/5000000:ℚ), (9242483/20000000:ℚ)], ![(846373/4000000:ℚ), (1531413/5000000:ℚ), (9642483/20000000:ℚ)], ![(53/200:ℚ), (53/200:ℚ), (47/100:ℚ)], ![(51/200:ℚ), (51/200:ℚ), (49/100:ℚ)], ![(81/400:ℚ), (131/400:ℚ), (47/100:ℚ)], ![(81/400:ℚ), (123/400:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(49/100:ℚ), (167/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (53/800:ℚ), (1/50:ℚ)], ![(49/100:ℚ), (339/800:ℚ), (29/400:ℚ), (11/800:ℚ)], ![(79/160:ℚ), (339/800:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (163/400:ℚ), (29/400:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (167/400:ℚ), (29/400:ℚ), (1/100:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (9/160:ℚ), (1/50:ℚ)], ![(1/2:ℚ), (339/800:ℚ), (53/800:ℚ), (1/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(9221053/100000000:ℚ), (4347231/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4409731/10000000:ℚ), (47306637/100000000:ℚ)], ![(8596053/100000000:ℚ), (4347231/10000000:ℚ), (47931637/100000000:ℚ)], ![(13171053/160000000:ℚ), (6912231/16000000:ℚ), (77706637/160000000:ℚ)], ![(37/400:ℚ), (171/400:ℚ), (12/25:ℚ)], ![(33/400:ℚ), (171/400:ℚ), (49/100:ℚ)], ![(61/800:ℚ), (71/160:ℚ), (12/25:ℚ)], ![(61/800:ℚ), (347/800:ℚ), (49/100:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 0 HlawkaHalfThinBandBox010Chart0.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox010Chart0.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 2 HlawkaHalfThinBandBox001000Chart2.center x y,?_⟩
    intro j
    have H := HlawkaHalfThinBandBox001000Chart2.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

