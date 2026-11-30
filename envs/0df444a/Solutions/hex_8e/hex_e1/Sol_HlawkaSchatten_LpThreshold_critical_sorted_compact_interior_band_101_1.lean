-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_101_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:42.896691+00:00
-- url     : https://prove2.me/submissions/14b43e3d-e1e8-4b44-a604-df34afd54ec7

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

namespace HlawkaCompactBox101Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(3369549/4194304:ℚ), (779177/4194304:ℚ), (-30147/524288:ℚ)]

private def form : CornerChart := cornerChartOf 1 center

private def profiles : List CornerProfile := [
  cornerProfileOf 1 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)],
  cornerProfileOf 1 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)],
  cornerProfileOf 1 ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)],
  cornerProfileOf 1 ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)] ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)] ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)],
  cornerProfileOf 1 ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)] ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]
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

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (461277/2097152:ℚ) (907028034039,907028034056) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (3733027/2097152:ℚ) (24941587716949,24941587717106) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (46579/1048576:ℚ) (71859014391,71859014396) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (477709/1048576:ℚ) (2876311828177,2876311828204) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1619443/1048576:ℚ) (19915290258090,19915290258186) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (1020353/8388608:ℚ) (354695169600,354695169611) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (7368255/8388608:ℚ) (8141915419232,8141915419246) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (9408961/8388608:ℚ) (11995357146589,11995357146606) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (1197387/8388608:ℚ) (457072356199,457072356211) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (2996917/8388608:ℚ) (1956580381278,1956580381302) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (5391691/8388608:ℚ) (4962983406206,4962983406232) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (7191221/8388608:ℚ) (7834047379991,7834047380007) (by decide +kernel)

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

private def box_00100 : RayRectangle := box_0010.half true false

private def pw17 := cornerPower qLo qHi (740751/4194304:ℚ) (640534901078,640534901093) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (2404977/4194304:ℚ) (4141464366115,4141464366143) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (5983631/4194304:ℚ) (17561737381881,17561737381951) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw17,pw18,pw19,pw17]⟩

private def pw20 := cornerPower qLo qHi (1570019/16777216:ℚ) (234081355792,234081355801) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (6818589/16777216:ℚ) (2400155790620,2400155790646) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (18347235/16777216:ℚ) (11523302069552,11523302069566) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw22,pw21]⟩

private def pw23 := cornerPower qLo qHi (3787759/16777216:ℚ) (945320789720,945320789738) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8795153/16777216:ℚ) (3592983888306,3592983888334) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16370671/16777216:ℚ) (9618663601742,9618663601748) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (4600849/16777216:ℚ) (1286584258080,1286584258101) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw23,pw24,pw25,pw26]⟩

private def pw27 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw28.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_leaf box_00100 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw29 := cornerPower qLo qHi (647593/2097152:ℚ) (1552921962849,1552921962872) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (1449559/2097152:ℚ) (5569054977948,5569054977973) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (2744745/2097152:ℚ) (15319263482630,15319263482677) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw29,pw30,pw31,pw29]⟩

private def pw32 := cornerPower qLo qHi (6005499/16777216:ℚ) (1962619085932,1962619085957) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (10771717/16777216:ℚ) (4954476843316,4954476843343) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (14394107/16777216:ℚ) (7844120413912,7844120413928) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (2383109/16777216:ℚ) (453548610451,453548610464) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw32,pw33,pw34,pw35]⟩

private def gap3Cap : ℚ := pw27.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_leaf box_00101 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def pw36 := cornerPower qLo qHi (2306257/8388608:ℚ) (1291758250763,1291758250784) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (3985199/8388608:ℚ) (3073809152541,3073809152569) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (4403409/8388608:ℚ) (3600539750221,3600539750248) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (6082351/8388608:ℚ) (6007724898126,6007724898150) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw36,pw37,pw38,pw39]⟩

private def gap4Cap : ℚ := pw15.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt6 pt3 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw40 := cornerPower qLo qHi (8400273/33554432:ℚ) (1113561008472,1113561008491) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (16765551/33554432:ℚ) (3329660728096,3329660728123) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (25177489/33554432:ℚ) (6343015563347,6343015563369) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw40,pw41,pw42,pw41]⟩

private def pw43 := cornerPower qLo qHi (12835753/33554432:ℚ) (2180468982642,2180468982667) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (20718679/33554432:ℚ) (4657234882993,4657234883020) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (21224361/33554432:ℚ) (4838678420694,4838678420721) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (12330071/33554432:ℚ) (2045894176142,2045894176167) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw43,pw44,pw45,pw46]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt8 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def pw47 := cornerPower qLo qHi (10618013/33554432:ℚ) (1614298027204,1614298027227) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (18742115/33554432:ℚ) (3972952611630,3972952611658) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (23200925/33554432:ℚ) (5572092683216,5572092683241) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (14547811/33554432:ℚ) (2659097782533,2659097782560) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (715173/2097152:ℚ) (1817505460201,1817505460224) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (1119835/2097152:ℚ) (3699439767438,3699439767466) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (977317/2097152:ℚ) (2981502804512,2981502804539) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (1381979/2097152:ℚ) (5163190807093,5163190807119) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw7,pw27,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap5Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt12 pt9 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half true true

private def pw57 := cornerPower qLo qHi (3415127/8388608:ℚ) (2406667062861,2406667062887) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (4973481/8388608:ℚ) (4366835735240,4366835735267) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw57,pw58,pw57,pw58]⟩

private def gap6Cap : ℚ := pw55.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111 : CornerCheck form profiles criticalQ box_0011111 :=
  cornerCheck_leaf box_0011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt11 pt13 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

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

private def pw59 := cornerPower qLo qHi (97799/4194304:ℚ) (25871720370,25871720374) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (8486407/4194304:ℚ) (30556238152509,30556238152742) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw59,pw59,pw59,pw60]⟩

private def pw61 := cornerPower qLo qHi (1011071/4194304:ℚ) (1048784215972,1048784215991) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (1086081/4194304:ℚ) (1174755990500,1174755990520) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (7377537/4194304:ℚ) (24474533211846,24474533211997) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw61,pw62,pw62,pw63]⟩

private def gap7Cap : ℚ := pw3.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_leaf box_010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def pw64 := cornerPower qLo qHi (3219529/16777216:ℚ) (730628670451,730628670467) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (5169079/16777216:ℚ) (1547383681113,1547383681136) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (21946295/16777216:ℚ) (15306366677412,15306366677459) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw64,pw65,pw64,pw66]⟩

private def pw67 := cornerPower qLo qHi (5437269/16777216:ℚ) (1676547698405,1676547698428) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (7145643/16777216:ℚ) (2585165486094,2585165486121) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (1242965/16777216:ℚ) (161651115174,161651115182) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (19728555/16777216:ℚ) (12928327342819,12928327342844) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw67,pw68,pw69,pw70]⟩

private def gap8Cap : ℚ := pw15.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt9 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def pw71 := cornerPower qLo qHi (10049783/33554432:ℚ) (1479532130000,1479532130022) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (15116041/33554432:ℚ) (2825587334903,2825587334930) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (31893257/33554432:ℚ) (9226775666502,9226775666510) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw71,pw72,pw71,pw73]⟩

private def pw74 := cornerPower qLo qHi (12267523/33554432:ℚ) (2029469201297,2029469201322) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (17092605/33554432:ℚ) (3433195174189,3433195174217) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (8073219/33554432:ℚ) (1045631590297,1045631590316) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (29675517/33554432:ℚ) (8230755829176,8230755829189) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw74,pw75,pw76,pw77]⟩

private def gap9Cap : ℚ := pw27.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw27 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt13 pt19 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half true true

private def pw78 := cornerPower qLo qHi (14485263/33554432:ℚ) (2641000128795,2641000128822) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (19069169/33554432:ℚ) (4083395789217,4083395789245) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (6096655/33554432:ℚ) (670014826533,670014826548) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (27457777/33554432:ℚ) (7277367459382,7277367459400) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw78,pw79,pw80,pw81]⟩

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_leaf box_0110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt14 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw82 := cornerPower qLo qHi (7655009/16777216:ℚ) (2883272482549,2883272482577) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (9122207/16777216:ℚ) (3807038474779,3807038474807) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (733599/16777216:ℚ) (70084507264,70084507269) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (17510815/16777216:ℚ) (10701849721934,10701849721942) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw82,pw83,pw84,pw85]⟩

private def gap10Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw28.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt21 pt18 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw86 := cornerPower qLo qHi (2119941/4194304:ℚ) (3390926261558,3390926261586) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2074363/4194304:ℚ) (3276105343023,3276105343051) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (6268667/4194304:ℚ) (18906023754558,18906023754642) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw86,pw87,pw87,pw88]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt22 pt16 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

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

private def pw89 := cornerPower qLo qHi (1849621/4194304:ℚ) (2731640481048,2731640481075) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (3393259/4194304:ℚ) (7146863098045,7146863098064) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (4995349/4194304:ℚ) (13191921374839,13191921374866) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw89,pw90,pw91,pw89]⟩

private def pw92 := cornerPower qLo qHi (8223239/16777216:ℚ) (3229784859570,3229784859597) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (12748281/16777216:ℚ) (6470893726577,6470893726599) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (12417543/16777216:ℚ) (6206837945387,6206837945410) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (165369/16777216:ℚ) (6609124715,6609124719) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw92,pw93,pw94,pw95]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt24 pt8 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw96 := cornerPower qLo qHi (300507/524288:ℚ) (4138950900353,4138950900380) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (485925/524288:ℚ) (8865335358528,8865335358538) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (562651/524288:ℚ) (11184317729054,11184317729066) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw96,pw97,pw98,pw96]⟩

private def pw99 := cornerPower qLo qHi (10440979/16777216:ℚ) (4715541011250,4715541011276) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (14724845/16777216:ℚ) (8131702847792,8131702847806) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (2052371/16777216:ℚ) (357914039862,357914039873) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw99,pw100,pw99,pw101]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt26 pt25 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def box_1001000 : RayRectangle := box_100100.half true false

private def pw102 := cornerPower qLo qHi (7114369/16777216:ℚ) (2567255599810,2567255599836) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (11759999/16777216:ℚ) (5694037171768,5694037171792) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (13405825/16777216:ℚ) (7007819197466,7007819197486) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (1274239/16777216:ℚ) (168144865404,168144865412) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw102,pw103,pw104,pw105]⟩

private def pw106 := cornerPower qLo qHi (15053493/33554432:ℚ) (2807078594243,2807078594270) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (22695243/33554432:ℚ) (5380832915242,5380832915268) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (19247797/33554432:ℚ) (4144187581563,4144187581591) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (10112331/33554432:ℚ) (1494153541725,1494153541747) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw106,pw107,pw108,pw109]⟩

private def gap12Cap : ℚ := pw55.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt28 pt11 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half true true

private def pw110 := cornerPower qLo qHi (17271233/33554432:ℚ) (3490235539703,3490235539731) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (24671807/33554432:ℚ) (6142284804434,6142284804457) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (7894591/33554432:ℚ) (1009200504273,1009200504292) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw110,pw111,pw110,pw112]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt25 pt29 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 true check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw113 := cornerPower qLo qHi (26496261/67108864:ℚ) (2292538265302,2292538265328) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (40612603/67108864:ℚ) (4511172840068,4511172840096) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (34884869/67108864:ℚ) (3545229314554,3545229314582) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (32223995/67108864:ℚ) (3126296364840,3126296364868) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw27,pw7,![pw113,pw114,pw115,pw116]⟩

private def pw117 := cornerPower qLo qHi (30931741/67108864:ℚ) (2929931123565,2929931123592) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (44565731/67108864:ℚ) (5226695326249,5226695326275) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (27788515/67108864:ℚ) (2472263744367,2472263744394) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw117,pw118,pw117,pw119]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def pw120 := cornerPower qLo qHi (28714001/67108864:ℚ) (2604031517584,2604031517611) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (42589167/67108864:ℚ) (4864076874860,4864076874887) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (32908305/67108864:ℚ) (3232173930442,3232173930469) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (30006255/67108864:ℚ) (2792207462056,2792207462083) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw120,pw121,pw122,pw123]⟩

private def pw124 := cornerPower qLo qHi (7384689/16777216:ℚ) (2723572134784,2723572134811) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (10441103/16777216:ℚ) (4715629774355,4715629774382) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (6336113/16777216:ℚ) (2136604515664,2136604515689) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (9392527/16777216:ℚ) (3987388932612,3987388932640) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw7,pw55,![pw124,pw125,pw126,pw127]⟩

private def pw128 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def gap14Cap : ℚ := pw128.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_leaf box_100101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt33 pt14 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_100101011 : RayRectangle := box_10010101.half true true

private def pw129 := cornerPower qLo qHi (1984781/4194304:ℚ) (3054715001744,3054715001772) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (2733811/4194304:ℚ) (5074217436241,5074217436267) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (1460493/4194304:ℚ) (1878593898001,1878593898025) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2209523/4194304:ℚ) (3620825993511,3620825993539) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw7,pw27,![pw129,pw130,pw131,pw132]⟩

private def pw133 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw133.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_leaf box_100101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw134 := cornerPower qLo qHi (35367221/67108864:ℚ) (3623237429171,3623237429198) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (48518859/67108864:ℚ) (5980361392909,5980361392933) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (26978613/67108864:ℚ) (2359037336409,2359037336435) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (23353035/67108864:ℚ) (1876701703112,1876701703136) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw27,pw15,![pw134,pw135,pw136,pw137]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt30 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw138 := cornerPower qLo qHi (62688237/134217728:ℚ) (2992082973725,2992082973752) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (88306707/134217728:ℚ) (5150248119471,5150248119497) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (54299629/134217728:ℚ) (2382808277002,2382808277028) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (63140883/134217728:ℚ) (3026397701411,3026397701438) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw55,pw27,![pw138,pw139,pw140,pw141]⟩

private def pw142 := cornerPower qLo qHi (71559197/134217728:ℚ) (3690424544104,3690424544132) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (96212963/134217728:ℚ) (5899999793310,5899999793334) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (46393373/134217728:ℚ) (1856826453802,1856826453826) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (54269923/134217728:ℚ) (2380742488272,2380742488298) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw142,pw143,pw144,pw145]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw133.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw133 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def box_1001011110 : RayRectangle := box_100101111.half true false

private def pw146 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (67123717/134217728:ℚ) (3334502725395,3334502725423) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (92259835/134217728:ℚ) (5520425177630,5520425177655) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (50346501/134217728:ℚ) (2113774400588,2113774400614) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (58705403/134217728:ℚ) (2696432478781,2696432478808) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw55,pw146,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (8493559/16777216:ℚ) (3399673718708,3399673718736) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (11429385/16777216:ℚ) (5442412464183,5442412464208) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (5347831/16777216:ℚ) (1633048935390,1633048935413) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (8283657/16777216:ℚ) (3267476699595,3267476699623) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw7,pw146,![pw151,pw152,pw153,pw154]⟩

private def gap17Cap : ℚ := pw128.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_uniform pw128 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (3/16:ℚ) pw56.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001011110 : CornerCheck form profiles criticalQ box_1001011110 :=
  cornerCheck_leaf box_1001011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt39 pt35 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1001011111 : RayRectangle := box_100101111.half true true

private def box_10010111110 : RayRectangle := box_1001011111.half false false

private def pw155 := cornerPower qLo qHi (135072189/268435456:ℚ) (3367030027431,3367030027459) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (183694915/268435456:ℚ) (5481367598259,5481367598284) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (93129149/268435456:ℚ) (1867698472073,1867698472097) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (124974659/268435456:ℚ) (2976898657000,2976898657027) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw128,pw146,![pw155,pw156,pw157,pw158]⟩

private def pw159 := cornerPower qLo qHi (143943149/268435456:ℚ) (3724188679109,3724188679137) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (191601171/268435456:ℚ) (5859969639158,5859969639182) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (85222893/268435456:ℚ) (1622703489534,1622703489557) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (116103699/268435456:ℚ) (2649009045299,2649009045326) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw128,pw15,![pw159,pw160,pw161,pw162]⟩

private def pw163 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw164 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw164.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw164 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw165 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def gap20Cap : ℚ := cornerSeparatedError qHi (3/16:ℚ) (1/4:ℚ) pw165.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw165 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111110 : CornerCheck form profiles criticalQ box_10010111110 :=
  cornerCheck_leaf box_10010111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt38 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_10010111111 : RayRectangle := box_1001011111.half false true

private def pw166 := cornerPower qLo qHi (4523997/8388608:ℚ) (3758066170844,3758066170872) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (5961763/8388608:ℚ) (5820040154149,5820040154173) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2426845/8388608:ℚ) (1400436235146,1400436235167) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (3864611/8388608:ℚ) (2927701532498,2927701532526) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw166,pw167,pw168,pw169]⟩

private def gap21Cap : ℚ := pw163.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_uniform pw163 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010111111 : CornerCheck form profiles criticalQ box_10010111111 :=
  cornerCheck_leaf box_10010111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1001011111 : CornerCheck form profiles criticalQ box_1001011111 :=
  cornerCheck_split box_1001011111 false check_10010111110 check_10010111111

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

private def pw170 := cornerPower qLo qHi (21706713/33554432:ℚ) (5014124425029,5014124425055) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (28624935/33554432:ℚ) (7773722912203,7773722912219) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (13318105/33554432:ℚ) (2311759916852,2311759916878) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (3459111/33554432:ℚ) (272886565554,272886565564) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw170,pw171,pw172,pw173]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt30 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def box_10011100 : RayRectangle := box_1001110.half true false

private def pw174 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (19488973/33554432:ℚ) (4226790884654,4226790884682) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (26648371/33554432:ℚ) (6940298988912,6940298988932) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (15294669/33554432:ℚ) (2878692311675,2878692311702) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (5676851/33554432:ℚ) (598378165772,598378165786) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw15,pw174,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (39802701/67108864:ℚ) (4369419761907,4369419761934) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (52471987/67108864:ℚ) (6770846831403,6770846831424) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (23025485/67108864:ℚ) (1835152783662,1835152783685) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (18917555/67108864:ℚ) (1344019387540,1344019387561) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw27,pw174,![pw179,pw180,pw181,pw182]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw28.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011100 : CornerCheck form profiles criticalQ box_10011100 :=
  cornerCheck_leaf box_10011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt45 pt36 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_10011101 : RayRectangle := box_1001110.half true true

private def pw183 := cornerPower qLo qHi (44238181/67108864:ℚ) (5165939603558,5165939603584) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (56425115/67108864:ℚ) (7596972257998,7596972258015) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (19072357/67108864:ℚ) (1361492613834,1361492613855) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (14482075/67108864:ℚ) (880026311397,880026311414) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw187.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw187 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10011101 : CornerCheck form profiles criticalQ box_10011101 :=
  cornerCheck_leaf box_10011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_split box_1001110 true check_10011100 check_10011101

private def box_1001111 : RayRectangle := box_100111.half false true

private def box_10011110 : RayRectangle := box_1001111.half true false

private def box_100111100 : RayRectangle := box_10011110.half false false

private def box_1001111000 : RayRectangle := box_100111100.half true false

private def pw188 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (37584961/67108864:ℚ) (3989887721350,3989887721378) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (50495423/67108864:ℚ) (6371078469193,6371078469215) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (25002049/67108864:ℚ) (2091034930370,2091034930395) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (21135295/67108864:ℚ) (1602178399797,1602178399820) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw27,pw188,![pw189,pw190,pw191,pw192]⟩

private def pw193 := cornerPower qLo qHi (75994677/134217728:ℚ) (4059494233380,4059494233408) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (100166091/134217728:ℚ) (6288809676625,6288809676648) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (42440245/134217728:ℚ) (1612382329293,1612382329316) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (49834443/134217728:ℚ) (2079801563002,2079801563027) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw55,pw188,![pw193,pw194,pw195,pw196]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw28.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111000 : CornerCheck form profiles criticalQ box_1001111000 :=
  cornerCheck_leaf box_1001111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt48 pt38 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1001111001 : RayRectangle := box_100111100.half true true

private def pw197 := cornerPower qLo qHi (80430157/134217728:ℚ) (4441387415034,4441387415062) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (104119219/134217728:ℚ) (6686701714531,6686701714552) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (38487117/134217728:ℚ) (1380913756973,1380913756994) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (45398963/134217728:ℚ) (1794141915254,1794141915278) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw55,pw174,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap25Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw201.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw201 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111001 : CornerCheck form profiles criticalQ box_1001111001 :=
  cornerCheck_leaf box_1001111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt46 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_100111100 : CornerCheck form profiles criticalQ box_100111100 :=
  cornerCheck_split box_100111100 true check_1001111000 check_1001111001

private def box_100111101 : RayRectangle := box_10011110.half false true

private def box_1001111010 : RayRectangle := box_100111101.half true false

private def box_10011110100 : RayRectangle := box_1001111010.half false false

private def pw202 := cornerPower qLo qHi (152814109/268435456:ℚ) (4094463854247,4094463854274) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (199507427/268435456:ℚ) (6247823432796,6247823432819) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (77316637/268435456:ℚ) (1390662352529,1390662352551) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (107232739/268435456:ℚ) (2335461239873,2335461239899) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw128,pw188,![pw202,pw203,pw204,pw205]⟩

private theorem check_10011110100 : CornerCheck form profiles criticalQ box_10011110100 :=
  cornerCheck_leaf box_10011110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt49 pt42 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_10011110101 : RayRectangle := box_1001111010.half false true

private def box_100111101010 : RayRectangle := box_10011110101.half false false

private def pw206 := cornerPower qLo qHi (288711053/536870912:ℚ) (3741113272216,3741113272244) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (382377587/536870912:ℚ) (5839992301761,5839992301786) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (162881933/536870912:ℚ) (1510060138698,1510060138720) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (239771251/536870912:ℚ) (2787069475593,2787069475619) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw163,pw15,![pw206,pw207,pw208,pw209]⟩

private def pw210 := cornerPower qLo qHi (306452973/536870912:ℚ) (4111990146796,4111990146824) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (398190099/536870912:ℚ) (6227367422925,6227367422948) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (147069421/536870912:ℚ) (1284400048868,1284400048889) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (222029331/536870912:ℚ) (2467351558995,2467351559021) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw163,pw188,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw215 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (-1/32:ℚ) (-1/64:ℚ) pw215.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw215 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101010 : CornerCheck form profiles criticalQ box_100111101010 :=
  cornerCheck_leaf box_100111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt51 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_100111101011 : RayRectangle := box_10011110101.half false true

private def pw216 := cornerPower qLo qHi (9602429/16777216:ℚ) (4129544052847,4129544052875) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (12417667/16777216:ℚ) (6206936182746,6206936182769) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (4359549/16777216:ℚ) (1181287994946,1181287994966) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (7174787/16777216:ℚ) (2601896900493,2601896900520) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw7,pw188,![pw216,pw217,pw218,pw219]⟩

private def gap27Cap : ℚ := pw214.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_uniform pw214 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101011 : CornerCheck form profiles criticalQ box_100111101011 :=
  cornerCheck_leaf box_100111101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt53 pt43 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_10011110101 : CornerCheck form profiles criticalQ box_10011110101 :=
  cornerCheck_split box_10011110101 false check_100111101010 check_100111101011

private theorem check_1001111010 : CornerCheck form profiles criticalQ box_1001111010 :=
  cornerCheck_split box_1001111010 false check_10011110100 check_10011110101

private def box_1001111011 : RayRectangle := box_100111101.half true true

private def box_10011110110 : RayRectangle := box_1001111011.half false false

private def box_100111101100 : RayRectangle := box_10011110110.half true false

private def pw220 := cornerPower qLo qHi (11/32:ℚ) (1840611287094,1840611287117) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (78212417/134217728:ℚ) (4248857112649,4248857112676) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (102142655/134217728:ℚ) (6486629661424,6486629661446) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (40463681/134217728:ℚ) (1494994184981,1494994185003) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (47616703/134217728:ℚ) (1935025695795,1935025695819) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw55,pw220,![pw221,pw222,pw223,pw224]⟩

private def pw225 := cornerPower qLo qHi (157249589/268435456:ℚ) (4284418533281,4284418533308) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (203460555/268435456:ℚ) (6445171265191,6445171265214) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (73363509/268435456:ℚ) (1279663755926,1279663755947) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (102797259/268435456:ℚ) (2184213851220,2184213851245) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw128,pw220,![pw225,pw226,pw227,pw228]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (11/32:ℚ) pw201.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((11/32:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw201 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101100 : CornerCheck form profiles criticalQ box_100111101100 :=
  cornerCheck_leaf box_100111101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt55 pt51 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_100111101101 : RayRectangle := box_10011110110.half true true

private def pw229 := cornerPower qLo qHi (161685069/268435456:ℚ) (4477533728610,4477533728637) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (207413683/268435456:ℚ) (6644774950652,6644774950674) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (69410381/268435456:ℚ) (1172110452691,1172110452711) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (98361779/268435456:ℚ) (2036736971250,2036736971275) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw128,pw174,![pw229,pw230,pw231,pw232]⟩

private def pw233 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (11/32:ℚ) (3/8:ℚ) pw233.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((11/32:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw233 (B:=(11/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111101101 : CornerCheck form profiles criticalQ box_100111101101 :=
  cornerCheck_leaf box_100111101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt50 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_10011110110 : CornerCheck form profiles criticalQ box_10011110110 :=
  cornerCheck_split box_10011110110 true check_100111101100 check_100111101101

private def box_10011110111 : RayRectangle := box_1001111011.half false true

private def box_100111101110 : RayRectangle := box_10011110111.half false false

private def box_1001111011100 : RayRectangle := box_100111101110.half true false

private def pw234 := cornerPower qLo qHi (315323933/536870912:ℚ) (4302240235589,4302240235616) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (406096355/536870912:ℚ) (6424478878335,6424478878357) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (139163165/536870912:ℚ) (1176695921584,1176695921604) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (213158371/536870912:ℚ) (2312941162130,2312941162156) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw163,pw220,![pw234,pw235,pw236,pw237]⟩

private theorem check_1001111011100 : CornerCheck form profiles criticalQ box_1001111011100 :=
  cornerCheck_leaf box_1001111011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt56 pt53 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1001111011101 : RayRectangle := box_100111101110.half true true

private def pw238 := cornerPower qLo qHi (324194893/536870912:ℚ) (4495647406463,4495647406490) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (414002611/536870912:ℚ) (6623848087341,6623848087362) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (131256909/536870912:ℚ) (1072513662312,1072513662331) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (204287411/536870912:ℚ) (2162245132914,2162245132940) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw163,pw174,![pw238,pw239,pw240,pw241]⟩

private theorem check_1001111011101 : CornerCheck form profiles criticalQ box_1001111011101 :=
  cornerCheck_leaf box_1001111011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_100111101110 : CornerCheck form profiles criticalQ box_100111101110 :=
  cornerCheck_split box_100111101110 true check_1001111011100 check_1001111011101

private def box_100111101111 : RayRectangle := box_10011110111.half false true

private def box_1001111011110 : RayRectangle := box_100111101111.half true false

private def pw242 := cornerPower qLo qHi (19759293/33554432:ℚ) (4320089226284,4320089226312) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (25329475/33554432:ℚ) (6403811059871,6403811059893) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8224957/33554432:ℚ) (1076951468440,1076951468460) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (13795139/33554432:ℚ) (2444368821121,2444368821148) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw7,pw220,![pw242,pw243,pw244,pw245]⟩

private theorem check_1001111011110 : CornerCheck form profiles criticalQ box_1001111011110 :=
  cornerCheck_leaf box_1001111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt58 pt54 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_1001111011111 : RayRectangle := box_100111101111.half true true

private def pw246 := cornerPower qLo qHi (158701/262144:ℚ) (4513788060281,4513788060308) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (201747/262144:ℚ) (6602945596593,6602945596615) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (60397/262144:ℚ) (976219520075,976219520093) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (103443/262144:ℚ) (2290501720558,2290501720584) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw7,pw174,![pw246,pw247,pw248,pw249]⟩

private theorem check_1001111011111 : CornerCheck form profiles criticalQ box_1001111011111 :=
  cornerCheck_leaf box_1001111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt59 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_100111101111 : CornerCheck form profiles criticalQ box_100111101111 :=
  cornerCheck_split box_100111101111 true check_1001111011110 check_1001111011111

private theorem check_10011110111 : CornerCheck form profiles criticalQ box_10011110111 :=
  cornerCheck_split box_10011110111 false check_100111101110 check_100111101111

private theorem check_1001111011 : CornerCheck form profiles criticalQ box_1001111011 :=
  cornerCheck_split box_1001111011 false check_10011110110 check_10011110111

private theorem check_100111101 : CornerCheck form profiles criticalQ box_100111101 :=
  cornerCheck_split box_100111101 true check_1001111010 check_1001111011

private theorem check_10011110 : CornerCheck form profiles criticalQ box_10011110 :=
  cornerCheck_split box_10011110 false check_100111100 check_100111101

private def box_10011111 : RayRectangle := box_1001111.half true true

private def box_100111110 : RayRectangle := box_10011111.half false false

private def box_1001111100 : RayRectangle := box_100111110.half true false

private def pw250 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (42020441/67108864:ℚ) (4761530422402,4761530422429) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (54448551/67108864:ℚ) (7179523331263,7179523331282) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (21048921/67108864:ℚ) (1591813028338,1591813028361) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (16699815/67108864:ℚ) (1102997459202,1102997459222) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw27,pw250,![pw251,pw252,pw253,pw254]⟩

private def pw255 := cornerPower qLo qHi (84865637/134217728:ℚ) (4835805482715,4835805482742) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (108072347/134217728:ℚ) (7093531118952,7093531118971) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (34533989/134217728:ℚ) (1162959355361,1162959355381) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (40963483/134217728:ℚ) (1524367609390,1524367609412) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw55,pw250,![pw255,pw256,pw257,pw258]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw187.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw187 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111100 : CornerCheck form profiles criticalQ box_1001111100 :=
  cornerCheck_leaf box_1001111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt62 pt50 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1001111101 : RayRectangle := box_100111110.half true true

private def pw259 := cornerPower qLo qHi (89301117/134217728:ℚ) (5242472291088,5242472291114) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (112025475/134217728:ℚ) (7509160682632,7509160682649) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (30580861/134217728:ℚ) (959142669584,959142669602) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (36528003/134217728:ℚ) (1271172907860,1271172907880) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw259,pw260,pw261,pw262]⟩

private def pw263 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw263.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw263 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1001111101 : CornerCheck form profiles criticalQ box_1001111101 :=
  cornerCheck_leaf box_1001111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt47 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_100111110 : CornerCheck form profiles criticalQ box_100111110 :=
  cornerCheck_split box_100111110 true check_1001111100 check_1001111101

private def box_100111111 : RayRectangle := box_10011111.half false true

private def box_1001111110 : RayRectangle := box_100111111.half false false

private def box_10011111100 : RayRectangle := box_1001111110.half true false

private def box_100111111000 : RayRectangle := box_10011111100.half true false

private def pw264 := cornerPower qLo qHi (13/32:ℚ) (2398568731244,2398568731270) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (82647897/134217728:ℚ) (4637048589077,4637048589103) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (106095783/134217728:ℚ) (6889007990992,6889007991012) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (36510553/134217728:ℚ) (1270210559230,1270210559251) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (43181223/134217728:ℚ) (1657228074824,1657228074847) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw55,pw264,![pw265,pw266,pw267,pw268]⟩

private def pw269 := cornerPower qLo qHi (166120549/268435456:ℚ) (4673773156112,4673773156139) (by decide +kernel)

private def pw270 := cornerPower qLo qHi (211366811/268435456:ℚ) (6846616542744,6846616542764) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (65457253/268435456:ℚ) (1068082622943,1068082622962) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (93926299/268435456:ℚ) (1893100290082,1893100290106) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw128,pw264,![pw269,pw270,pw271,pw272]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (13/32:ℚ) pw187.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((13/32:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw187 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111111000 : CornerCheck form profiles criticalQ box_100111111000 :=
  cornerCheck_leaf box_100111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt65 pt57 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_100111111001 : RayRectangle := box_10011111100.half true true

private def pw273 := cornerPower qLo qHi (170556029/268435456:ℚ) (4873101913875,4873101913901) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (215319939/268435456:ℚ) (7050678572686,7050678572705) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (61504125/268435456:ℚ) (967667191772,967667191790) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (89490819/268435456:ℚ) (1753378096278,1753378096301) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw128,pw250,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (13/32:ℚ) (7/16:ℚ) pw277.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((13/32:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw277 (B:=(13/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_100111111001 : CornerCheck form profiles criticalQ box_100111111001 :=
  cornerCheck_leaf box_100111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt63 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_10011111100 : CornerCheck form profiles criticalQ box_10011111100 :=
  cornerCheck_split box_10011111100 true check_100111111000 check_100111111001

private def box_10011111101 : RayRectangle := box_1001111110.half true true

private def pw278 := cornerPower qLo qHi (179426989/268435456:ℚ) (5280894206084,5280894206110) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (223226195/268435456:ℚ) (7465396332798,7465396332816) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (53597869/268435456:ℚ) (778061371155,778061371171) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (80619859/268435456:ℚ) (1486000673551,1486000673573) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw128,pw3,![pw278,pw279,pw280,pw281]⟩

private theorem check_10011111101 : CornerCheck form profiles criticalQ box_10011111101 :=
  cornerCheck_leaf box_10011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt67 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1001111110 : CornerCheck form profiles criticalQ box_1001111110 :=
  cornerCheck_split box_1001111110 true check_10011111100 check_10011111101

private def box_1001111111 : RayRectangle := box_100111111.half false true

private def box_10011111110 : RayRectangle := box_1001111111.half true false

private def box_100111111100 : RayRectangle := box_10011111110.half false false

private def box_1001111111000 : RayRectangle := box_100111111100.half true false

private def pw282 := cornerPower qLo qHi (333065853/536870912:ℚ) (4692175507719,4692175507745) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (421908867/536870912:ℚ) (6825457052398,6825457052418) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (123350653/536870912:ℚ) (971939884170,971939884189) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (195416451/536870912:ℚ) (2015329610963,2015329610988) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw163,pw264,![pw282,pw283,pw284,pw285]⟩

private theorem check_1001111111000 : CornerCheck form profiles criticalQ box_1001111111000 :=
  cornerCheck_leaf box_1001111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt66 pt59 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1001111111001 : RayRectangle := box_100111111100.half true true

private def pw286 := cornerPower qLo qHi (341936813/536870912:ℚ) (4891789761379,4891789761405) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (429815123/536870912:ℚ) (7029288255917,7029288255937) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (115444397/536870912:ℚ) (875068926633,875068926650) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (186545491/536870912:ℚ) (1872264933011,1872264933035) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw163,pw250,![pw286,pw287,pw288,pw289]⟩

private theorem check_1001111111001 : CornerCheck form profiles criticalQ box_1001111111001 :=
  cornerCheck_leaf box_1001111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt67 pt69 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_100111111100 : CornerCheck form profiles criticalQ box_100111111100 :=
  cornerCheck_split box_100111111100 true check_1001111111000 check_1001111111001

private def box_100111111101 : RayRectangle := box_10011111110.half false true

private def box_1001111111010 : RayRectangle := box_100111111101.half true false

private def pw290 := cornerPower qLo qHi (20868163/33554432:ℚ) (4710604534735,4710604534761) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (26317757/33554432:ℚ) (6804321744009,6804321744030) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (7236675/33554432:ℚ) (879186130599,879186130617) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (12686269/33554432:ℚ) (2140358486018,2140358486043) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw7,pw264,![pw290,pw291,pw292,pw293]⟩

private theorem check_1001111111010 : CornerCheck form profiles criticalQ box_1001111111010 :=
  cornerCheck_leaf box_1001111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt59 pt69 pt61 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1001111111011 : RayRectangle := box_100111111101.half true true

private def pw294 := cornerPower qLo qHi (10711299/16777216:ℚ) (4910503994856,4910503994883) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (13405949/16777216:ℚ) (7007921935487,7007921935506) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (3371267/16777216:ℚ) (785954203582,785954203598) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (6065917/16777216:ℚ) (1994005848331,1994005848355) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw7,pw250,![pw294,pw295,pw296,pw297]⟩

private theorem check_1001111111011 : CornerCheck form profiles criticalQ box_1001111111011 :=
  cornerCheck_leaf box_1001111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt70 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_100111111101 : CornerCheck form profiles criticalQ box_100111111101 :=
  cornerCheck_split box_100111111101 true check_1001111111010 check_1001111111011

private theorem check_10011111110 : CornerCheck form profiles criticalQ box_10011111110 :=
  cornerCheck_split box_10011111110 false check_100111111100 check_100111111101

private def box_10011111111 : RayRectangle := box_1001111111.half true true

private def pw298 := cornerPower qLo qHi (5632867/8388608:ℚ) (5319419570798,5319419570824) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (6950045/8388608:ℚ) (7421726467292,7421726467310) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (1438563/8388608:ℚ) (611360686300,611360686314) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (2755741/8388608:ℚ) (1712961087967,1712961087990) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw298,pw299,pw300,pw301]⟩

private theorem check_10011111111 : CornerCheck form profiles criticalQ box_10011111111 :=
  cornerCheck_leaf box_10011111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt68 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1001111111 : CornerCheck form profiles criticalQ box_1001111111 :=
  cornerCheck_split box_1001111111 true check_10011111110 check_10011111111

private theorem check_100111111 : CornerCheck form profiles criticalQ box_100111111 :=
  cornerCheck_split box_100111111 false check_1001111110 check_1001111111

private theorem check_10011111 : CornerCheck form profiles criticalQ box_10011111 :=
  cornerCheck_split box_10011111 false check_100111110 check_100111111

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

private def box_10100 : RayRectangle := box_1010.half true false

private def pw302 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (2958491/4194304:ℚ) (5750903574493,5750903574517) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (4381541/4194304:ℚ) (10716721499444,10716721499452) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (4007067/4194304:ℚ) (9301756414253,9301756414261) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw0,pw302,![pw303,pw304,pw305,pw303]⟩

private def pw306 := cornerPower qLo qHi (12658719/16777216:ℚ) (6398988371477,6398988371499) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (16701409/16777216:ℚ) (9928478976737,9928478976740) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (8464415/16777216:ℚ) (3381203186949,3381203186976) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (4270111/16777216:ℚ) (1143108162185,1143108162204) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw3,pw302,![pw306,pw307,pw308,pw309]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10100 : CornerCheck form profiles criticalQ box_10100 :=
  cornerCheck_leaf box_10100 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt74 pt27 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_10101 : RayRectangle := box_1010.half true true

private def pw310 := cornerPower qLo qHi (1756463/2097152:ℚ) (7550440779351,7550440779368) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (2437841/2097152:ℚ) (12694560363269,12694560363292) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw310,pw311,pw310,pw310]⟩

private def pw312 := cornerPower qLo qHi (14876459/16777216:ℚ) (8264807470401,8264807470415) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (18677973/16777216:ℚ) (11854271239809,11854271239825) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (6487851/16777216:ℚ) (2218269523551,2218269523577) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw312,pw313,pw314,pw314]⟩

private def pw315 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw315.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw315 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10101 : CornerCheck form profiles criticalQ box_10101 :=
  cornerCheck_leaf box_10101 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt76 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw316 := cornerPower qLo qHi (26142193/33554432:ℚ) (6732518932116,6732518932137) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (32578063/33554432:ℚ) (9542747617524,9542747617530) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (9364977/33554432:ℚ) (1322955843670,1322955843691) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (976369/33554432:ℚ) (36752102344,36752102348) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw15,pw302,![pw316,pw317,pw318,pw319]⟩

private theorem check_101100 : CornerCheck form profiles criticalQ box_101100 :=
  cornerCheck_leaf box_101100 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt75 pt44 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw320 := cornerPower qLo qHi (30577673/33554432:ℚ) (8630857761768,8630857761780) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (36531191/33554432:ℚ) (11442138765049,11442138765063) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (5411849/33554432:ℚ) (554713868872,554713868886) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw320,pw321,pw322,pw322]⟩

private theorem check_101101 : CornerCheck form profiles criticalQ box_101101 :=
  cornerCheck_leaf box_101101 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw323 := cornerPower qLo qHi (53109141/67108864:ℚ) (6901619199748,6901619199768) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (64331371/67108864:ℚ) (9352004693780,9352004693787) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (11166101/67108864:ℚ) (582783229412,582783229426) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (5611115/67108864:ℚ) (195811063751,195811063759) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw27,pw302,![pw323,pw324,pw325,pw326]⟩

private theorem check_1011100 : CornerCheck form profiles criticalQ box_1011100 :=
  cornerCheck_leaf box_1011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt78 pt47 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap34Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half true false

private def box_101110100 : RayRectangle := box_10111010.half false false

private def pw327 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (48673661/67108864:ℚ) (6010631734021,6010631734045) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (60378243/67108864:ℚ) (8457677992923,8457677992935) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (15119229/67108864:ℚ) (942177302081,942177302099) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (10046595/67108864:ℚ) (492929438452,492929438465) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw27,pw327,![pw328,pw329,pw330,pw331]⟩

private def pw332 := cornerPower qLo qHi (98172077/134217728:ℚ) (6091543867020,6091543867043) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (119931731/134217728:ℚ) (8366305519210,8366305519223) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (22674605/134217728:ℚ) (597008847839,597008847853) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (27657043/134217728:ℚ) (817916870117,817916870134) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw55,pw327,![pw332,pw333,pw334,pw335]⟩

private def gap36Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap36 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap36Cap:ℝ) :=
  momentGapBound_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110100 : CornerCheck form profiles criticalQ box_101110100 :=
  cornerCheck_leaf box_101110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt81 pt64 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_101110101 : RayRectangle := box_10111010.half false true

private def box_1011101010 : RayRectangle := box_101110101.half false false

private def pw336 := cornerPower qLo qHi (197168909/268435456:ℚ) (6132149499579,6132149499602) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (239038707/268435456:ℚ) (8320756777645,8320756777658) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (37785357/268435456:ℚ) (447073078312,447073078325) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (62877939/268435456:ℚ) (1002148849433,1002148849452) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw128,pw327,![pw336,pw337,pw338,pw339]⟩

private theorem check_1011101010 : CornerCheck form profiles criticalQ box_1011101010 :=
  cornerCheck_leaf box_1011101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt82 pt68 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1011101011 : RayRectangle := box_101110101.half false true

private def pw340 := cornerPower qLo qHi (3093651/4194304:ℚ) (6172854611542,6172854611565) (by decide +kernel)

private def pw341 := cornerPower qLo qHi (3722093/4194304:ℚ) (8275299874320,8275299874334) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (472211/4194304:ℚ) (313780057339,313780057350) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (1100653/4194304:ℚ) (1199835636853,1199835636873) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw7,pw327,![pw340,pw341,pw342,pw343]⟩

private theorem check_1011101011 : CornerCheck form profiles criticalQ box_1011101011 :=
  cornerCheck_leaf box_1011101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt83 pt73 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_101110101 : CornerCheck form profiles criticalQ box_101110101 :=
  cornerCheck_split box_101110101 false check_1011101010 check_1011101011

private theorem check_10111010 : CornerCheck form profiles criticalQ box_10111010 :=
  cornerCheck_split box_10111010 false check_101110100 check_101110101

private def box_10111011 : RayRectangle := box_1011101.half true true

private def box_101110110 : RayRectangle := box_10111011.half false false

private def pw344 := cornerPower qLo qHi (107043037/134217728:ℚ) (6986748643235,6986748643255) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (127837987/134217728:ℚ) (9257167186833,9257167186841) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (14768349/134217728:ℚ) (302585709684,302585709694) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (18786083/134217728:ℚ) (443081680550,443081680563) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw55,pw302,![pw344,pw345,pw346,pw347]⟩

private def pw348 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap37Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw348.cert.values.hi

private theorem gap37 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap37Cap:ℝ) :=
  momentGapBound_rational_separated pw348 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101110110 : CornerCheck form profiles criticalQ box_101110110 :=
  cornerCheck_leaf box_101110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt80 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_101110111 : RayRectangle := box_10111011.half false true

private def pw349 := cornerPower qLo qHi (6741737/8388608:ℚ) (7072262639957,7072262639977) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (7938327/8388608:ℚ) (9162686916593,9162686916601) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (450281/8388608:ℚ) (96999764667,96999764673) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (1646871/8388608:ℚ) (757501433014,757501433031) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw7,pw302,![pw349,pw350,pw351,pw352]⟩

private theorem check_101110111 : CornerCheck form profiles criticalQ box_101110111 :=
  cornerCheck_leaf box_101110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_10111011 : CornerCheck form profiles criticalQ box_10111011 :=
  cornerCheck_split box_10111011 false check_101110110 check_101110111

private theorem check_1011101 : CornerCheck form profiles criticalQ box_1011101 :=
  cornerCheck_split box_1011101 true check_10111010 check_10111011

private theorem check_101110 : CornerCheck form profiles criticalQ box_101110 :=
  cornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw353 := cornerPower qLo qHi (61980101/67108864:ℚ) (8816070137858,8816070137868) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (72237627/67108864:ℚ) (11238097117472,11238097117484) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (3259845/67108864:ℚ) (82798087193,82798087199) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw353,pw354,pw355,pw355]⟩

private theorem check_1011110 : CornerCheck form profiles criticalQ box_1011110 :=
  cornerCheck_leaf box_1011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt79 pt80 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap35Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) hp (by decide +kernel)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def box_101111100 : RayRectangle := box_10111110.half false false

private def pw356 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (57544621/67108864:ℚ) (7837253350596,7837253350612) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (68284499/67108864:ℚ) (10279078144973,10279078144977) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (7212973/67108864:ℚ) (291542167843,291542167853) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (1175635/67108864:ℚ) (16443780466,16443780470) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw27,pw356,![pw357,pw358,pw359,pw360]⟩

private def pw361 := cornerPower qLo qHi (115913997/134217728:ℚ) (7926456775485,7926456775501) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (135744243/134217728:ℚ) (10180863202640,10180863202645) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (6862093/134217728:ℚ) (89795272096,89795272102) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (9915123/134217728:ℚ) (160914901835,160914901842) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw55,pw356,![pw361,pw362,pw363,pw364]⟩

private def gap38Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw315.cert.values.hi

private theorem gap38 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap38Cap:ℝ) :=
  momentGapBound_rational_separated pw315 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_101111100 : CornerCheck form profiles criticalQ box_101111100 :=
  cornerCheck_leaf box_101111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_101111101 : RayRectangle := box_10111110.half false true

private def pw365 := cornerPower qLo qHi (1824043/2097152:ℚ) (8016032253828,8016032253843) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (2108117/2097152:ℚ) (10082996709514,10082996709518) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (10965/2097152:ℚ) (2419445486,2419445490) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (273109/2097152:ℚ) (395223146431,395223146443) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw7,pw356,![pw365,pw366,pw367,pw368]⟩

private theorem check_101111101 : CornerCheck form profiles criticalQ box_101111101 :=
  cornerCheck_leaf box_101111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt89 pt86 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_10111110 : CornerCheck form profiles criticalQ box_10111110 :=
  cornerCheck_split box_10111110 false check_101111100 check_101111101

private def box_10111111 : RayRectangle := box_1011111.half true true

private def pw369 := cornerPower qLo qHi (7850607/8388608:ℚ) (9002729855974,9002729855984) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (8926609/8388608:ℚ) (11035413675573,11035413675584) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (538001/8388608:ℚ) (128613757831,128613757838) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw369,pw370,pw371,pw371]⟩

private def pw372 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap39Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw372.cert.values.hi

private theorem gap39 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap39Cap:ℝ) :=
  momentGapBound_rational_separated pw372 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10111111 : CornerCheck form profiles criticalQ box_10111111 :=
  cornerCheck_leaf box_10111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private theorem check_1011111 : CornerCheck form profiles criticalQ box_1011111 :=
  cornerCheck_split box_1011111 true check_10111110 check_10111111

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

private def pw373 := cornerPower qLo qHi (28145771/67108864:ℚ) (2522829334444,2522829334470) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (38963093/67108864:ℚ) (4224238321028,4224238321056) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (19757163/67108864:ℚ) (1439783713852,1439783713873) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (47351701/67108864:ℚ) (5753954977717,5753954977742) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw27,pw7,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower qLo qHi (30363511/67108864:ℚ) (2845081399598,2845081399625) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (40939657/67108864:ℚ) (4568887704460,4568887704487) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (17780599/67108864:ℚ) (1218261539690,1218261539710) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (45133961/67108864:ℚ) (5332714165792,5332714165818) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw27,pw55,![pw377,pw378,pw379,pw380]⟩

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_leaf box_110000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt34 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000001 : RayRectangle := box_11000000.half true true

private def pw381 := cornerPower qLo qHi (32581251/67108864:ℚ) (3181409246960,3181409246987) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (42916221/67108864:ℚ) (4923412163685,4923412163711) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (15804035/67108864:ℚ) (1010705621963,1010705621981) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw27,pw27,![pw381,pw382,pw383,pw382]⟩

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_leaf box_110000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw384 := cornerPower qLo qHi (16703003/33554432:ℚ) (3309993634826,3309993634853) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (21045733/33554432:ℚ) (4774292776456,4774292776483) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (4120091/33554432:ℚ) (360037609092,360037609103) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (25240037/33554432:ℚ) (6368009295954,6368009295976) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw15,pw27,![pw384,pw385,pw386,pw387]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt94 pt21 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def box_1100001000 : RayRectangle := box_110000100.half true false

private def pw388 := cornerPower qLo qHi (64337747/134217728:ℚ) (3117824609696,3117824609723) (by decide +kernel)

private def pw389 := cornerPower qLo qHi (86657197/134217728:ℚ) (4998604901916,4998604901942) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (39171923/134217728:ℚ) (1420059676515,1420059676536) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (78268589/134217728:ℚ) (4253694674233,4253694674260) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw55,pw27,![pw388,pw389,pw390,pw391]⟩

private def pw392 := cornerPower qLo qHi (68773227/134217728:ℚ) (3465309096730,3465309096758) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (90610325/134217728:ℚ) (5364810299184,5364810299210) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (35218795/134217728:ℚ) (1199722198784,1199722198804) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (73833109/134217728:ℚ) (3878012026155,3878012026183) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw55,pw146,![pw392,pw393,pw394,pw395]⟩

private theorem check_1100001000 : CornerCheck form profiles criticalQ box_1100001000 :=
  cornerCheck_leaf box_1100001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt40 pt96 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001001 : RayRectangle := box_110000100.half true true

private def box_11000010010 : RayRectangle := box_1100001001.half false false

private def pw396 := cornerPower qLo qHi (136721699/268435456:ℚ) (3432433505534,3432433505562) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (182045405/268435456:ℚ) (5403559966912,5403559966938) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (78001443/268435456:ℚ) (1410235358489,1410235358511) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (140102365/268435456:ℚ) (3567922779372,3567922779400) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw128,pw146,![pw396,pw397,pw398,pw399]⟩

private def pw400 := cornerPower qLo qHi (145592659/268435456:ℚ) (3792056750825,3792056750853) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (189951661/268435456:ℚ) (5780211518685,5780211518709) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (70095187/268435456:ℚ) (1190491928171,1190491928191) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (131231405/268435456:ℚ) (3216550144674,3216550144701) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw128,pw15,![pw400,pw401,pw402,pw403]⟩

private def gap40Cap : ℚ := pw163.cert.values.hi

private theorem gap40 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap40Cap:ℝ) :=
  momentGapBound_rational_uniform pw163 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000010010 : CornerCheck form profiles criticalQ box_11000010010 :=
  cornerCheck_leaf box_11000010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt43 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11000010011 : RayRectangle := box_1100001001.half false true

private def pw404 := cornerPower qLo qHi (73208707/134217728:ℚ) (3826160152727,3826160152754) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (94563453/134217728:ℚ) (5740483914272,5740483914296) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (31265667/134217728:ℚ) (993407339541,993407339560) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (69397629/134217728:ℚ) (3515307501031,3515307501059) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw404,pw405,pw406,pw407]⟩

private def gap41Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw164.cert.values.hi

private theorem gap41 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap41Cap:ℝ) :=
  momentGapBound_rational_separated pw164 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11000010011 : CornerCheck form profiles criticalQ box_11000010011 :=
  cornerCheck_leaf box_11000010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1100001001 : CornerCheck form profiles criticalQ box_1100001001 :=
  cornerCheck_split box_1100001001 false check_11000010010 check_11000010011

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_split box_110000100 true check_1100001000 check_1100001001

private def box_110000101 : RayRectangle := box_11000010.half false true

private def box_1100001010 : RayRectangle := box_110000101.half true false

private def pw408 := cornerPower qLo qHi (34798991/67108864:ℚ) (3531406539846,3531406539874) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (44892785/67108864:ℚ) (5287620229509,5287620229535) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (13827471/67108864:ℚ) (817818392209,817818392226) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (40698481/67108864:ℚ) (4526301413973,4526301414001) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw27,pw146,![pw408,pw409,pw410,pw411]⟩

private theorem check_1100001010 : CornerCheck form profiles criticalQ box_1100001010 :=
  cornerCheck_leaf box_1100001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt97 pt94 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1100001011 : RayRectangle := box_110000101.half true true

private def pw412 := cornerPower qLo qHi (37016731/67108864:ℚ) (3894704367586,3894704367614) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (46869349/67108864:ℚ) (5661332530235,5661332530259) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (11850907/67108864:ℚ) (640439908599,640439908614) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (38480741/67108864:ℚ) (4141653546985,4141653547012) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw27,pw15,![pw412,pw413,pw414,pw415]⟩

private theorem check_1100001011 : CornerCheck form profiles criticalQ box_1100001011 :=
  cornerCheck_leaf box_1100001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt100 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_split box_110000101 true check_1100001010 check_1100001011

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw416 := cornerPower qLo qHi (18920743/33554432:ℚ) (4033135174501,4033135174529) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (23022297/33554432:ℚ) (5504250246742,5504250246767) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (2143527/33554432:ℚ) (127811701987,127811701994) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw416,pw417,pw418,pw417]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt102 pt95 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw419 := cornerPower qLo qHi (8763879/16777216:ℚ) (3572755458846,3572755458874) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (10110489/16777216:ℚ) (4481166576288,4481166576315) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (1721881/16777216:ℚ) (270969873305,270969873314) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (16401945/16777216:ℚ) (9647803847340,9647803847346) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw3,pw27,![pw419,pw420,pw421,pw422]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt95 pt22 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw423 := cornerPower qLo qHi (9872749/16777216:ℚ) (4315309827015,4315309827042) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (11098771/16777216:ℚ) (5195010094782,5195010094808) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (2710163/16777216:ℚ) (556091660069,556091660083) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (15293075/16777216:ℚ) (8634650439255,8634650439267) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw423,pw424,pw425,pw426]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt103 pt104 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def box_11001000 : RayRectangle := box_1100100.half true false

private def box_110010000 : RayRectangle := box_11001000.half false false

private def box_1100100000 : RayRectangle := box_110010000.half true false

private def box_11001000000 : RayRectangle := box_1100100000.half false false

private def box_110010000000 : RayRectangle := box_11001000000.half false false

private def box_1100100000000 : RayRectangle := box_110010000000.half true false

private def pw427 := cornerPower qLo qHi (9/32:ℚ) (1339159542896,1339159542917) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (18650423/33554432:ℚ) (3942190019837,3942190019864) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (24341193/33554432:ℚ) (6012339519445,6012339519469) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (9213239/33554432:ℚ) (1289142796536,1289142796556) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (14904009/33554432:ℚ) (2763026551891,2763026551918) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw7,pw427,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (290360563/536870912:ℚ) (3775047341499,3775047341527) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (380728077/536870912:ℚ) (5800113218906,5800113218930) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (147754227/536870912:ℚ) (1293891992702,1293891992723) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (254898957/536870912:ℚ) (3070872271623,3070872271650) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw163,pw15,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (299231523/536870912:ℚ) (3959473198999,3959473199027) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (388634333/536870912:ℚ) (5992171816055,5992171816079) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (139847971/536870912:ℚ) (1185886666045,1185886666065) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (246027997/536870912:ℚ) (2903216602071,2903216602098) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw163,pw427,![pw436,pw437,pw438,pw439]⟩

private def gap42Cap : ℚ := pw214.cert.values.hi

private theorem gap42 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap42Cap:ℝ) :=
  momentGapBound_rational_uniform pw214 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap43Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (9/32:ℚ) pw28.cert.values.hi

private theorem gap43 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((9/32:ℚ):ℝ) (gap43Cap:ℝ) :=
  momentGapBound_rational_separated pw28 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100100000000 : CornerCheck form profiles criticalQ box_1100100000000 :=
  cornerCheck_leaf box_1100100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt106 pt107 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap43Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap43) hp (by decide +kernel)

private def box_1100100000001 : RayRectangle := box_110010000000.half true true

private def pw440 := cornerPower qLo qHi (308102483/536870912:ℚ) (4147125541614,4147125541641) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (396540589/536870912:ℚ) (6186529733583,6186529733606) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (131941715/536870912:ℚ) (1081396034016,1081396034035) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (237157037/536870912:ℚ) (2739060595945,2739060595972) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw163,pw188,![pw440,pw441,pw442,pw443]⟩

private def pw444 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def gap44Cap : ℚ := cornerSeparatedError qHi (9/32:ℚ) (5/16:ℚ) pw444.cert.values.hi

private theorem gap44 : MomentGapBound criticalQ ((9/32:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap44Cap:ℝ) :=
  momentGapBound_rational_separated pw444 (B:=(9/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1100100000001 : CornerCheck form profiles criticalQ box_1100100000001 :=
  cornerCheck_leaf box_1100100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt54 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap44Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap44) hp (by decide +kernel)

private theorem check_110010000000 : CornerCheck form profiles criticalQ box_110010000000 :=
  cornerCheck_split box_110010000000 true check_1100100000000 check_1100100000001

private def box_110010000001 : RayRectangle := box_11001000000.half false true

private def pw445 := cornerPower qLo qHi (154463619/268435456:ℚ) (4164734582427,4164734582455) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (197857917/268435456:ℚ) (6166148096824,6166148096847) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (62188931/268435456:ℚ) (984799590497,984799590516) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (122360445/268435456:ℚ) (2878807648316,2878807648344) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw128,pw188,![pw445,pw446,pw447,pw448]⟩

private def gap45Cap : ℚ := cornerSeparatedError qHi (1/64:ℚ) (1/32:ℚ) pw215.cert.values.hi

private theorem gap45 : MomentGapBound criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap45Cap:ℝ) :=
  momentGapBound_rational_separated pw215 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110010000001 : CornerCheck form profiles criticalQ box_110010000001 :=
  cornerCheck_leaf box_110010000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt109 pt99 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_11001000000 : CornerCheck form profiles criticalQ box_11001000000 :=
  cornerCheck_split box_11001000000 false check_110010000000 check_110010000001

private def box_11001000001 : RayRectangle := box_1100100000.half false true

private def pw449 := cornerPower qLo qHi (77644187/134217728:ℚ) (4200035198099,4200035198127) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (98516581/134217728:ℚ) (6125459346380,6125459346403) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (27312539/134217728:ℚ) (801827879115,801827879131) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (64962149/134217728:ℚ) (3165919449700,3165919449728) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw55,pw188,![pw449,pw450,pw451,pw452]⟩

private theorem check_11001000001 : CornerCheck form profiles criticalQ box_11001000001 :=
  cornerCheck_leaf box_11001000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt110 pt100 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private theorem check_1100100000 : CornerCheck form profiles criticalQ box_1100100000 :=
  cornerCheck_split box_1100100000 false check_11001000000 check_11001000001

private def box_1100100001 : RayRectangle := box_110010000.half true true

private def box_11001000010 : RayRectangle := box_1100100001.half false false

private def box_110010000100 : RayRectangle := box_11001000010.half false false

private def pw453 := cornerPower qLo qHi (325844403/536870912:ℚ) (4531955661631,4531955661658) (by decide +kernel)

private def pw454 := cornerPower qLo qHi (412353101/536870912:ℚ) (6582067498590,6582067498612) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (116129203/536870912:ℚ) (883310462851,883310462868) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (219415117/536870912:ℚ) (2421465560832,2421465560858) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw163,pw174,![pw453,pw454,pw455,pw456]⟩

private theorem check_110010000100 : CornerCheck form profiles criticalQ box_110010000100 :=
  cornerCheck_leaf box_110010000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt61 pt109 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private def box_110010000101 : RayRectangle := box_11001000010.half false true

private def pw457 := cornerPower qLo qHi (163334579/268435456:ℚ) (4550150182183,4550150182210) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (205764173/268435456:ℚ) (6561213813568,6561213813590) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (54282675/268435456:ℚ) (793876398573,793876398590) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (113489485/268435456:ℚ) (2555097510605,2555097510631) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw128,pw174,![pw457,pw458,pw459,pw460]⟩

private theorem check_110010000101 : CornerCheck form profiles criticalQ box_110010000101 :=
  cornerCheck_leaf box_110010000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt112 pt110 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_11001000010 : CornerCheck form profiles criticalQ box_11001000010 :=
  cornerCheck_split box_11001000010 false check_110010000100 check_110010000101

private def box_11001000011 : RayRectangle := box_1100100001.half false true

private def pw461 := cornerPower qLo qHi (82079667/134217728:ℚ) (4586619868082,4586619868109) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (102469709/134217728:ℚ) (6519579763704,6519579763726) (by decide +kernel)

private def pw463 := cornerPower qLo qHi (23359411/134217728:ℚ) (625837962037,625837962051) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (60526669/134217728:ℚ) (2830218344762,2830218344789) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw55,pw174,![pw461,pw462,pw463,pw464]⟩

private theorem check_11001000011 : CornerCheck form profiles criticalQ box_11001000011 :=
  cornerCheck_leaf box_11001000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt113 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_1100100001 : CornerCheck form profiles criticalQ box_1100100001 :=
  cornerCheck_split box_1100100001 false check_11001000010 check_11001000011

private theorem check_110010000 : CornerCheck form profiles criticalQ box_110010000 :=
  cornerCheck_split box_110010000 true check_1100100000 check_1100100001

private def box_110010001 : RayRectangle := box_11001000.half false true

private def box_1100100010 : RayRectangle := box_110010001.half true false

private def pw465 := cornerPower qLo qHi (39234471/67108864:ℚ) (4270965717364,4270965717392) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (48845913/67108864:ℚ) (6044380542410,6044380542433) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (9874343/67108864:ℚ) (479601573800,479601573813) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (36263001/67108864:ℚ) (3769762013007,3769762013035) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw27,pw188,![pw465,pw466,pw467,pw468]⟩

private theorem check_1100100010 : CornerCheck form profiles criticalQ box_1100100010 :=
  cornerCheck_leaf box_1100100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt111 pt102 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_1100100011 : RayRectangle := box_110010001.half true true

private def pw469 := cornerPower qLo qHi (41452211/67108864:ℚ) (4659881034967,4659881034994) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (50822477/67108864:ℚ) (6436605516589,6436605516611) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (7897779/67108864:ℚ) (336615503356,336615503367) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (34045261/67108864:ℚ) (3410945256286,3410945256314) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw27,pw174,![pw469,pw470,pw471,pw472]⟩

private theorem check_1100100011 : CornerCheck form profiles criticalQ box_1100100011 :=
  cornerCheck_leaf box_1100100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt114 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap25Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel)

private theorem check_110010001 : CornerCheck form profiles criticalQ box_110010001 :=
  cornerCheck_split box_110010001 true check_1100100010 check_1100100011

private theorem check_11001000 : CornerCheck form profiles criticalQ box_11001000 :=
  cornerCheck_split box_11001000 false check_110010000 check_110010001

private def box_11001001 : RayRectangle := box_1100100.half true true

private def box_110010010 : RayRectangle := box_11001001.half false false

private def box_1100100100 : RayRectangle := box_110010010.half false false

private def box_11001001000 : RayRectangle := box_1100100100.half true false

private def box_110010010000 : RayRectangle := box_11001001000.half false false

private def pw473 := cornerPower qLo qHi (343586323/536870912:ℚ) (4929244587938,4929244587964) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (428165613/536870912:ℚ) (6986579630531,6986579630551) (by decide +kernel)

private def pw475 := cornerPower qLo qHi (100316691/536870912:ℚ) (700422496785,700422496800) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (201673197/536870912:ℚ) (2118554129470,2118554129495) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw163,pw250,![pw473,pw474,pw475,pw476]⟩

private theorem check_110010010000 : CornerCheck form profiles criticalQ box_110010010000 :=
  cornerCheck_leaf box_110010010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt72 pt112 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap42Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap42) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_110010010001 : RayRectangle := box_11001001000.half false true

private def pw477 := cornerPower qLo qHi (172205539/268435456:ℚ) (4948011514344,4948011514370) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (213670429/268435456:ℚ) (6965261360240,6965261360260) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (46376419/268435456:ℚ) (618583692787,618583692802) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (104618525/268435456:ℚ) (2245865572214,2245865572240) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw128,pw250,![pw477,pw478,pw479,pw480]⟩

private theorem check_110010010001 : CornerCheck form profiles criticalQ box_110010010001 :=
  cornerCheck_leaf box_110010010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt112 pt117 pt113 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap45Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap45) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_11001001000 : CornerCheck form profiles criticalQ box_11001001000 :=
  cornerCheck_split box_11001001000 false check_110010010000 check_110010010001

private def box_11001001001 : RayRectangle := box_1100100100.half true true

private def pw481 := cornerPower qLo qHi (181076499/268435456:ℚ) (5358048188511,5358048188537) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (221576685/268435456:ℚ) (7378151231380,7378151231399) (by decide +kernel)

private def pw483 := cornerPower qLo qHi (38470163/268435456:ℚ) (459983245405,459983245417) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (95747565/268435456:ℚ) (1951610050995,1951610051020) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw128,pw3,![pw481,pw482,pw483,pw484]⟩

private theorem check_11001001001 : CornerCheck form profiles criticalQ box_11001001001 :=
  cornerCheck_leaf box_11001001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt118 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100100100 : CornerCheck form profiles criticalQ box_1100100100 :=
  cornerCheck_split box_1100100100 true check_11001001000 check_11001001001

private def box_1100100101 : RayRectangle := box_110010010.half false true

private def box_11001001010 : RayRectangle := box_1100100101.half true false

private def pw485 := cornerPower qLo qHi (86515147/134217728:ℚ) (4985624262455,4985624262481) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (106422837/134217728:ℚ) (6922697000666,6922697000687) (by decide +kernel)

private def pw487 := cornerPower qLo qHi (19406283/134217728:ℚ) (466489068532,466489068545) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (56091189/134217728:ℚ) (2508612365695,2508612365722) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw55,pw250,![pw485,pw486,pw487,pw488]⟩

private theorem check_11001001010 : CornerCheck form profiles criticalQ box_11001001010 :=
  cornerCheck_leaf box_11001001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt118 pt114 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_11001001011 : RayRectangle := box_1100100101.half true true

private def pw489 := cornerPower qLo qHi (90950627/134217728:ℚ) (5396779863773,5396779863798) (by decide +kernel)

private def pw490 := cornerPower qLo qHi (110375965/134217728:ℚ) (7334670771094,7334670771112) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (15453155/134217728:ℚ) (325123782856,325123782867) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (51655709/134217728:ℚ) (2201554465651,2201554465676) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw489,pw490,pw491,pw492]⟩

private theorem check_11001001011 : CornerCheck form profiles criticalQ box_11001001011 :=
  cornerCheck_leaf box_11001001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt119 pt120 pt121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_1100100101 : CornerCheck form profiles criticalQ box_1100100101 :=
  cornerCheck_split box_1100100101 true check_11001001010 check_11001001011

private theorem check_110010010 : CornerCheck form profiles criticalQ box_110010010 :=
  cornerCheck_split box_110010010 false check_1100100100 check_1100100101

private def box_110010011 : RayRectangle := box_11001001.half false true

private def box_1100100110 : RayRectangle := box_110010011.half true false

private def pw493 := cornerPower qLo qHi (43669951/67108864:ℚ) (5061164612087,5061164612114) (by decide +kernel)

private def pw494 := cornerPower qLo qHi (52799041/67108864:ℚ) (6837857547637,6837857547658) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (5921215/67108864:ℚ) (213237991557,213237991565) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (31827521/67108864:ℚ) (3065550584361,3065550584389) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw27,pw250,![pw493,pw494,pw495,pw496]⟩

private theorem check_1100100110 : CornerCheck form profiles criticalQ box_1100100110 :=
  cornerCheck_leaf box_1100100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt120 pt116 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1100100111 : RayRectangle := box_110010011.half true true

private def pw497 := cornerPower qLo qHi (45887691/67108864:ℚ) (5474551611411,5474551611436) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (54775605/67108864:ℚ) (7247994765383,7247994765402) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (3944651/67108864:ℚ) (112014343924,112014343931) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (29609781/67108864:ℚ) (2733958943380,2733958943407) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw27,pw3,![pw497,pw498,pw499,pw500]⟩

private theorem check_1100100111 : CornerCheck form profiles criticalQ box_1100100111 :=
  cornerCheck_leaf box_1100100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt120 pt121 pt122 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110010011 : CornerCheck form profiles criticalQ box_110010011 :=
  cornerCheck_split box_110010011 true check_1100100110 check_1100100111

private theorem check_11001001 : CornerCheck form profiles criticalQ box_11001001 :=
  cornerCheck_split box_11001001 false check_110010010 check_110010011

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_split box_1100100 true check_11001000 check_11001001

private def box_1100101 : RayRectangle := box_110010.half false true

private def box_11001010 : RayRectangle := box_1100101.half true false

private def pw501 := cornerPower qLo qHi (21138483/33554432:ℚ) (4807684358803,4807684358829) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (24998861/33554432:ℚ) (6271837057381,6271837057403) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (166963/33554432:ℚ) (2236793371,2236793374) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (20804557/33554432:ℚ) (4687868119060,4687868119087) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw15,pw174,![pw501,pw502,pw503,pw504]⟩

private theorem check_11001010 : CornerCheck form profiles criticalQ box_11001010 :=
  cornerCheck_leaf box_11001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt102 pt116 pt103 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_11001011 : RayRectangle := box_1100101.half true true

private def pw505 := cornerPower qLo qHi (23356223/33554432:ℚ) (5631323335207,5631323335232) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (26975425/33554432:ℚ) (7075786573288,7075786573307) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (1809601/33554432:ℚ) (97724342890,97724342896) (by decide +kernel)

private def pw508 := cornerPower qLo qHi (18586817/33554432:ℚ) (3920902144418,3920902144445) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw505,pw506,pw507,pw508]⟩

private theorem check_11001011 : CornerCheck form profiles criticalQ box_11001011 :=
  cornerCheck_leaf box_11001011 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt123 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_split box_1100101 true check_11001010 check_11001011

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw509 := cornerPower qLo qHi (10981619/16777216:ℚ) (5108366716052,5108366716078) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (12087053/16777216:ℚ) (5947058090928,5947058090952) (by decide +kernel)

private def pw511 := cornerPower qLo qHi (3698445/16777216:ℚ) (910235913582,910235913599) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (14184205/16777216:ℚ) (7663596372636,7663596372653) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw3,pw174,![pw509,pw510,pw511,pw512]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt124 pt105 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap22Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw513 := cornerPower qLo qHi (12090489/16777216:ℚ) (5949737814565,5949737814589) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (13075335/16777216:ℚ) (6735979424731,6735979424752) (by decide +kernel)

private def pw515 := cornerPower qLo qHi (4686727/16777216:ℚ) (1324854361839,1324854361860) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw513,pw514,pw515,pw514]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap23Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def box_110100 : RayRectangle := box_11010.half true false

private def pw516 := cornerPower qLo qHi (4794317/8388608:ℚ) (4120145107221,4120145107248) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (4642867/8388608:ℚ) (3915771461945,3915771461973) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (11982899/8388608:ℚ) (17598121430188,17598121430257) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw0,pw27,![pw516,pw517,pw517,pw518]⟩

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_leaf box_110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt104 pt23 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_110101 : RayRectangle := box_11010.half true true

private def pw519 := cornerPower qLo qHi (334297/524288:ℚ) (4900484150614,4900484150640) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (321063/524288:ℚ) (4596584289043,4596584289070) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (714279/524288:ℚ) (16325152142018,16325152142075) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw519,pw520,pw520,pw521]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt105 pt128 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half true true

private def box_110110 : RayRectangle := box_11011.half false false

private def pw522 := cornerPower qLo qHi (20570253/33554432:ℚ) (4604465354026,4604465354053) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (21372787/33554432:ℚ) (4892419655917,4892419655943) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (12984179/33554432:ℚ) (2220566875815,2220566875841) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (38150003/33554432:ℚ) (12256126507475,12256126507495) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw302,pw15,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (25005733/33554432:ℚ) (6274569880999,6274569881021) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (25325915/33554432:ℚ) (6402384587194,6402384587216) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (16937307/33554432:ℚ) (3383887104049,3383887104077) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (33714523/33554432:ℚ) (10075725340255,10075725340258) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw302,pw3,![pw526,pw527,pw528,pw529]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt127 pt130 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half false true

private def pw530 := cornerPower qLo qHi (3228811/4194304:ℚ) (6605730798002,6605730798024) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (3062645/4194304:ℚ) (6075085260086,6075085260109) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (5159797/4194304:ℚ) (13886838126490,13886838126524) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw530,pw531,pw531,pw532]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt130 pt131 pt129 pt132 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_split box_11011 false check_110110 check_110111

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

private def box_111000000 : RayRectangle := box_11100000.half false false

private def box_1110000000 : RayRectangle := box_111000000.half false false

private def pw533 := cornerPower qLo qHi (198818419/268435456:ℚ) (6213659030710,6213659030733) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (237389197/268435456:ℚ) (8229934941070,8229934941084) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (22657651/268435456:ℚ) (198767164396,198767164404) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (78005645/268435456:ℚ) (1410355770787,1410355770809) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw128,pw327,![pw533,pw534,pw535,pw536]⟩

private theorem check_1110000000 : CornerCheck form profiles criticalQ box_1110000000 :=
  cornerCheck_leaf box_1110000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt84 pt119 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap40Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap40) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1110000001 : RayRectangle := box_111000000.half false true

private def pw537 := cornerPower qLo qHi (99821587/134217728:ℚ) (6254562585900,6254562585923) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (118282221/134217728:ℚ) (8184662110377,8184662110391) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (7546899/134217728:ℚ) (104407415106,104407415112) (by decide +kernel)

private def pw540 := cornerPower qLo qHi (42784749/134217728:ℚ) (1633176046298,1633176046321) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw55,pw327,![pw537,pw538,pw539,pw540]⟩

private theorem check_1110000001 : CornerCheck form profiles criticalQ box_1110000001 :=
  cornerCheck_leaf box_1110000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt133 pt121 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap41Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap41) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_111000000 : CornerCheck form profiles criticalQ box_111000000 :=
  cornerCheck_split box_111000000 false check_1110000000 check_1110000001

private def box_111000001 : RayRectangle := box_11100000.half false true

private def pw541 := cornerPower qLo qHi (50323171/67108864:ℚ) (6336666424602,6336666424624) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (58728733/67108864:ℚ) (8094393289862,8094393289876) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (8477/67108864:ℚ) (6621614,6621617) (by decide +kernel)

private def pw544 := cornerPower qLo qHi (25174301/67108864:ℚ) (2113914211055,2113914211080) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw27,pw327,![pw541,pw542,pw543,pw544]⟩

private theorem check_111000001 : CornerCheck form profiles criticalQ box_111000001 :=
  cornerCheck_leaf box_111000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt134 pt123 pt135 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private theorem check_11100000 : CornerCheck form profiles criticalQ box_11100000 :=
  cornerCheck_split box_11100000 false check_111000000 check_111000001

private def box_11100001 : RayRectangle := box_1110000.half true true

private def box_111000010 : RayRectangle := box_11100001.half false false

private def pw545 := cornerPower qLo qHi (108692547/134217728:ℚ) (7158159966827,7158159966847) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (126188477/134217728:ℚ) (9068564844010,9068564844018) (by decide +kernel)

private def pw547 := cornerPower qLo qHi (359357/134217728:ℚ) (837580729,837580732) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (33913789/134217728:ℚ) (1130030580246,1130030580266) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw55,pw302,![pw545,pw546,pw547,pw548]⟩

private theorem check_111000010 : CornerCheck form profiles criticalQ box_111000010 :=
  cornerCheck_leaf box_111000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt134 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_111000011 : RayRectangle := box_11100001.half false true

private def pw549 := cornerPower qLo qHi (54758651/67108864:ℚ) (7244439413922,7244439413941) (by decide +kernel)

private def pw550 := cornerPower qLo qHi (62681861/67108864:ℚ) (8974801938904,8974801938914) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (3961605/67108864:ℚ) (112778358245,112778358252) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (20738821/67108864:ℚ) (1554804336544,1554804336567) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw27,pw302,![pw549,pw550,pw551,pw552]⟩

private theorem check_111000011 : CornerCheck form profiles criticalQ box_111000011 :=
  cornerCheck_leaf box_111000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt134 pt136 pt135 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_11100001 : CornerCheck form profiles criticalQ box_11100001 :=
  cornerCheck_split box_11100001 false check_111000010 check_111000011

private theorem check_1110000 : CornerCheck form profiles criticalQ box_1110000 :=
  cornerCheck_split box_1110000 true check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def box_11100010 : RayRectangle := box_1110001.half true false

private def pw553 := cornerPower qLo qHi (25573963/33554432:ℚ) (6502056312112,6502056312133) (by decide +kernel)

private def pw554 := cornerPower qLo qHi (28951989/33554432:ℚ) (7914966781903,7914966781918) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (3786165/33554432:ℚ) (314896779873,314896779883) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (16369077/33554432:ℚ) (3205726409408,3205726409436) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw15,pw327,![pw553,pw554,pw555,pw556]⟩

private theorem check_11100010 : CornerCheck form profiles criticalQ box_11100010 :=
  cornerCheck_leaf box_11100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt135 pt125 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_11100011 : RayRectangle := box_1110001.half true true

private def pw557 := cornerPower qLo qHi (27791703/33554432:ℚ) (7418139893465,7418139893483) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (30928553/33554432:ℚ) (8788357555612,8788357555623) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (5762729/33554432:ℚ) (612788780493,612788780508) (by decide +kernel)

private def pw560 := cornerPower qLo qHi (14151337/33554432:ℚ) (2545156415548,2545156415575) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw15,pw302,![pw557,pw558,pw559,pw560]⟩

private theorem check_11100011 : CornerCheck form profiles criticalQ box_11100011 :=
  cornerCheck_leaf box_11100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt137 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110001 : CornerCheck form profiles criticalQ box_1110001 :=
  cornerCheck_split box_1110001 true check_11100010 check_11100011

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw561 := cornerPower qLo qHi (117563507/134217728:ℚ) (8105978692405,8105978692420) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (134094733/134217728:ℚ) (9985479548076,9985479548079) (by decide +kernel)

private def pw563 := cornerPower qLo qHi (8265613/134217728:ℚ) (120600112185,120600112191) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (25042829/134217728:ℚ) (698814402698,698814402713) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw55,pw356,![pw561,pw562,pw563,pw564]⟩

private theorem check_111001000 : CornerCheck form profiles criticalQ box_111001000 :=
  cornerCheck_leaf box_111001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt90 pt136 pt140 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw565 := cornerPower qLo qHi (59194131/67108864:ℚ) (8196295008871,8196295008885) (by decide +kernel)

private def pw566 := cornerPower qLo qHi (66634989/67108864:ℚ) (9888312608475,9888312608479) (by decide +kernel)

private def pw567 := cornerPower qLo qHi (7914733/67108864:ℚ) (337761524998,337761525008) (by decide +kernel)

private def pw568 := cornerPower qLo qHi (16303341/67108864:ℚ) (1061781985392,1061781985411) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw27,pw356,![pw565,pw566,pw567,pw568]⟩

private theorem check_111001001 : CornerCheck form profiles criticalQ box_111001001 :=
  cornerCheck_leaf box_111001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt136 pt140 pt137 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_11100100 : CornerCheck form profiles criticalQ box_11100100 :=
  cornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def pw569 := cornerPower qLo qHi (126434467/134217728:ℚ) (9096599987774,9096599987783) (by decide +kernel)

private def pw570 := cornerPower qLo qHi (142000989/134217728:ℚ) (10934583305314,10934583305324) (by decide +kernel)

private def pw571 := cornerPower qLo qHi (16171869/134217728:ℚ) (349414352086,349414352097) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw569,pw570,pw571,pw571]⟩

private theorem check_111001010 : CornerCheck form profiles criticalQ box_111001010 :=
  cornerCheck_leaf box_111001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt91 pt140 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_111001011 : RayRectangle := box_11100101.half false true

private def box_1110010110 : RayRectangle := box_111001011.half true false

private def pw572 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw573 := cornerPower qLo qHi (121998987/134217728:ℚ) (8596021756527,8596021756538) (by decide +kernel)

private def pw574 := cornerPower qLo qHi (138047861/134217728:ℚ) (10456056539867,10456056539873) (by decide +kernel)

private def pw575 := cornerPower qLo qHi (12218741/134217728:ℚ) (224077010621,224077010630) (by decide +kernel)

private def pw576 := cornerPower qLo qHi (20607349/134217728:ℚ) (513070355103,513070355116) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw55,pw572,![pw573,pw574,pw575,pw576]⟩

private def pw577 := cornerPower qLo qHi (61411871/67108864:ℚ) (8688309133307,8688309133318) (by decide +kernel)

private def pw578 := cornerPower qLo qHi (68611553/67108864:ℚ) (10357218981466,10357218981472) (by decide +kernel)

private def pw579 := cornerPower qLo qHi (9891297/67108864:ℚ) (480907388489,480907388502) (by decide +kernel)

private def pw580 := cornerPower qLo qHi (14085601/67108864:ℚ) (842147733059,842147733076) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw27,pw572,![pw577,pw578,pw579,pw580]⟩

private def gap46Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw372.cert.values.hi

private theorem gap46 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap46Cap:ℝ) :=
  momentGapBound_rational_separated pw372 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110010110 : CornerCheck form profiles criticalQ box_1110010110 :=
  cornerCheck_leaf box_1110010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt143 pt141 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1110010111 : RayRectangle := box_111001011.half true true

private def pw581 := cornerPower qLo qHi (63629611/67108864:ℚ) (9190828996859,9190828996867) (by decide +kernel)

private def pw582 := cornerPower qLo qHi (70588117/67108864:ℚ) (10834094928001,10834094928010) (by decide +kernel)

private def pw583 := cornerPower qLo qHi (11867861/67108864:ℚ) (641892687799,641892687814) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw27,pw0,![pw581,pw582,pw583,pw583]⟩

private def pw584 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap47Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw584.cert.values.hi

private theorem gap47 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap47Cap:ℝ) :=
  momentGapBound_rational_separated pw584 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110010111 : CornerCheck form profiles criticalQ box_1110010111 :=
  cornerCheck_leaf box_1110010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt142 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111001011 : CornerCheck form profiles criticalQ box_111001011 :=
  cornerCheck_split box_111001011 true check_1110010110 check_1110010111

private theorem check_11100101 : CornerCheck form profiles criticalQ box_11100101 :=
  cornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : CornerCheck form profiles criticalQ box_1110010 :=
  cornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def box_111001100 : RayRectangle := box_11100110.half false false

private def pw585 := cornerPower qLo qHi (110342057/134217728:ℚ) (7331099784239,7331099784257) (by decide +kernel)

private def pw586 := cornerPower qLo qHi (124538967/134217728:ℚ) (8881399180110,8881399180120) (by decide +kernel)

private def pw587 := cornerPower qLo qHi (15487063/134217728:ℚ) (326255222236,326255222246) (by decide +kernel)

private def pw588 := cornerPower qLo qHi (49041495/134217728:ℚ) (2027594936186,2027594936211) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw146,pw302,![pw585,pw586,pw587,pw588]⟩

private def pw589 := cornerPower qLo qHi (119213017/134217728:ℚ) (8286980131572,8286980131586) (by decide +kernel)

private def pw590 := cornerPower qLo qHi (132445223/134217728:ℚ) (9791496788643,9791496788647) (by decide +kernel)

private def pw591 := cornerPower qLo qHi (23393319/134217728:ℚ) (627278436252,627278436266) (by decide +kernel)

private def pw592 := cornerPower qLo qHi (40170535/134217728:ℚ) (1477864280682,1477864280704) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw146,pw356,![pw589,pw590,pw591,pw592]⟩

private theorem check_111001100 : CornerCheck form profiles criticalQ box_111001100 :=
  cornerCheck_leaf box_111001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt141 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_111001101 : RayRectangle := box_11100110.half false true

private def box_1110011010 : RayRectangle := box_111001101.half true false

private def pw593 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw594 := cornerPower qLo qHi (114777537/134217728:ℚ) (7803637227513,7803637227529) (by decide +kernel)

private def pw595 := cornerPower qLo qHi (128492095/134217728:ℚ) (9332352952997,9332352953005) (by decide +kernel)

private def pw596 := cornerPower qLo qHi (19440191/134217728:ℚ) (467781602931,467781602943) (by decide +kernel)

private def pw597 := cornerPower qLo qHi (44606015/134217728:ℚ) (1744728503601,1744728503624) (by decide +kernel)

private def pt148 : CornerPoint qLo qHi := ⟨pw146,pw593,![pw594,pw595,pw596,pw597]⟩

private def pw598 := cornerPower qLo qHi (28900573/33554432:ℚ) (7892699752893,7892699752909) (by decide +kernel)

private def pw599 := cornerPower qLo qHi (31916835/33554432:ℚ) (9237589282159,9237589282167) (by decide +kernel)

private def pw600 := cornerPower qLo qHi (6751011/33554432:ℚ) (787520936298,787520936314) (by decide +kernel)

private def pw601 := cornerPower qLo qHi (13042467/33554432:ℚ) (2236387259330,2236387259355) (by decide +kernel)

private def pt149 : CornerPoint qLo qHi := ⟨pw15,pw593,![pw598,pw599,pw600,pw601]⟩

private def gap48Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw315.cert.values.hi

private theorem gap48 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap48Cap:ℝ) :=
  momentGapBound_rational_separated pw315 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110011010 : CornerCheck form profiles criticalQ box_1110011010 :=
  cornerCheck_leaf box_1110011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt146 pt148 pt139 pt149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_1110011011 : RayRectangle := box_111001101.half true true

private def pw602 := cornerPower qLo qHi (30009443/33554432:ℚ) (8378032999369,8378032999381) (by decide +kernel)

private def pw603 := cornerPower qLo qHi (32905117/33554432:ℚ) (9695032994408,9695032994413) (by decide +kernel)

private def pw604 := cornerPower qLo qHi (7739293/33554432:ℚ) (977916679206,977916679224) (by decide +kernel)

private def pw605 := cornerPower qLo qHi (11933597/33554432:ℚ) (1942611143802,1942611143826) (by decide +kernel)

private def pt150 : CornerPoint qLo qHi := ⟨pw15,pw356,![pw602,pw603,pw604,pw605]⟩

private def pw606 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap49Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw606.cert.values.hi

private theorem gap49 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap49Cap:ℝ) :=
  momentGapBound_rational_separated pw606 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1110011011 : CornerCheck form profiles criticalQ box_1110011011 :=
  cornerCheck_leaf box_1110011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt148 pt147 pt149 pt150 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_111001101 : CornerCheck form profiles criticalQ box_111001101 :=
  cornerCheck_split box_111001101 true check_1110011010 check_1110011011

private theorem check_11100110 : CornerCheck form profiles criticalQ box_11100110 :=
  cornerCheck_split box_11100110 false check_111001100 check_111001101

private def box_11100111 : RayRectangle := box_1110011.half true true

private def box_111001110 : RayRectangle := box_11100111.half true false

private def box_1110011100 : RayRectangle := box_111001110.half false false

private def pw607 := cornerPower qLo qHi (123648497/134217728:ℚ) (8780959729044,8780959729054) (by decide +kernel)

private def pw608 := cornerPower qLo qHi (136398351/134217728:ℚ) (10258728308743,10258728308748) (by decide +kernel)

private def pw609 := cornerPower qLo qHi (27346447/134217728:ℚ) (803406209382,803406209398) (by decide +kernel)

private def pw610 := cornerPower qLo qHi (35735055/134217728:ℚ) (1227715101553,1227715101573) (by decide +kernel)

private def pt151 : CornerPoint qLo qHi := ⟨pw146,pw572,![pw607,pw608,pw609,pw610]⟩

private theorem check_1110011100 : CornerCheck form profiles criticalQ box_1110011100 :=
  cornerCheck_leaf box_1110011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt141 pt144 pt147 pt151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1110011101 : RayRectangle := box_111001110.half false true

private def pw611 := cornerPower qLo qHi (31118313/33554432:ℚ) (8873972536234,8873972536244) (by decide +kernel)

private def pw612 := cornerPower qLo qHi (33893399/33554432:ℚ) (10160585390710,10160585390714) (by decide +kernel)

private def pw613 := cornerPower qLo qHi (8727575/33554432:ℚ) (1183108822714,1183108822734) (by decide +kernel)

private def pw614 := cornerPower qLo qHi (10824727/33554432:ℚ) (1664392368232,1664392368256) (by decide +kernel)

private def pt152 : CornerPoint qLo qHi := ⟨pw15,pw572,![pw611,pw612,pw613,pw614]⟩

private theorem check_1110011101 : CornerCheck form profiles criticalQ box_1110011101 :=
  cornerCheck_leaf box_1110011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt147 pt151 pt150 pt152 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_111001110 : CornerCheck form profiles criticalQ box_111001110 :=
  cornerCheck_split box_111001110 false check_1110011100 check_1110011101

private def box_111001111 : RayRectangle := box_11100111.half true true

private def box_1110011110 : RayRectangle := box_111001111.half false false

private def pw615 := cornerPower qLo qHi (128083977/134217728:ℚ) (9285415916067,9285415916075) (by decide +kernel)

private def pw616 := cornerPower qLo qHi (140351479/134217728:ℚ) (10733949371445,10733949371453) (by decide +kernel)

private def pw617 := cornerPower qLo qHi (31299575/134217728:ℚ) (995115460210,995115460228) (by decide +kernel)

private def pt153 : CornerPoint qLo qHi := ⟨pw146,pw0,![pw615,pw616,pw617,pw617]⟩

private theorem check_1110011110 : CornerCheck form profiles criticalQ box_1110011110 :=
  cornerCheck_leaf box_1110011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt145 pt151 pt153 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1110011111 : RayRectangle := box_111001111.half false true

private def pw618 := cornerPower qLo qHi (32227183/33554432:ℚ) (9380359787067,9380359787074) (by decide +kernel)

private def pw619 := cornerPower qLo qHi (34881681/33554432:ℚ) (10634147470327,10634147470334) (by decide +kernel)

private def pw620 := cornerPower qLo qHi (9715857/33554432:ℚ) (1402375036788,1402375036810) (by decide +kernel)

private def pt154 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw618,pw619,pw620,pw620]⟩

private theorem check_1110011111 : CornerCheck form profiles criticalQ box_1110011111 :=
  cornerCheck_leaf box_1110011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt151 pt153 pt152 pt154 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111001111 : CornerCheck form profiles criticalQ box_111001111 :=
  cornerCheck_split box_111001111 false check_1110011110 check_1110011111

private theorem check_11100111 : CornerCheck form profiles criticalQ box_11100111 :=
  cornerCheck_split box_11100111 true check_111001110 check_111001111

private theorem check_1110011 : CornerCheck form profiles criticalQ box_1110011 :=
  cornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw621 := cornerPower qLo qHi (13199359/16777216:ℚ) (6837528101681,6837528101701) (by decide +kernel)

private def pw622 := cornerPower qLo qHi (14063617/16777216:ℚ) (7560589028241,7560589028258) (by decide +kernel)

private def pw623 := cornerPower qLo qHi (5675009/16777216:ℚ) (1794211380008,1794211380031) (by decide +kernel)

private def pw624 := cornerPower qLo qHi (11966465/16777216:ℚ) (5853294557683,5853294557707) (by decide +kernel)

private def pt155 : CornerPoint qLo qHi := ⟨pw3,pw327,![pw621,pw622,pw623,pw624]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt125 pt138 pt127 pt155 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def box_11101010 : RayRectangle := box_1110101.half false false

private def pw625 := cornerPower qLo qHi (51972681/67108864:ℚ) (6669013662012,6669013662033) (by decide +kernel)

private def pw626 := cornerPower qLo qHi (57079223/67108864:ℚ) (7737029064274,7737029064290) (by decide +kernel)

private def pw627 := cornerPower qLo qHi (15136183/67108864:ℚ) (943852385945,943852385963) (by decide +kernel)

private def pw628 := cornerPower qLo qHi (40302007/67108864:ℚ) (4456613397205,4456613397232) (by decide +kernel)

private def pt156 : CornerPoint qLo qHi := ⟨pw174,pw327,![pw625,pw626,pw627,pw628]⟩

private def pw629 := cornerPower qLo qHi (56408161/67108864:ℚ) (7593354653474,7593354653491) (by decide +kernel)

private def pw630 := cornerPower qLo qHi (61032351/67108864:ℚ) (8603361708122,8603361708134) (by decide +kernel)

private def pw631 := cornerPower qLo qHi (19089311/67108864:ℚ) (1363411348750,1363411348771) (by decide +kernel)

private def pw632 := cornerPower qLo qHi (35866527/67108864:ℚ) (3704645554063,3704645554091) (by decide +kernel)

private def pt157 : CornerPoint qLo qHi := ⟨pw174,pw302,![pw629,pw630,pw631,pw632]⟩

private theorem check_11101010 : CornerCheck form profiles criticalQ box_11101010 :=
  cornerCheck_leaf box_11101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt156 pt157 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private def box_11101011 : RayRectangle := box_1110101.half false true

private def pw633 := cornerPower qLo qHi (14308229/16777216:ℚ) (7770074464695,7770074464711) (by decide +kernel)

private def pw634 := cornerPower qLo qHi (15051899/16777216:ℚ) (8419822489111,8419822489123) (by decide +kernel)

private def pw635 := cornerPower qLo qHi (6663291/16777216:ℚ) (2314092527776,2314092527802) (by decide +kernel)

private def pw636 := cornerPower qLo qHi (10857595/16777216:ℚ) (5017228354306,5017228354332) (by decide +kernel)

private def pt158 : CornerPoint qLo qHi := ⟨pw3,pw302,![pw633,pw634,pw635,pw636]⟩

private theorem check_11101011 : CornerCheck form profiles criticalQ box_11101011 :=
  cornerCheck_leaf box_11101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt156 pt157 pt155 pt158 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_split box_1110101 false check_11101010 check_11101011

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def box_11101100 : RayRectangle := box_1110110.half false false

private def box_111011000 : RayRectangle := box_11101100.half true false

private def pw637 := cornerPower qLo qHi (58625901/67108864:ℚ) (8071941114751,8071941114766) (by decide +kernel)

private def pw638 := cornerPower qLo qHi (63008915/67108864:ℚ) (9049135207695,9049135207704) (by decide +kernel)

private def pw639 := cornerPower qLo qHi (21065875/67108864:ℚ) (1593845645908,1593845645930) (by decide +kernel)

private def pw640 := cornerPower qLo qHi (33648787/67108864:ℚ) (3348201919260,3348201919287) (by decide +kernel)

private def pt159 : CornerPoint qLo qHi := ⟨pw174,pw593,![pw637,pw638,pw639,pw640]⟩

private theorem check_111011000 : CornerCheck form profiles criticalQ box_111011000 :=
  cornerCheck_leaf box_111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt139 pt149 pt157 pt159 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111011001 : RayRectangle := box_11101100.half true true

private def pw641 := cornerPower qLo qHi (60843641/67108864:ℚ) (8561237777203,8561237777215) (by decide +kernel)

private def pw642 := cornerPower qLo qHi (64985479/67108864:ℚ) (9503165146255,9503165146261) (by decide +kernel)

private def pw643 := cornerPower qLo qHi (23042439/67108864:ℚ) (1837294924988,1837294925012) (by decide +kernel)

private def pw644 := cornerPower qLo qHi (31431047/67108864:ℚ) (3005245848575,3005245848603) (by decide +kernel)

private def pt160 : CornerPoint qLo qHi := ⟨pw174,pw356,![pw641,pw642,pw643,pw644]⟩

private theorem check_111011001 : CornerCheck form profiles criticalQ box_111011001 :=
  cornerCheck_leaf box_111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt149 pt150 pt159 pt160 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11101100 : CornerCheck form profiles criticalQ box_11101100 :=
  cornerCheck_split box_11101100 true check_111011000 check_111011001

private def box_11101101 : RayRectangle := box_1110110.half false true

private def box_111011010 : RayRectangle := box_11101101.half true false

private def pw645 := cornerPower qLo qHi (1857833/2097152:ℚ) (8252663630089,8252663630103) (by decide +kernel)

private def pw646 := cornerPower qLo qHi (1943255/2097152:ℚ) (8862118619313,8862118619323) (by decide +kernel)

private def pw647 := cornerPower qLo qHi (894679/2097152:ℚ) (2591928689666,2591928689692) (by decide +kernel)

private def pw648 := cornerPower qLo qHi (1287895/2097152:ℚ) (4617267748160,4617267748187) (by decide +kernel)

private def pt161 : CornerPoint qLo qHi := ⟨pw3,pw593,![pw645,pw646,pw647,pw648]⟩

private theorem check_111011010 : CornerCheck form profiles criticalQ box_111011010 :=
  cornerCheck_leaf box_111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt157 pt159 pt158 pt161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap48Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap48) hp (by decide +kernel)

private def box_111011011 : RayRectangle := box_11101101.half true true

private def pw649 := cornerPower qLo qHi (15417099/16777216:ℚ) (8745901056962,8745901056973) (by decide +kernel)

private def pw650 := cornerPower qLo qHi (16040181/16777216:ℚ) (9312716473204,9312716473212) (by decide +kernel)

private def pw651 := cornerPower qLo qHi (7651573/16777216:ℚ) (2881221532394,2881221532421) (by decide +kernel)

private def pw652 := cornerPower qLo qHi (9748725/16777216:ℚ) (4229705211296,4229705211324) (by decide +kernel)

private def pt162 : CornerPoint qLo qHi := ⟨pw3,pw356,![pw649,pw650,pw651,pw652]⟩

private theorem check_111011011 : CornerCheck form profiles criticalQ box_111011011 :=
  cornerCheck_leaf box_111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt159 pt160 pt161 pt162 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap49Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap49) hp (by decide +kernel)

private theorem check_11101101 : CornerCheck form profiles criticalQ box_11101101 :=
  cornerCheck_split box_11101101 true check_111011010 check_111011011

private theorem check_1110110 : CornerCheck form profiles criticalQ box_1110110 :=
  cornerCheck_split box_1110110 false check_11101100 check_11101101

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def box_111011100 : RayRectangle := box_11101110.half true false

private def box_1110111000 : RayRectangle := box_111011100.half false false

private def pw653 := cornerPower qLo qHi (120862527/134217728:ℚ) (8469452561457,8469452561470) (by decide +kernel)

private def pw654 := cornerPower qLo qHi (130795713/134217728:ℚ) (9598922139617,9598922139623) (by decide +kernel)

private def pw655 := cornerPower qLo qHi (38521025/134217728:ℚ) (1382842543768,1382842543789) (by decide +kernel)

private def pw656 := cornerPower qLo qHi (55298241/134217728:ℚ) (2452636650536,2452636650562) (by decide +kernel)

private def pt163 : CornerPoint qLo qHi := ⟨pw188,pw356,![pw653,pw654,pw655,pw656]⟩

private def pw657 := cornerPower qLo qHi (125298007/134217728:ℚ) (8967346556842,8967346556851) (by decide +kernel)

private def pw658 := cornerPower qLo qHi (134748841/134217728:ℚ) (10062791103851,10062791103855) (by decide +kernel)

private def pw659 := cornerPower qLo qHi (42474153/134217728:ℚ) (1614424597501,1614424597524) (by decide +kernel)

private def pw660 := cornerPower qLo qHi (50862761/134217728:ℚ) (2148231247697,2148231247722) (by decide +kernel)

private def pt164 : CornerPoint qLo qHi := ⟨pw188,pw572,![pw657,pw658,pw659,pw660]⟩

private theorem check_1110111000 : CornerCheck form profiles criticalQ box_1110111000 :=
  cornerCheck_leaf box_1110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt150 pt152 pt163 pt164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_1110111001 : RayRectangle := box_111011100.half false true

private def pw661 := cornerPower qLo qHi (63061381/67108864:ℚ) (9061080802143,9061080802152) (by decide +kernel)

private def pw662 := cornerPower qLo qHi (66962043/67108864:ℚ) (9965346332225,9965346332228) (by decide +kernel)

private def pw663 := cornerPower qLo qHi (25019003/67108864:ℚ) (2093282757840,2093282757865) (by decide +kernel)

private def pw664 := cornerPower qLo qHi (29213307/67108864:ℚ) (2676164891179,2676164891205) (by decide +kernel)

private def pt165 : CornerPoint qLo qHi := ⟨pw174,pw572,![pw661,pw662,pw663,pw664]⟩

private theorem check_1110111001 : CornerCheck form profiles criticalQ box_1110111001 :=
  cornerCheck_leaf box_1110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt163 pt164 pt160 pt165 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private theorem check_111011100 : CornerCheck form profiles criticalQ box_111011100 :=
  cornerCheck_split box_111011100 false check_1110111000 check_1110111001

private def box_111011101 : RayRectangle := box_11101110.half true true

private def box_1110111010 : RayRectangle := box_111011101.half false false

private def pw665 := cornerPower qLo qHi (129733487/134217728:ℚ) (9475659660222,9475659660228) (by decide +kernel)

private def pw666 := cornerPower qLo qHi (138701969/134217728:ℚ) (10534690066300,10534690066307) (by decide +kernel)

private def pw667 := cornerPower qLo qHi (46427281/134217728:ℚ) (1858977894359,1858977894383) (by decide +kernel)

private def pt166 : CornerPoint qLo qHi := ⟨pw188,pw0,![pw665,pw666,pw667,pw667]⟩

private theorem check_1110111010 : CornerCheck form profiles criticalQ box_1110111010 :=
  cornerCheck_leaf box_1110111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt152 pt154 pt164 pt166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1110111011 : RayRectangle := box_111011101.half false true

private def pw668 := cornerPower qLo qHi (65279121/67108864:ℚ) (9571314594450,9571314594455) (by decide +kernel)

private def pw669 := cornerPower qLo qHi (68938607/67108864:ℚ) (10435578008085,10435578008091) (by decide +kernel)

private def pw670 := cornerPower qLo qHi (26995567/67108864:ℚ) (2361387435511,2361387435537) (by decide +kernel)

private def pt167 : CornerPoint qLo qHi := ⟨pw174,pw0,![pw668,pw669,pw670,pw670]⟩

private theorem check_1110111011 : CornerCheck form profiles criticalQ box_1110111011 :=
  cornerCheck_leaf box_1110111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt164 pt166 pt165 pt167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_111011101 : CornerCheck form profiles criticalQ box_111011101 :=
  cornerCheck_split box_111011101 false check_1110111010 check_1110111011

private theorem check_11101110 : CornerCheck form profiles criticalQ box_11101110 :=
  cornerCheck_split box_11101110 true check_111011100 check_111011101

private def box_11101111 : RayRectangle := box_1110111.half false true

private def box_111011110 : RayRectangle := box_11101111.half true false

private def pw671 := cornerPower qLo qHi (7985767/8388608:ℚ) (9249626057624,9249626057632) (by decide +kernel)

private def pw672 := cornerPower qLo qHi (8267161/8388608:ℚ) (9771508909477,9771508909481) (by decide +kernel)

private def pw673 := cornerPower qLo qHi (4072857/8388608:ℚ) (3181657647233,3181657647260) (by decide +kernel)

private def pw674 := cornerPower qLo qHi (4597145/8388608:ℚ) (3854828874612,3854828874639) (by decide +kernel)

private def pt168 : CornerPoint qLo qHi := ⟨pw3,pw572,![pw671,pw672,pw673,pw674]⟩

private theorem check_111011110 : CornerCheck form profiles criticalQ box_111011110 :=
  cornerCheck_leaf box_111011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt160 pt165 pt162 pt168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111011111 : RayRectangle := box_11101111.half true true

private def pw675 := cornerPower qLo qHi (16525969/16777216:ℚ) (9763685923820,9763685923824) (by decide +kernel)

private def pw676 := cornerPower qLo qHi (17028463/16777216:ℚ) (10238393359940,10238393359945) (by decide +kernel)

private def pw677 := cornerPower qLo qHi (8639855/16777216:ℚ) (3492951071574,3492951071602) (by decide +kernel)

private def pt169 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw675,pw676,pw677,pw677]⟩

private theorem check_111011111 : CornerCheck form profiles criticalQ box_111011111 :=
  cornerCheck_leaf box_111011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt165 pt167 pt168 pt169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11101111 : CornerCheck form profiles criticalQ box_11101111 :=
  cornerCheck_split box_11101111 true check_111011110 check_111011111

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

private def pw678 := cornerPower qLo qHi (27223473/33554432:ℚ) (7179187903065,7179187903084) (by decide +kernel)

private def pw679 := cornerPower qLo qHi (27302479/33554432:ℚ) (7212238491056,7212238491075) (by decide +kernel)

private def pw680 := cornerPower qLo qHi (18913871/33554432:ℚ) (4030813717765,4030813717793) (by decide +kernel)

private def pw681 := cornerPower qLo qHi (31496783/33554432:ℚ) (9045641607455,9045641607464) (by decide +kernel)

private def pt170 : CornerPoint qLo qHi := ⟨pw302,pw327,![pw678,pw679,pw680,pw681]⟩

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_leaf box_1111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt127 pt155 pt131 pt170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111001 : RayRectangle := box_111100.half true true

private def pw682 := cornerPower qLo qHi (29441213/33554432:ℚ) (8127993262329,8127993262343) (by decide +kernel)

private def pw683 := cornerPower qLo qHi (29279043/33554432:ℚ) (8057147093738,8057147093753) (by decide +kernel)

private def pw684 := cornerPower qLo qHi (20890435/33554432:ℚ) (4718575412732,4718575412759) (by decide +kernel)

private def pt171 : CornerPoint qLo qHi := ⟨pw302,pw302,![pw682,pw683,pw684,pw683]⟩

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_leaf box_1111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt155 pt158 pt170 pt171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half false true

private def box_1111010 : RayRectangle := box_111101.half true false

private def pw685 := cornerPower qLo qHi (7012057/8388608:ℚ) (7526957190920,7526957190937) (by decide +kernel)

private def pw686 := cornerPower qLo qHi (6619431/8388608:ℚ) (6869990095004,6869990095025) (by decide +kernel)

private def pw687 := cornerPower qLo qHi (9765159/8388608:ℚ) (12723035945783,12723035945807) (by decide +kernel)

private def pt172 : CornerPoint qLo qHi := ⟨pw0,pw327,![pw685,pw686,pw686,pw687]⟩

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_leaf box_1111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt131 pt170 pt132 pt172 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap36Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) hp (by decide +kernel)

private def box_1111011 : RayRectangle := box_111101.half true true

private def pw688 := cornerPower qLo qHi (1891623/2097152:ℚ) (8491826117585,8491826117597) (by decide +kernel)

private def pw689 := cornerPower qLo qHi (1778393/2097152:ℚ) (7700399331788,7700399331804) (by decide +kernel)

private def pw690 := cornerPower qLo qHi (2302681/2097152:ℚ) (11597265749228,11597265749242) (by decide +kernel)

private def pt173 : CornerPoint qLo qHi := ⟨pw0,pw302,![pw688,pw689,pw689,pw690]⟩

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_leaf box_1111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt170 pt171 pt172 pt173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap37Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) hp (by decide +kernel)

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 false check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def box_11111000 : RayRectangle := box_1111100.half false false

private def pw691 := cornerPower qLo qHi (58057671/67108864:ℚ) (7948290286892,7948290286907) (by decide +kernel)

private def pw692 := cornerPower qLo qHi (59382841/67108864:ℚ) (8237748147512,8237748147526) (by decide +kernel)

private def pw693 := cornerPower qLo qHi (34217017/67108864:ℚ) (3438259482026,3438259482053) (by decide +kernel)

private def pw694 := cornerPower qLo qHi (50994233/67108864:ℚ) (6471116778488,6471116778510) (by decide +kernel)

private def pt174 : CornerPoint qLo qHi := ⟨pw327,pw302,![pw691,pw692,pw693,pw694]⟩

private def pw695 := cornerPower qLo qHi (62493151/67108864:ℚ) (8932014710663,8932014710673) (by decide +kernel)

private def pw696 := cornerPower qLo qHi (63335969/67108864:ℚ) (9123694518721,9123694518730) (by decide +kernel)

private def pw697 := cornerPower qLo qHi (38170145/67108864:ℚ) (4088794714590,4088794714618) (by decide +kernel)

private def pw698 := cornerPower qLo qHi (46558753/67108864:ℚ) (5601985192786,5601985192811) (by decide +kernel)

private def pt175 : CornerPoint qLo qHi := ⟨pw327,pw356,![pw695,pw696,pw697,pw698]⟩

private theorem check_11111000 : CornerCheck form profiles criticalQ box_11111000 :=
  cornerCheck_leaf box_11111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt158 pt162 pt174 pt175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111001 : RayRectangle := box_1111100.half false true

private def pw699 := cornerPower qLo qHi (31658953/33554432:ℚ) (9119570762719,9119570762727) (by decide +kernel)

private def pw700 := cornerPower qLo qHi (31255607/33554432:ℚ) (8936106964757,8936106964766) (by decide +kernel)

private def pw701 := cornerPower qLo qHi (22866999/33554432:ℚ) (5445518098888,5445518098913) (by decide +kernel)

private def pw702 := cornerPower qLo qHi (27061303/33554432:ℚ) (7111523019504,7111523019523) (by decide +kernel)

private def pt176 : CornerPoint qLo qHi := ⟨pw302,pw356,![pw699,pw700,pw701,pw702]⟩

private theorem check_11111001 : CornerCheck form profiles criticalQ box_11111001 :=
  cornerCheck_leaf box_11111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt174 pt175 pt171 pt176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_split box_1111100 false check_11111000 check_11111001

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw703 := cornerPower qLo qHi (66928631/67108864:ℚ) (9957466412815,9957466412818) (by decide +kernel)

private def pw704 := cornerPower qLo qHi (67289097/67108864:ℚ) (10042600460984,10042600460988) (by decide +kernel)

private def pw705 := cornerPower qLo qHi (42123273/67108864:ℚ) (4780012205315,4780012205342) (by decide +kernel)

private def pt177 : CornerPoint qLo qHi := ⟨pw327,pw0,![pw703,pw704,pw705,pw705]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_leaf box_11111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt162 pt169 pt175 pt177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap36Cap) (ey:=gap39Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap36) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def box_111110110 : RayRectangle := box_11111011.half true false

private def pw706 := cornerPower qLo qHi (64710891/67108864:ℚ) (9439600573655,9439600573662) (by decide +kernel)

private def pw707 := cornerPower qLo qHi (65312533/67108864:ℚ) (9579080350836,9579080350842) (by decide +kernel)

private def pw708 := cornerPower qLo qHi (40146709/67108864:ℚ) (4429425655259,4429425655287) (by decide +kernel)

private def pw709 := cornerPower qLo qHi (44341013/67108864:ℚ) (5184985192558,5184985192584) (by decide +kernel)

private def pt178 : CornerPoint qLo qHi := ⟨pw327,pw572,![pw706,pw707,pw708,pw709]⟩

private def pw710 := cornerPower qLo qHi (32767823/33554432:ℚ) (9630996761142,9630996761147) (by decide +kernel)

private def pw711 := cornerPower qLo qHi (32243889/33554432:ℚ) (9388068013369,9388068013376) (by decide +kernel)

private def pw712 := cornerPower qLo qHi (23855281/33554432:ℚ) (5823223627100,5823223627125) (by decide +kernel)

private def pw713 := cornerPower qLo qHi (25952433/33554432:ℚ) (6655226799629,6655226799650) (by decide +kernel)

private def pt179 : CornerPoint qLo qHi := ⟨pw302,pw572,![pw710,pw711,pw712,pw713]⟩

private theorem check_111110110 : CornerCheck form profiles criticalQ box_111110110 :=
  cornerCheck_leaf box_111110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt175 pt178 pt176 pt179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111110111 : RayRectangle := box_11111011.half true true

private def pw714 := cornerPower qLo qHi (33876693/33554432:ℚ) (10152648827926,10152648827930) (by decide +kernel)

private def pw715 := cornerPower qLo qHi (33232171/33554432:ℚ) (9848206366170,9848206366174) (by decide +kernel)

private def pw716 := cornerPower qLo qHi (24843563/33554432:ℚ) (6210196166330,6210196166353) (by decide +kernel)

private def pt180 : CornerPoint qLo qHi := ⟨pw302,pw0,![pw714,pw715,pw716,pw716]⟩

private theorem check_111110111 : CornerCheck form profiles criticalQ box_111110111 :=
  cornerCheck_leaf box_111110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt178 pt177 pt179 pt180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap37Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap37) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_split box_11111011 true check_111110110 check_111110111

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def box_11111100 : RayRectangle := box_1111110.half false false

private def pw717 := cornerPower qLo qHi (59707181/67108864:ℚ) (8309174709572,8309174709585) (by decide +kernel)

private def pw718 := cornerPower qLo qHi (57733331/67108864:ℚ) (7878027905148,7878027905164) (by decide +kernel)

private def pw719 := cornerPower qLo qHi (49344723/67108864:ℚ) (6142503606988,6142503607011) (by decide +kernel)

private def pw720 := cornerPower qLo qHi (66121939/67108864:ℚ) (9767914853422,9767914853426) (by decide +kernel)

private def pt181 : CornerPoint qLo qHi := ⟨pw356,pw302,![pw717,pw718,pw719,pw720]⟩

private def pw721 := cornerPower qLo qHi (64142661/67108864:ℚ) (9308561385117,9308561385125) (by decide +kernel)

private def pw722 := cornerPower qLo qHi (61686459/67108864:ℚ) (8749961636140,8749961636151) (by decide +kernel)

private def pw723 := cornerPower qLo qHi (53297851/67108864:ℚ) (6940527880957,6940527880977) (by decide +kernel)

private def pt182 : CornerPoint qLo qHi := ⟨pw356,pw356,![pw721,pw722,pw723,pw722]⟩

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_leaf box_11111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt171 pt176 pt181 pt182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private def box_11111101 : RayRectangle := box_1111110.half false true

private def pw724 := cornerPower qLo qHi (8120927/8388608:ℚ) (9498978892827,9498978892834) (by decide +kernel)

private def pw725 := cornerPower qLo qHi (7607713/8388608:ℚ) (8565266505178,8565266505190) (by decide +kernel)

private def pw726 := cornerPower qLo qHi (8656289/8388608:ℚ) (10510462236732,10510462236739) (by decide +kernel)

private def pt183 : CornerPoint qLo qHi := ⟨pw0,pw356,![pw724,pw725,pw725,pw726]⟩

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_leaf box_11111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt181 pt182 pt173 pt183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap38Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) hp (by decide +kernel)

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 false check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half true true

private def box_11111110 : RayRectangle := box_1111111.half false false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw727 := cornerPower qLo qHi (66360401/67108864:ℚ) (9823807166645,9823807166649) (by decide +kernel)

private def pw728 := cornerPower qLo qHi (63663023/67108864:ℚ) (9198479386801,9198479386809) (by decide +kernel)

private def pw729 := cornerPower qLo qHi (55274415/67108864:ℚ) (7352885848500,7352885848518) (by decide +kernel)

private def pw730 := cornerPower qLo qHi (59468719/67108864:ℚ) (8256638152560,8256638152574) (by decide +kernel)

private def pt184 : CornerPoint qLo qHi := ⟨pw356,pw572,![pw727,pw728,pw729,pw730]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_leaf box_111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt176 pt179 pt182 pt184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw731 := cornerPower qLo qHi (68578141/67108864:ℚ) (10349226060699,10349226060705) (by decide +kernel)

private def pw732 := cornerPower qLo qHi (65639587/67108864:ℚ) (9655218253891,9655218253897) (by decide +kernel)

private def pw733 := cornerPower qLo qHi (57250979/67108864:ℚ) (7773961587543,7773961587559) (by decide +kernel)

private def pt185 : CornerPoint qLo qHi := ⟨pw356,pw0,![pw731,pw732,pw733,pw733]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_leaf box_111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt179 pt180 pt184 pt185 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap38Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap38) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half false true

private def box_111111110 : RayRectangle := box_11111111.half true false

private def pw734 := cornerPower qLo qHi (16796289/16777216:ℚ) (10018024468298,10018024468301) (by decide +kernel)

private def pw735 := cornerPower qLo qHi (15709567/16777216:ℚ) (9010322097652,9010322097662) (by decide +kernel)

private def pw736 := cornerPower qLo qHi (16758143/16777216:ℚ) (9981987514139,9981987514142) (by decide +kernel)

private def pt186 : CornerPoint qLo qHi := ⟨pw0,pw572,![pw734,pw735,pw735,pw736]⟩

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_leaf box_111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt182 pt184 pt183 pt186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap39Cap) (ey:=gap46Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap39) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) hp (by decide +kernel)

private def box_111111111 : RayRectangle := box_11111111.half true true

private def box_1111111110 : RayRectangle := box_111111111.half false false

private def pw737 := cornerPower qLo qHi (133545557/134217728:ℚ) (9920740408039,9920740408042) (by decide +kernel)

private def pw738 := cornerPower qLo qHi (126501291/134217728:ℚ) (9104221342932,9104221342941) (by decide +kernel)

private def pw739 := cornerPower qLo qHi (118112683/134217728:ℚ) (8166076142139,8166076142153) (by decide +kernel)

private def pt187 : CornerPoint qLo qHi := ⟨pw572,pw572,![pw737,pw738,pw739,pw738]⟩

private def pw740 := cornerPower qLo qHi (137981037/134217728:ℚ) (10448035545611,10448035545617) (by decide +kernel)

private def pw741 := cornerPower qLo qHi (130454419/134217728:ℚ) (9559253719120,9559253719126) (by decide +kernel)

private def pw742 := cornerPower qLo qHi (122065811/134217728:ℚ) (8603485596275,8603485596287) (by decide +kernel)

private def pt188 : CornerPoint qLo qHi := ⟨pw572,pw0,![pw740,pw741,pw742,pw742]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt184 pt185 pt187 pt188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap46Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap46) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half false true

private def pw743 := cornerPower qLo qHi (4337681/4194304:ℚ) (10547191124086,10547191124093) (by decide +kernel)

private def pw744 := cornerPower qLo qHi (4050927/4194304:ℚ) (9463643429718,9463643429724) (by decide +kernel)

private def pt189 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw743,pw744,pw744,pw744]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt187 pt188 pt186 pt189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap47Cap) (ey:=gap47Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap47) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox101Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(127/300:ℚ), (29/100:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (33/100:ℚ), (9/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(74483021/250000000:ℚ), (173847581/500000000:ℚ), (177186377/500000000:ℚ)], ![(295831849/1000000000:ℚ), (341808241/1000000000:ℚ), (36235991/100000000:ℚ)], ![(272339621/1000000000:ℚ), (174449857/500000000:ℚ), (75752133/200000000:ℚ)], ![(19731891/100000000:ℚ), (401459633/1000000000:ℚ), (401221457/1000000000:ℚ)], ![(197495591/1000000000:ℚ), (24810457/62500000:ℚ), (405537097/1000000000:ℚ)], ![(17298861/100000000:ℚ), (418781707/1000000000:ℚ), (408229683/1000000000:ℚ)], ![(273527291/1000000000:ℚ), (341454301/1000000000:ℚ), (48127301/125000000:ℚ)], ![(215840679/1000000000:ℚ), (98110367/250000000:ℚ), (391717853/1000000000:ℚ)], ![(10792043/50000000:ℚ), (186471021/500000000:ℚ), (205608549/500000000:ℚ)], ![(176488573/1000000000:ℚ), (412291807/1000000000:ℚ), (20560981/50000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 1 HlawkaCompactBox101Chart1.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox101Chart1.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

