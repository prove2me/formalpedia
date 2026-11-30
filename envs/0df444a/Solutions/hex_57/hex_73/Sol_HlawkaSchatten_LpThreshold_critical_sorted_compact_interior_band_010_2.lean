-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_010_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:28.975807+00:00
-- url     : https://prove2.me/submissions/deea6d35-ac79-4fae-9703-6dd161961f47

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

namespace HlawkaCompactBox010Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1917735/4194304:ℚ), (285749/1048576:ℚ), (846837/4194304:ℚ)]

private def form : CornerChart := cornerChartOf 2 center

private def profiles : List CornerProfile := [
  cornerProfileOf 2 ![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)] ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)],
  cornerProfileOf 2 ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)] ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)],
  cornerProfileOf 2 ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)],
  cornerProfileOf 2 ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)] ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)] ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)] ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)] ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)] ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)],
  cornerProfileOf 2 ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)] ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]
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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half false false

private def box_0000 : RayRectangle := box_000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (990205/4194304:ℚ) (1014686466594,1014686466612) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (7398403/4194304:ℚ) (24584337724323,24584337724475) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (113689/2097152:ℚ) (98532114477,98532114483) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1162265/2097152:ℚ) (3924053181768,3924053181795) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (3032039/2097152:ℚ) (17937430105574,17937430105648) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (1684251/16777216:ℚ) (261644253622,261644253631) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (10072859/16777216:ℚ) (4454760804149,4454760804177) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (23481573/16777216:ℚ) (17037900598155,17037900598219) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw7,pw8,pw9]⟩

private def pw10 := cornerPower qLo qHi (1367057/16777216:ℚ) (187966994211,187966994219) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (7021551/16777216:ℚ) (2514372059461,2514372059488) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (18144273/16777216:ℚ) (11321915528830,11321915528842) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw11,pw12]⟩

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

private def pw15 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (535449/4194304:ℚ) (382944450802,382944450813) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (3658855/4194304:ℚ) (8053569586447,8053569586462) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4729753/4194304:ℚ) (12097651116766,12097651116785) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (4418365/16777216:ℚ) (1206647213498,1206647213518) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (12358851/16777216:ℚ) (6160404442658,6160404442681) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3970243/16777216:ℚ) (1018515215929,1018515215947) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (12806973/16777216:ℚ) (6518175589361,6518175589383) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def gap1Cap : ℚ := pw13.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_leaf box_0001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def pw23 := cornerPower qLo qHi (296159/8388608:ℚ) (49931312849,49931312853) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8092449/8388608:ℚ) (9446237218687,9446237218693) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (8684767/8388608:ℚ) (10565319740728,10565319740735) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw23,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1821813/8388608:ℚ) (888945006995,888945007013) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (2372491/8388608:ℚ) (1351049699028,1351049699049) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6566795/8388608:ℚ) (6783607753102,6783607753123) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6016117/8388608:ℚ) (5904365253833,5904365253857) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw26,pw27,pw28,pw29]⟩

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_leaf box_0010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def pw30 := cornerPower qLo qHi (5010683/33554432:ℚ) (490968943716,490968943729) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (11766533/33554432:ℚ) (1899684098679,1899684098703) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (20155141/33554432:ℚ) (4458063809127,4458063809154) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (30176507/33554432:ℚ) (8452077366295,8452077366308) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw30,pw31,pw32,pw33]⟩

private def pw34 := cornerPower qLo qHi (11113299/33554432:ℚ) (1735264058142,1735264058165) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (22441133/33554432:ℚ) (5285656654987,5285656655013) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (14052525/33554432:ℚ) (2517046665934,2517046665960) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (19501907/33554432:ℚ) (4231237790561,4231237790589) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw34,pw35,pw36,pw37]⟩

private def pw38 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw39.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_leaf box_00110 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def pw40 := cornerPower qLo qHi (8061991/33554432:ℚ) (1043327621317,1043327621336) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (17103833/33554432:ℚ) (3436770330687,3436770330715) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (24839207/33554432:ℚ) (6208470423701,6208470423724) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw40,pw41,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (40385/131072:ℚ) (1547479049587,1547479049609) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (57919/131072:ℚ) (2740510305212,2740510305239) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (90687/131072:ℚ) (5577783411843,5577783411868) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (73153/131072:ℚ) (3967931886014,3967931886042) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw43,pw44,pw45,pw46]⟩

private def gap3Cap : ℚ := pw38.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt10 pt7 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def pw47 := cornerPower qLo qHi (18400551/67108864:ℚ) (1286269032185,1286269032206) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (31931097/67108864:ℚ) (3081377518216,3081377518244) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (40319705/67108864:ℚ) (4459715650417,4459715650444) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (43566375/67108864:ℚ) (5042151885227,5042151885253) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw47,pw48,pw49,pw50]⟩

private def pw51 := cornerPower qLo qHi (24503167/67108864:ℚ) (2025291338587,2025291338612) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (42605697/67108864:ℚ) (4867069431818,4867069431844) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (34217089/67108864:ℚ) (3438270948985,3438270949012) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (32891775/67108864:ℚ) (3229601064008,3229601064036) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw56.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_leaf box_0011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt9 pt12 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw57 := cornerPower qLo qHi (21451859/67108864:ℚ) (1640379648825,1640379648848) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (37268397/67108864:ℚ) (3936755906987,3936755907015) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (38229075/67108864:ℚ) (4098804458145,4098804458172) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw57,pw58,pw58,pw59]⟩

private def pw60 := cornerPower qLo qHi (5932107/16777216:ℚ) (1924740227294,1924740227319) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (8747957/16777216:ℚ) (3562473102798,3562473102826) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (10845109/16777216:ℚ) (5008086665557,5008086665583) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (8029259/16777216:ℚ) (3109865324132,3109865324159) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw60,pw61,pw62,pw63]⟩

private def gap5Cap : ℚ := pw55.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def pw64 := cornerPower qLo qHi (3347467/8388608:ℚ) (2331534314939,2331534314965) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (5041141/8388608:ℚ) (4461367717546,4461367717573) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw64,pw65,pw65,pw64]⟩

private theorem check_00111111 : CornerCheck form profiles criticalQ box_00111111 :=
  cornerCheck_leaf box_00111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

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

private def pw66 := cornerPower qLo qHi (324569/1048576:ℚ) (1558798179539,1558798179561) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (1248295/1048576:ℚ) (13182843888553,13182843888581) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (848857/1048576:ℚ) (7154105092306,7154105092325) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw66,pw67,pw66,pw68]⟩

private def pw69 := cornerPower qLo qHi (7469673/16777216:ℚ) (2773416935631,2773416935658) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (17696151/16777216:ℚ) (10881932282104,10881932282113) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (918935/16777216:ℚ) (100155006816,100155006822) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw69,pw70,pw71,pw69]⟩

private def gap6Cap : ℚ := pw13.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt17 pt5 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half true true

private def pw72 := cornerPower qLo qHi (2061103/4194304:ℚ) (3242975287549,3242975287577) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (6327505/4194304:ℚ) (19188050933927,19188050934014) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw72,pw73,pw72,pw72]⟩

private def pw74 := cornerPower qLo qHi (10520981/16777216:ℚ) (4772936969823,4772936969850) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (23033451/16777216:ℚ) (16525432570471,16525432570530) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (2132373/16777216:ℚ) (380277553380,380277553392) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw74,pw75,pw76,pw76]⟩

private def gap7Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt19 pt18 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def pw77 := cornerPower qLo qHi (17215915/33554432:ℚ) (3472534057133,3472534057161) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (33115733/33554432:ℚ) (9793571906653,9793571906658) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (7949909/33554432:ℚ) (1020431585681,1020431585700) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (8827307/33554432:ℚ) (1204608475488,1204608475508) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw77,pw78,pw79,pw80]⟩

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_leaf box_01100 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt18 pt9 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def pw81 := cornerPower qLo qHi (14164607/33554432:ℚ) (2548940196608,2548940196634) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (27778433/33554432:ℚ) (7412526711589,7412526711607) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (11001217/33554432:ℚ) (1707607847992,1707607848015) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw81,pw82,pw83,pw81]⟩

private def pw84 := cornerPower qLo qHi (30605783/67108864:ℚ) (2881145587147,2881145587174) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (53280297/67108864:ℚ) (6936905150265,6936905150285) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (28114473/67108864:ℚ) (2518384362683,2518384362710) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (22217175/67108864:ℚ) (1734098196802,1734098196825) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw84,pw85,pw86,pw87]⟩

private def gap8Cap : ℚ := pw38.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_uniform pw38 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_leaf box_0110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt22 pt13 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def pw88 := cornerPower qLo qHi (27554475/67108864:ℚ) (2439343264452,2439343264478) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (47942997/67108864:ℚ) (5868252121220,5868252121244) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (31165781/67108864:ℚ) (2965145594092,2965145594119) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw88,pw89,pw90,pw88]⟩

private def pw91 := cornerPower qLo qHi (51282903/134217728:ℚ) (2176424357238,2176424357263) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (82934825/134217728:ℚ) (4662589848697,4662589848724) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (74546217/134217728:ℚ) (3937544752609,3937544752636) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (59671511/134217728:ℚ) (2767102760800,2767102760827) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw91,pw92,pw93,pw94]⟩

private def pw95 := cornerPower qLo qHi (57385519/134217728:ℚ) (2600978968106,2600978968133) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (93609425/134217728:ℚ) (5648963053634,5648963053659) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (68443601/134217728:ℚ) (3439021348794,3439021348822) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (48996911/134217728:ℚ) (2024674148351,2024674148376) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap9Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw100.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap10Cap : ℚ := pw55.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def pw101 := cornerPower qLo qHi (54334211/134217728:ℚ) (2385213981159,2385213981185) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (88272125/134217728:ℚ) (5147051773281,5147051773307) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (71494909/134217728:ℚ) (3685171081649,3685171081677) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw101,pw102,pw103,pw101]⟩

private def pw104 := cornerPower qLo qHi (14152695/33554432:ℚ) (2545543537639,2545543537666) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (21498889/33554432:ℚ) (4938249851051,4938249851078) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (19401737/33554432:ℚ) (4196842924878,4196842924906) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (12055543/33554432:ℚ) (1974168114877,1974168114902) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw15,pw55,![pw104,pw105,pw106,pw107]⟩

private def gap11Cap : ℚ := pw99.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := pw99.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw99 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_leaf box_0110101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt27 pt16 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw108 := cornerPower qLo qHi (7457761/16777216:ℚ) (2766410218387,2766410218414) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (11416607/16777216:ℚ) (5432771767719,5432771767745) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (9319455/16777216:ℚ) (3938333656561,3938333656589) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (5360609/16777216:ℚ) (1639237738977,1639237739000) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw15,pw38,![pw108,pw109,pw110,pw111]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw100.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw100 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt26 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw112 := cornerPower qLo qHi (63488135/134217728:ℚ) (3052820364322,3052820364350) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (104284025/134217728:ℚ) (6703484885847,6703484885868) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (62340985/134217728:ℚ) (2965856096243,2965856096270) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (38322311/134217728:ℚ) (1371553266704,1371553266725) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw112,pw113,pw114,pw115]⟩

private def gap14Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw56.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_separated pw56 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt23 pt26 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def pw116 := cornerPower qLo qHi (2055147/4194304:ℚ) (3228134728477,3228134728505) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (3187733/4194304:ℚ) (6473026613206,6473026613228) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (2139157/4194304:ℚ) (3439771809039,3439771809067) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (1006571/4194304:ℚ) (1041395483670,1041395483689) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw116,pw117,pw118,pw119]⟩

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_leaf box_011010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt30 pt29 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw120 := cornerPower qLo qHi (36708399/67108864:ℚ) (3843411914787,3843411914815) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (63954897/67108864:ℚ) (9265409996961,9265409996969) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (22011857/67108864:ℚ) (1708767105698,1708767105721) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (11542575/67108864:ℚ) (614231851905,614231851920) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw120,pw121,pw122,pw123]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw39.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt21 pt23 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def box_01101110 : RayRectangle := box_0110111.half true false

private def pw124 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (33657091/67108864:ℚ) (3349511643620,3349511643647) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (58617597/67108864:ℚ) (8070129037142,8070129037157) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (25063165/67108864:ℚ) (2099142111642,2099142111667) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (16879875/67108864:ℚ) (1121906281791,1121906281810) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw38,pw124,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (8983415/16777216:ℚ) (3715641940970,3715641940997) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (14085257/16777216:ℚ) (7579036218062,7579036218079) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (7793801/16777216:ℚ) (2966566661219,2966566661246) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (2691959/16777216:ℚ) (550183096028,550183096041) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw15,pw124,![pw129,pw130,pw131,pw132]⟩

private def gap16Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (3/8:ℚ) pw39.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101110 : CornerCheck form profiles criticalQ box_01101110 :=
  cornerCheck_leaf box_01101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt33 pt31 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_01101111 : RayRectangle := box_0110111.half true true

private def pw133 := cornerPower qLo qHi (4873121/8388608:ℚ) (4227997849196,4227997849224) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (7709791/8388608:ℚ) (8748133693698,8748133693709) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (3515487/8388608:ℚ) (2519722321726,2519722321752) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (678817/8388608:ℚ) (185917598251,185917598259) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def gap17Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (1/2:ℚ) pw137.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw137 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101111 : CornerCheck form profiles criticalQ box_01101111 :=
  cornerCheck_leaf box_01101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt32 pt34 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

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

private def pw138 := cornerPower qLo qHi (23318531/33554432:ℚ) (5616926370419,5616926370444) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (43790333/33554432:ℚ) (15249886400094,15249886400140) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1847293/33554432:ℚ) (100970117103,100970117109) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw138,pw139,pw140,pw140]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt20 pt21 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def box_0111100 : RayRectangle := box_011110.half false false

private def pw141 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (20267223/33554432:ℚ) (4497420679644,4497420679671) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (38453033/33554432:ℚ) (12410783642740,12410783642761) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (4898601/33554432:ℚ) (473676659191,473676659203) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (3490007/33554432:ℚ) (276759771346,276759771356) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw141,![pw142,pw143,pw144,pw145]⟩

private def pw146 := cornerPower qLo qHi (42811015/67108864:ℚ) (4904296357595,4904296357621) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (74629497/67108864:ℚ) (11833557198137,11833557198153) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (15909241/67108864:ℚ) (1021390269042,1021390269061) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (867975/67108864:ℚ) (10166199446,10166199449) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw38,pw141,![pw146,pw147,pw148,pw149]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0111100 : CornerCheck form profiles criticalQ box_0111100 :=
  cornerCheck_leaf box_0111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt37 pt32 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_0111101 : RayRectangle := box_011110.half false true

private def pw150 := cornerPower qLo qHi (1408987/2097152:ℚ) (5324031842748,5324031842774) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (2261029/2097152:ℚ) (11266540682535,11266540682547) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (688165/2097152:ℚ) (1709926653736,1709926653759) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (163877/2097152:ℚ) (175901340092,175901340099) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw15,pw141,![pw150,pw151,pw152,pw153]⟩

private theorem check_0111101 : CornerCheck form profiles criticalQ box_0111101 :=
  cornerCheck_leaf box_0111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt38 pt35 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_split box_011110 false check_0111100 check_0111101

private def box_011111 : RayRectangle := box_01111.half true true

private def pw154 := cornerPower qLo qHi (6398775/8388608:ℚ) (6510575927578,6510575927600) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (10378441/8388608:ℚ) (14012558959750,14012558959785) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (1989833/8388608:ℚ) (1022349284617,1022349284636) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw154,pw155,pw156,pw156]⟩

private def pw157 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw157.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw157 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt36 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def pw158 := cornerPower qLo qHi (2868887/16777216:ℚ) (608588208495,608588208510) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (22296937/16777216:ℚ) (15695782990600,15695782990651) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (11257495/16777216:ℚ) (5313254964679,5313254964705) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw158,pw158,pw159,pw160]⟩

private def pw161 := cornerPower qLo qHi (5920195/16777216:ℚ) (1918617969562,1918617969587) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (2468413/16777216:ℚ) (479548380058,479548380071) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (19245629/16777216:ℚ) (12430343303744,12430343303765) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw161,pw162,pw163,pw161]⟩

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_leaf box_1000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw164 := cornerPower qLo qHi (9563821/33554432:ℚ) (1367753057697,1367753057718) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (7213395/33554432:ℚ) (874707608453,874707608470) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (32379219/33554432:ℚ) (9450595989576,9450595989583) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (17952429/33554432:ℚ) (3710922699457,3710922699485) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw164,pw165,pw166,pw167]⟩

private def pw168 := cornerPower qLo qHi (12615129/33554432:ℚ) (2121366428494,2121366428519) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (12550695/33554432:ℚ) (2104218631137,2104218631162) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (29327911/33554432:ℚ) (8078471643865,8078471643880) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw168,pw169,pw170,pw168]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt11 pt43 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw171 := cornerPower qLo qHi (22953689/67108864:ℚ) (1826091572384,1826091572408) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (27377959/67108864:ℚ) (2414622116111,2414622116137) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (52543783/67108864:ℚ) (6785536380124,6785536380145) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (31342297/67108864:ℚ) (2991807386959,2991807386986) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw171,pw172,pw173,pw174]⟩

private def pw175 := cornerPower qLo qHi (26004997/67108864:ℚ) (2225534641655,2225534641681) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (32715259/67108864:ℚ) (3202173836026,3202173836053) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (49492475/67108864:ℚ) (6171680368367,6171680368390) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw175,pw176,pw177,pw175]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt15 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def pw178 := cornerPower qLo qHi (29056305/67108864:ℚ) (2653404872594,2653404872620) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (38052559/67108864:ℚ) (4068848776904,4068848776932) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (46441167/67108864:ℚ) (5579577652154,5579577652179) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (20667697/67108864:ℚ) (1546361453125,1546361453148) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw38,pw15,![pw178,pw179,pw180,pw181]⟩

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_leaf box_10010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw182 := cornerPower qLo qHi (14140783/33554432:ℚ) (2542148550603,2542148550630) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (15219345/33554432:ℚ) (2856254469789,2856254469816) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (27802257/33554432:ℚ) (7422605332585,7422605332603) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (9946479/33554432:ℚ) (1455499886708,1455499886730) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw182,pw183,pw184,pw185]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt46 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw186 := cornerPower qLo qHi (15666437/33554432:ℚ) (2990381868654,2990381868681) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (17887995/33554432:ℚ) (3689834650405,3689834650433) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (26276603/33554432:ℚ) (6787465209480,6787465209500) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (7277829/33554432:ℚ) (887123818164,887123818182) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw186,pw187,pw188,pw189]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt47 pt48 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw190 := cornerPower qLo qHi (7445849/16777216:ℚ) (2759410044734,2759410044761) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (5137063/16777216:ℚ) (1532220763817,1532220763839) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (17719975/16777216:ℚ) (10905161351888,10905161351897) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3251545/16777216:ℚ) (742177820608,742177820624) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw190,pw191,pw192,pw193]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt43 pt44 pt42 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def pw194 := cornerPower qLo qHi (8971503/16777216:ℚ) (3707835958461,3707835958489) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (7805713/16777216:ℚ) (2973756224855,2973756224882) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (16194321/16777216:ℚ) (9454955502548,9454955502554) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (582895/16777216:ℚ) (48678182469,48678182473) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw194,pw195,pw196,pw197]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt49 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw198 := cornerPower qLo qHi (321591/1048576:ℚ) (1536190394479,1536190394501) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (1775561/1048576:ℚ) (23042918385722,23042918385855) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw198,pw198,pw199,pw198]⟩

private def pw200 := cornerPower qLo qHi (2049191/4194304:ℚ) (3213319306926,3213319306953) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (47961/4194304:ℚ) (8363050325,8363050329) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (6339417/4194304:ℚ) (19245335950637,19245335950725) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw200,pw201,pw202,pw201]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt42 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw203 := cornerPower qLo qHi (4861209/8388608:ℚ) (4211628910435,4211628910463) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (1430247/8388608:ℚ) (605768693641,605768693655) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (11916007/8388608:ℚ) (17442672629477,17442672629545) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw203,pw204,pw205,pw204]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt50 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw206 := cornerPower qLo qHi (1406009/2097152:ℚ) (5306207697652,5306207697677) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (691143/2097152:ℚ) (1721669614133,1721669614156) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (2788295/2097152:ℚ) (15706297757194,15706297757244) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw206,pw207,pw208,pw207]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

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

private def pw209 := cornerPower qLo qHi (55836041/134217728:ℚ) (2490550129379,2490550129405) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (78381687/134217728:ℚ) (4263440893955,4263440893983) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (86770295/134217728:ℚ) (5008948789895,5008948789921) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (47447433/134217728:ℚ) (1924134529322,1924134529346) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw209,pw210,pw211,pw212]⟩

private def pw213 := cornerPower qLo qHi (58887349/134217728:ℚ) (2709690121652,2709690121678) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (83718987/134217728:ℚ) (4732656743191,4732656743218) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (42110133/134217728:ℚ) (1592549702630,1592549702652) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw55,pw55,![pw213,pw214,pw214,pw215]⟩

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_leaf box_1100000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt28 pt56 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw216 := cornerPower qLo qHi (61938657/134217728:ℚ) (2935576199401,2935576199428) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (89056287/134217728:ℚ) (5219710084774,5219710084800) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (80667679/134217728:ℚ) (4462193835792,4462193835820) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (36772833/134217728:ℚ) (1284703352803,1284703352824) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw55,pw38,![pw216,pw217,pw218,pw219]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt29 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def box_1100000010 : RayRectangle := box_110000001.half true false

private def pw220 := cornerPower qLo qHi (30581959/67108864:ℚ) (2877591758508,2877591758535) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (40721209/67108864:ℚ) (4530308386894,4530308386921) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (44915513/67108864:ℚ) (5291863768709,5291863768734) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (17999047/67108864:ℚ) (1242069180121,1242069180141) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw38,pw55,![pw220,pw221,pw222,pw223]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt57 pt47 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half true true

private def pw224 := cornerPower qLo qHi (32107613/67108864:ℚ) (3108419295025,3108419295053) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (43389859/67108864:ℚ) (5009810969001,5009810969028) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (15330397/67108864:ℚ) (963119255562,963119255580) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw38,pw38,![pw224,pw225,pw225,pw226]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt59 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 true check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw227 := cornerPower qLo qHi (68041273/134217728:ℚ) (3407035833852,3407035833880) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (99730887/134217728:ℚ) (6245557594437,6245557594460) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (74565063/134217728:ℚ) (3939122618842,3939122618870) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (26098233/134217728:ℚ) (746064894374,746064894390) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw55,pw13,![pw227,pw228,pw229,pw230]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt31 pt58 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw231 := cornerPower qLo qHi (35158921/67108864:ℚ) (3589473362950,3589473362978) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (48727159/67108864:ℚ) (6021105966627,6021105966650) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (40338551/67108864:ℚ) (4463020010491,4463020010518) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (9993097/67108864:ℚ) (488775644257,488775644270) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw38,pw13,![pw231,pw232,pw233,pw234]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt61 pt60 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw235 := cornerPower qLo qHi (17192091/33554432:ℚ) (3464920734618,3464920734645) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (20556645/33554432:ℚ) (4599638448241,4599638448268) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (24750949/33554432:ℚ) (6173542869815,6173542869838) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4609179/33554432:ℚ) (430092744800,430092744812) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw13,pw38,![pw235,pw236,pw237,pw238]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt60 pt49 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw239 := cornerPower qLo qHi (18717745/33554432:ℚ) (3964767886845,3964767886872) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (23225295/33554432:ℚ) (5581372105436,5581372105461) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (1940529/33554432:ℚ) (109165713412,109165713418) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw239,pw240,pw240,pw241]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt62 pt63 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def box_11000100 : RayRectangle := box_1100010.half true false

private def pw242 := cornerPower qLo qHi (38210229/67108864:ℚ) (4095602328138,4095602328166) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (54064459/67108864:ℚ) (7099417213358,7099417213377) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (37287243/67108864:ℚ) (3939911639448,3939911639475) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (4655797/67108864:ℚ) (145669248455,145669248463) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw38,pw124,![pw242,pw243,pw244,pw245]⟩

private theorem check_11000100 : CornerCheck form profiles criticalQ box_11000100 :=
  cornerCheck_leaf box_11000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt34 pt62 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000101 : RayRectangle := box_1100010.half true true

private def pw246 := cornerPower qLo qHi (41261537/67108864:ℚ) (4625953481385,4625953481412) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (59401759/67108864:ℚ) (8241908041034,8241908041048) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (34235935/67108864:ℚ) (3441272910823,3441272910851) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (681503/67108864:ℚ) (6929071534,6929071537) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw38,pw3,![pw246,pw247,pw248,pw249]⟩

private theorem check_11000101 : CornerCheck form profiles criticalQ box_11000101 :=
  cornerCheck_leaf box_11000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt35 pt65 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_split box_1100010 true check_11000100 check_11000101

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw250 := cornerPower qLo qHi (21769053/33554432:ℚ) (5036967330073,5036967330099) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (28562595/33554432:ℚ) (7746906940925,7746906940941) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (20173987/33554432:ℚ) (4464672529231,4464672529258) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (3396771/33554432:ℚ) (265132983051,265132983060) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw250,pw251,pw252,pw253]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt62 pt66 pt64 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw254 := cornerPower qLo qHi (4867165/8388608:ℚ) (4219810450493,4219810450520) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (4570019/8388608:ℚ) (3818839783887,3818839783915) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (7715747/8388608:ℚ) (8758847519818,8758847519829) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (375715/8388608:ℚ) (72803601672,72803601678) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw3,pw38,![pw254,pw255,pw256,pw257]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt63 pt51 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw258 := cornerPower qLo qHi (10497157/16777216:ℚ) (4755818091112,4755818091138) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (10474363/16777216:ℚ) (4739460585300,4739460585327) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (14668667/16777216:ℚ) (8082585954387,8082585954402) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (2085755/16777216:ℚ) (367185259980,367185259991) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw258,pw259,pw260,pw261]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt64 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw262 := cornerPower qLo qHi (20243399/33554432:ℚ) (4489044353601,4489044353628) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (25893945/33554432:ℚ) (6631470210127,6631470210148) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (21699641/33554432:ℚ) (5011535491510,5011535491536) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (728121/33554432:ℚ) (23085614606,23085614610) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw124,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (703749/1048576:ℚ) (5315117012648,5315117012674) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (738043/1048576:ℚ) (5731447209333,5731447209358) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (869115/1048576:ℚ) (7426593079117,7426593079135) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (213755/1048576:ℚ) (804067197094,804067197110) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw124,![pw266,pw267,pw268,pw269]⟩

private theorem check_1100110 : CornerCheck form profiles criticalQ box_1100110 :=
  cornerCheck_leaf box_1100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt64 pt70 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1100111 : RayRectangle := box_110011.half true true

private def pw270 := cornerPower qLo qHi (12022811/16777216:ℚ) (5897038094607,5897038094631) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (13143013/16777216:ℚ) (6791323475129,6791323475150) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (4754405/16777216:ℚ) (1355304674386,1355304674407) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw270,pw271,pw271,pw272]⟩

private theorem check_1100111 : CornerCheck form profiles criticalQ box_1100111 :=
  cornerCheck_leaf box_1100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt67 pt71 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw273 := cornerPower qLo qHi (47364153/67108864:ℚ) (5756353381933,5756353381957) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (70076359/67108864:ℚ) (10709866251124,10709866251132) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (28133319/67108864:ℚ) (2521060543026,2521060543052) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (11356103/67108864:ℚ) (598578740521,598578740536) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw38,pw141,![pw273,pw274,pw275,pw276]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt39 pt66 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def box_11010010 : RayRectangle := box_1101001.half true false

private def pw277 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (44312845/67108864:ℚ) (5179765604769,5179765604795) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (64739059/67108864:ℚ) (9446113955315,9446113955321) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (31184627/67108864:ℚ) (2967987979627,2967987979654) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (6018803/67108864:ℚ) (218834960344,218834960352) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw38,pw277,![pw278,pw279,pw280,pw281]⟩

private def pw282 := cornerPower qLo qHi (23294707/33554432:ℚ) (5607833491647,5607833491672) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (31231245/33554432:ℚ) (8925069906823,8925069906833) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (18648333/33554432:ℚ) (3941489855621,3941489855649) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (6065421/33554432:ℚ) (664582477275,664582477290) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw277,![pw282,pw283,pw284,pw285]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11010010 : CornerCheck form profiles criticalQ box_11010010 :=
  cornerCheck_leaf box_11010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt66 pt74 pt67 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11010011 : RayRectangle := box_1101001.half true true

private def pw286 := cornerPower qLo qHi (24820361/33554432:ℚ) (6201006130808,6201006130831) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (33899895/33554432:ℚ) (10163672080302,10163672080306) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (17122679/33554432:ℚ) (3442774254309,3442774254337) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (8734071/33554432:ℚ) (1184504839484,1184504839504) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw13,pw141,![pw286,pw287,pw288,pw289]⟩

private def pw290 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (3/4:ℚ) pw290.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11010011 : CornerCheck form profiles criticalQ box_11010011 :=
  cornerCheck_leaf box_11010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt73 pt75 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_split box_1101001 true check_11010010 check_11010011

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def box_1101010 : RayRectangle := box_110101.half false false

private def pw291 := cornerPower qLo qHi (53466769/67108864:ℚ) (6975424225891,6975424225911) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (80750959/67108864:ℚ) (13408492443402,13408492443432) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (22030703/67108864:ℚ) (1711086492054,1711086492077) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw38,pw0,![pw291,pw292,pw293,pw293]⟩

private theorem check_1101010 : CornerCheck form profiles criticalQ box_1101010 :=
  cornerCheck_leaf box_1101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt73 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private def box_1101011 : RayRectangle := box_110101.half false true

private def pw294 := cornerPower qLo qHi (27871669/33554432:ℚ) (7451998525829,7451998525847) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (39237195/33554432:ℚ) (12814307136949,12814307136973) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (14071371/33554432:ℚ) (2522399026546,2522399026573) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw294,pw295,pw296,pw296]⟩

private theorem check_1101011 : CornerCheck form profiles criticalQ box_1101011 :=
  cornerCheck_leaf box_1101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_split box_110101 false check_1101010 check_1101011

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def box_11011000 : RayRectangle := box_1101100.half true false

private def pw297 := cornerPower qLo qHi (45814675/67108864:ℚ) (5460751354575,5460751354601) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (54848621/67108864:ℚ) (7263313996727,7263313996745) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (46460013/67108864:ℚ) (5583166771671,5583166771696) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (12905581/67108864:ℚ) (733099903530,733099903546) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw124,pw3,![pw297,pw298,pw299,pw300]⟩

private def pw301 := cornerPower qLo qHi (48865983/67108864:ℚ) (6048317331213,6048317331237) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (60185921/67108864:ℚ) (8415018699120,8415018699133) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (43408705/67108864:ℚ) (5013260233061,5013260233088) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (18242881/67108864:ℚ) (1268843824979,1268843825000) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw124,pw277,![pw301,pw302,pw303,pw304]⟩

private theorem check_11011000 : CornerCheck form profiles criticalQ box_11011000 :=
  cornerCheck_leaf box_11011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt75 pt79 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11011001 : RayRectangle := box_1101100.half true true

private def box_110110010 : RayRectangle := box_11011001.half false false

private def pw305 := cornerPower qLo qHi (5/16:ℚ) (1582545579396,1582545579418) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (95455397/134217728:ℚ) (5826539025107,5826539025131) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (122648411/134217728:ℚ) (8668659735623,8668659735634) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (80705371/134217728:ℚ) (4465498873267,4465498873294) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (30373723/134217728:ℚ) (948866051283,948866051301) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw305,pw277,![pw306,pw307,pw308,pw309]⟩

private def pw310 := cornerPower qLo qHi (101558013/134217728:ℚ) (6427881710214,6427881710236) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (133323011/134217728:ℚ) (9894550037111,9894550037115) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (74602755/134217728:ℚ) (3942279051183,3942279051211) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (41048323/134217728:ℚ) (1529374584254,1529374584276) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw305,pw141,![pw310,pw311,pw312,pw313]⟩

private def gap22Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (5/16:ℚ) pw39.cert.values.hi

private theorem gap22 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentGapBound_rational_separated pw39 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110010 : CornerCheck form profiles criticalQ box_110110010 :=
  cornerCheck_leaf box_110110010 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt76 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_110110011 : RayRectangle := box_11011001.half false true

private def pw314 := cornerPower qLo qHi (51917291/67108864:ℚ) (6657752027532,6657752027553) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (65523221/67108864:ℚ) (9628102851563,9628102851569) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (40357397/67108864:ℚ) (4466325273743,4466325273770) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (23580181/67108864:ℚ) (1905715736095,1905715736119) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw124,pw141,![pw314,pw315,pw316,pw317]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def gap23Cap : ℚ := cornerSeparatedError qHi (5/16:ℚ) (3/8:ℚ) pw318.cert.values.hi

private theorem gap23 : MomentGapBound criticalQ ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentGapBound_rational_separated pw318 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110011 : CornerCheck form profiles criticalQ box_110110011 :=
  cornerCheck_leaf box_110110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt82 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11011001 : CornerCheck form profiles criticalQ box_11011001 :=
  cornerCheck_split box_11011001 false check_110110010 check_110110011

private theorem check_1101100 : CornerCheck form profiles criticalQ box_1101100 :=
  cornerCheck_split box_1101100 true check_11011000 check_11011001

private def box_1101101 : RayRectangle := box_110110.half false true

private def box_11011010 : RayRectangle := box_1101101.half true false

private def pw319 := cornerPower qLo qHi (6392819/8388608:ℚ) (6500973567564,6500973567586) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (7238669/8388608:ℚ) (7916131093271,7916131093286) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (6190093/8388608:ℚ) (6177268494905,6177268494928) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (3044365/8388608:ℚ) (2005904796151,2005904796175) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw3,pw277,![pw319,pw320,pw321,pw322]⟩

private theorem check_11011010 : CornerCheck form profiles criticalQ box_11011010 :=
  cornerCheck_leaf box_11011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt80 pt72 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11011011 : RayRectangle := box_1101101.half true true

private def box_110110110 : RayRectangle := box_11011011.half true false

private def pw323 := cornerPower qLo qHi (11/16:ℚ) (5521833861285,5521833861310) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (50391637/67108864:ℚ) (6350336142266,6350336142289) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (62854571/67108864:ℚ) (9014027501798,9014027501807) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (41883051/67108864:ℚ) (4736878864456,4736878864483) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (20911531/67108864:ℚ) (1575376666775,1575376666798) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw124,pw323,![pw324,pw325,pw326,pw327]⟩

private def pw328 := cornerPower qLo qHi (26334103/33554432:ℚ) (6811021289415,6811021289435) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (30289001/33554432:ℚ) (8502071134256,8502071134268) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (23997545/33554432:ℚ) (5878361394140,5878361394164) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (13511785/33554432:ℚ) (2365270995972,2365270995998) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw323,![pw328,pw329,pw330,pw331]⟩

private def gap24Cap : ℚ := cornerSeparatedError qHi (5/8:ℚ) (11/16:ℚ) pw290.cert.values.hi

private theorem gap24 : MomentGapBound criticalQ ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentGapBound_rational_separated pw290 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110110110 : CornerCheck form profiles criticalQ box_110110110 :=
  cornerCheck_leaf box_110110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt85 pt84 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_110110111 : RayRectangle := box_11011011.half true true

private def box_1101101110 : RayRectangle := box_110110111.half false false

private def pw332 := cornerPower qLo qHi (7/16:ℚ) (2697513854924,2697513854951) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (103059843/134217728:ℚ) (6579190443072,6579190443094) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (123432573/134217728:ℚ) (8756668408490,8756668408501) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (89878141/134217728:ℚ) (5296263509531,5296263509557) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (47935101/134217728:ℚ) (1955573456006,1955573456030) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw332,pw323,![pw333,pw334,pw335,pw336]⟩

private def pw337 := cornerPower qLo qHi (106111151/134217728:ℚ) (6890589651635,6890589651656) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (128769873/134217728:ℚ) (9364349713966,9364349713973) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (86826833/134217728:ℚ) (5014122685973,5014122685999) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (53272401/134217728:ℚ) (2311758610041,2311758610066) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw332,pw141,![pw337,pw338,pw339,pw340]⟩

private def gap25Cap : ℚ := cornerSeparatedError qHi (3/8:ℚ) (7/16:ℚ) pw137.cert.values.hi

private theorem gap25 : MomentGapBound criticalQ ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentGapBound_rational_separated pw137 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw341 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def gap26Cap : ℚ := cornerSeparatedError qHi (11/16:ℚ) (3/4:ℚ) pw341.cert.values.hi

private theorem gap26 : MomentGapBound criticalQ ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentGapBound_rational_separated pw341 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101110 : CornerCheck form profiles criticalQ box_1101101110 :=
  cornerCheck_leaf box_1101101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt83 pt87 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private def box_1101101111 : RayRectangle := box_110110111.half false true

private def pw342 := cornerPower qLo qHi (13548465/16777216:ℚ) (7126367989642,7126367989661) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (15811663/16777216:ℚ) (9103310292316,9103310292325) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (11617359/16777216:ℚ) (5584961650841,5584961650866) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (7423055/16777216:ℚ) (2746033240951,2746033240978) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw3,pw141,![pw342,pw343,pw344,pw345]⟩

private def pw346 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def gap27Cap : ℚ := cornerSeparatedError qHi (7/16:ℚ) (1/2:ℚ) pw346.cert.values.hi

private theorem gap27 : MomentGapBound criticalQ ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentGapBound_rational_separated pw346 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101101111 : CornerCheck form profiles criticalQ box_1101101111 :=
  cornerCheck_leaf box_1101101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt88 pt86 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_110110111 : CornerCheck form profiles criticalQ box_110110111 :=
  cornerCheck_split box_110110111 false check_1101101110 check_1101101111

private theorem check_11011011 : CornerCheck form profiles criticalQ box_11011011 :=
  cornerCheck_split box_11011011 true check_110110110 check_110110111

private theorem check_1101101 : CornerCheck form profiles criticalQ box_1101101 :=
  cornerCheck_split box_1101101 true check_11011010 check_11011011

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def box_1101110 : RayRectangle := box_110111.half false false

private def box_11011100 : RayRectangle := box_1101110.half true false

private def box_110111000 : RayRectangle := box_11011100.half false false

private def pw347 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw348 := cornerPower qLo qHi (26346015/33554432:ℚ) (6815905055273,6815905055294) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (36568545/33554432:ℚ) (11460688142185,11460688142198) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (15597025/33554432:ℚ) (2969409549286,2969409549313) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (11402721/33554432:ℚ) (1807434088683,1807434088707) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw347,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower qLo qHi (107660629/134217728:ℚ) (7050747028641,7050747028660) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (143997611/134217728:ℚ) (11179266774184,11179266774196) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (68500139/134217728:ℚ) (3443525016682,3443525016709) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (51722923/134217728:ℚ) (2206096548595,2206096548620) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw305,pw347,![pw352,pw353,pw354,pw355]⟩

private def gap28Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (7/8:ℚ) pw157.cert.values.hi

private theorem gap28 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentGapBound_rational_separated pw157 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_110111000 : CornerCheck form profiles criticalQ box_110111000 :=
  cornerCheck_leaf box_110111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt90 pt82 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap22Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_110111001 : RayRectangle := box_11011100.half false true

private def pw356 := cornerPower qLo qHi (54968599/67108864:ℚ) (7288512073692,7288512073710) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (70860521/67108864:ℚ) (10900436103722,10900436103731) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (37306089/67108864:ℚ) (3943068305058,3943068305086) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (28917481/67108864:ℚ) (2633339881557,2633339881584) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw124,pw347,![pw356,pw357,pw358,pw359]⟩

private theorem check_110111001 : CornerCheck form profiles criticalQ box_110111001 :=
  cornerCheck_leaf box_110111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt91 pt83 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap23Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11011100 : CornerCheck form profiles criticalQ box_11011100 :=
  cornerCheck_split box_11011100 false check_110111000 check_110111001

private def box_11011101 : RayRectangle := box_1101110.half true true

private def pw360 := cornerPower qLo qHi (58019907/67108864:ℚ) (7940097560480,7940097560496) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (76197821/67108864:ℚ) (12230121042520,12230121042539) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (34254781/67108864:ℚ) (3444275839469,3444275839497) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw124,pw0,![pw360,pw361,pw362,pw362]⟩

private def pw363 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap29Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (1:ℚ) pw363.cert.values.hi

private theorem gap29 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentGapBound_rational_separated pw363 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_11011101 : CornerCheck form profiles criticalQ box_11011101 :=
  cornerCheck_leaf box_11011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt90 pt78 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private theorem check_1101110 : CornerCheck form profiles criticalQ box_1101110 :=
  cornerCheck_split box_1101110 true check_11011100 check_11011101

private def box_1101111 : RayRectangle := box_110111.half false true

private def box_11011110 : RayRectangle := box_1101111.half true false

private def box_110111100 : RayRectangle := box_11011110.half false false

private def box_1101111000 : RayRectangle := box_110111100.half true false

private def pw364 := cornerPower qLo qHi (13/16:ℚ) (7195706193738,7195706193757) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (53442945/67108864:ℚ) (6970498573611,6970498573631) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (68191871/67108864:ℚ) (10256986861654,10256986861659) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (38831743/67108864:ℚ) (4201689936521,4201689936548) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (26248831/67108864:ℚ) (2258699539320,2258699539346) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw124,pw364,![pw365,pw366,pw367,pw368]⟩

private def pw369 := cornerPower qLo qHi (109162459/134217728:ℚ) (7207271743645,7207271743663) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (134107173/134217728:ℚ) (9986947826314,9986947826317) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (83775525/134217728:ℚ) (4737723455445,4737723455472) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (58609701/134217728:ℚ) (2689468710505,2689468710532) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw332,pw364,![pw369,pw370,pw371,pw372]⟩

private def gap30Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (13/16:ℚ) pw157.cert.values.hi

private theorem gap30 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentGapBound_rational_separated pw157 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111000 : CornerCheck form profiles criticalQ box_1101111000 :=
  cornerCheck_leaf box_1101111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt94 pt88 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1101111001 : RayRectangle := box_110111100.half true true

private def pw373 := cornerPower qLo qHi (112213767/134217728:ℚ) (7529174911475,7529174911492) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (139444473/134217728:ℚ) (10624213323675,10624213323683) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (80724217/134217728:ℚ) (4467151730657,4467151730685) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (63947001/134217728:ℚ) (3087865660807,3087865660834) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw332,pw347,![pw373,pw374,pw375,pw376]⟩

private def pw377 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def gap31Cap : ℚ := cornerSeparatedError qHi (13/16:ℚ) (7/8:ℚ) pw377.cert.values.hi

private theorem gap31 : MomentGapBound criticalQ ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentGapBound_rational_separated pw377 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111001 : CornerCheck form profiles criticalQ box_1101111001 :=
  cornerCheck_leaf box_1101111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt92 pt95 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110111100 : CornerCheck form profiles criticalQ box_110111100 :=
  cornerCheck_split box_110111100 true check_1101111000 check_1101111001

private def box_110111101 : RayRectangle := box_11011110.half false true

private def box_1101111010 : RayRectangle := box_110111101.half true false

private def pw378 := cornerPower qLo qHi (27859757/33554432:ℚ) (7446951225280,7446951225298) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (32957651/33554432:ℚ) (9719577145585,9719577145590) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (22471891/33554432:ℚ) (5297143619628,5297143619654) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (16180435/33554432:ℚ) (3147369676061,3147369676089) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw3,pw364,![pw378,pw379,pw380,pw381]⟩

private theorem check_1101111010 : CornerCheck form profiles criticalQ box_1101111010 :=
  cornerCheck_leaf box_1101111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt88 pt95 pt89 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1101111011 : RayRectangle := box_110111101.half true true

private def pw382 := cornerPower qLo qHi (3577823/4194304:ℚ) (7772710993238,7772710993254) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (4286497/4194304:ℚ) (10350616022277,10350616022282) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (2713633/4194304:ℚ) (5014985193638,5014985193664) (by decide +kernel)

private def pw385 := cornerPower qLo qHi (2189345/4194304:ℚ) (3568557112809,3568557112836) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw347,![pw382,pw383,pw384,pw385]⟩

private theorem check_1101111011 : CornerCheck form profiles criticalQ box_1101111011 :=
  cornerCheck_leaf box_1101111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt96 pt97 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_110111101 : CornerCheck form profiles criticalQ box_110111101 :=
  cornerCheck_split box_110111101 true check_1101111010 check_1101111011

private theorem check_11011110 : CornerCheck form profiles criticalQ box_11011110 :=
  cornerCheck_split box_11011110 false check_110111100 check_110111101

private def box_11011111 : RayRectangle := box_1101111.half true true

private def box_110111110 : RayRectangle := box_11011111.half false false

private def pw386 := cornerPower qLo qHi (118316383/134217728:ℚ) (8188409080650,8188409080664) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (150119073/134217728:ℚ) (11941815918669,11941815918687) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (74621601/134217728:ℚ) (3943857617242,3943857617270) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw332,pw0,![pw386,pw387,pw388,pw388]⟩

private theorem check_110111110 : CornerCheck form profiles criticalQ box_110111110 :=
  cornerCheck_leaf box_110111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt92 pt93 pt96 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap25Cap) (ey:=gap29Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel)

private def box_110111111 : RayRectangle := box_11011111.half false true

private def box_1101111110 : RayRectangle := box_110111111.half true false

private def pw389 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (115265075/134217728:ℚ) (7856239745732,7856239745748) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (144781773/134217728:ℚ) (11275910457101,11275910457113) (by decide +kernel)

private def pw392 := cornerPower qLo qHi (77672909/134217728:ℚ) (4202497972528,4202497972556) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (69284301/134217728:ℚ) (3506213240829,3506213240857) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw332,pw389,![pw390,pw391,pw392,pw393]⟩

private def pw394 := cornerPower qLo qHi (29385411/33554432:ℚ) (8103589571944,8103589571958) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (35626301/33554432:ℚ) (10996185501810,10996185501820) (by decide +kernel)

private def pw396 := cornerPower qLo qHi (20946237/33554432:ℚ) (4738568102007,4738568102034) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (18849085/33554432:ℚ) (4008952369408,4008952369435) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw3,pw389,![pw394,pw395,pw396,pw397]⟩

private def gap32Cap : ℚ := cornerSeparatedError qHi (7/8:ℚ) (15/16:ℚ) pw363.cert.values.hi

private theorem gap32 : MomentGapBound criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentGapBound_rational_separated pw363 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111110 : CornerCheck form profiles criticalQ box_1101111110 :=
  cornerCheck_leaf box_1101111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt96 pt100 pt98 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1101111111 : RayRectangle := box_110111111.half true true

private def pw398 := cornerPower qLo qHi (15074119/16777216:ℚ) (8439531377136,8439531377149) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (18480313/16777216:ℚ) (11656057110041,11656057110056) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (10091705/16777216:ℚ) (4467978244007,4467978244034) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw398,pw399,pw400,pw400]⟩

private def pw401 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def gap33Cap : ℚ := cornerSeparatedError qHi (15/16:ℚ) (1:ℚ) pw401.cert.values.hi

private theorem gap33 : MomentGapBound criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentGapBound_rational_separated pw401 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1101111111 : CornerCheck form profiles criticalQ box_1101111111 :=
  cornerCheck_leaf box_1101111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt99 pt101 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap27Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_110111111 : CornerCheck form profiles criticalQ box_110111111 :=
  cornerCheck_split box_110111111 true check_1101111110 check_1101111111

private theorem check_11011111 : CornerCheck form profiles criticalQ box_11011111 :=
  cornerCheck_split box_11011111 false check_110111110 check_110111111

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

private def box_111000 : RayRectangle := box_11100.half true false

private def pw402 := cornerPower qLo qHi (12010899/16777216:ℚ) (5887780339212,5887780339236) (by decide +kernel)

private def pw403 := cornerPower qLo qHi (6863469/16777216:ℚ) (2425242936933,2425242936959) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (21543533/16777216:ℚ) (14863538787642,14863538787685) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw0,pw38,![pw402,pw403,pw404,pw403]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt68 pt55 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private def pw405 := cornerPower qLo qHi (6386863/8388608:ℚ) (6491376439336,6491376439358) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (4098897/8388608:ℚ) (3213959312313,3213959312340) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (10390353/8388608:ℚ) (14038058641092,14038058641127) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw405,pw406,pw407,pw406]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def box_111010 : RayRectangle := box_11101.half false false

private def box_1110100 : RayRectangle := box_111010.half true false

private def pw408 := cornerPower qLo qHi (23270883/33554432:ℚ) (5598746051097,5598746051122) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (18672157/33554432:ℚ) (3949473777658,3949473777686) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (35449373/33554432:ℚ) (10909757361719,10909757361729) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (10283549/33554432:ℚ) (1534448691594,1534448691617) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw141,pw13,![pw408,pw409,pw410,pw411]⟩

private def pw412 := cornerPower qLo qHi (24796537/33554432:ℚ) (6191574956283,6191574956306) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (21340807/33554432:ℚ) (4880822009855,4880822009882) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (33923719/33554432:ℚ) (10174995437675,10174995437680) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (12952199/33554432:ℚ) (2211904565509,2211904565534) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw141,pw124,![pw412,pw413,pw414,pw415]⟩

private theorem check_1110100 : CornerCheck form profiles criticalQ box_1110100 :=
  cornerCheck_leaf box_1110100 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt71 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1110101 : RayRectangle := box_111010.half true true

private def pw416 := cornerPower qLo qHi (26322191/33554432:ℚ) (6806138815642,6806138815663) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (24009457/33554432:ℚ) (5882986867535,5882986867559) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (32398065/33554432:ℚ) (9459315757512,9459315757518) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (15620849/33554432:ℚ) (2976601653043,2976601653070) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw141,pw3,![pw416,pw417,pw418,pw419]⟩

private theorem check_1110101 : CornerCheck form profiles criticalQ box_1110101 :=
  cornerCheck_leaf box_1110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt72 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_111010 : CornerCheck form profiles criticalQ box_111010 :=
  cornerCheck_split box_111010 true check_1110100 check_1110101

private def box_111011 : RayRectangle := box_11101.half false true

private def pw420 := cornerPower qLo qHi (3574845/4194304:ℚ) (7762459394459,7762459394475) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (2716611/4194304:ℚ) (5023710919858,5023710919884) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (4813763/4194304:ℚ) (12439990950205,12439990950226) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw420,pw421,pw422,pw421]⟩

private theorem check_111011 : CornerCheck form profiles criticalQ box_111011 :=
  cornerCheck_leaf box_111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt105 pt107 pt104 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_split box_11101 false check_111010 check_111011

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def pw423 := cornerPower qLo qHi (50367813/67108864:ℚ) (6345578280085,6345578280108) (by decide +kernel)

private def pw424 := cornerPower qLo qHi (50295483/67108864:ℚ) (6331141408799,6331141408822) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (58684091/67108864:ℚ) (8084643399566,8084643399581) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (25129659/67108864:ℚ) (2107975841695,2107975841721) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw277,pw3,![pw423,pw424,pw425,pw426]⟩

private def pw427 := cornerPower qLo qHi (53419121/67108864:ℚ) (6965574205611,6965574205631) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (55632783/67108864:ℚ) (7428587248799,7428587248817) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (30466959/67108864:ℚ) (2860459976344,2860459976372) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw277,pw277,![pw427,pw428,pw428,pw429]⟩

private theorem check_11110000 : CornerCheck form profiles criticalQ box_11110000 :=
  cornerCheck_leaf box_11110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt84 pt109 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw430 := cornerPower qLo qHi (27847845/33554432:ℚ) (7441905186966,7441905186984) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (26678107/33554432:ℚ) (6952577642572,6952577642592) (by decide +kernel)

private def pw432 := cornerPower qLo qHi (30872411/33554432:ℚ) (8763086447013,8763086447024) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (18289499/33554432:ℚ) (3821960304761,3821960304789) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw141,pw277,![pw430,pw431,pw432,pw433]⟩

private theorem check_11110001 : CornerCheck form profiles criticalQ box_11110001 :=
  cornerCheck_leaf box_11110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt109 pt110 pt107 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private theorem check_1111000 : CornerCheck form profiles criticalQ box_1111000 :=
  cornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def box_111100100 : RayRectangle := box_11110010.half true false

private def pw434 := cornerPower qLo qHi (54944775/67108864:ℚ) (7283505935644,7283505935663) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (58301433/67108864:ℚ) (8001248313191,8001248313206) (by decide +kernel)

private def pw436 := cornerPower qLo qHi (54107129/67108864:ℚ) (7108300070989,7108300071008) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (33135609/67108864:ℚ) (3267630027838,3267630027866) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw277,pw323,![pw434,pw435,pw436,pw437]⟩

private theorem check_111100100 : CornerCheck form profiles criticalQ box_111100100 :=
  cornerCheck_leaf box_111100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt84 pt86 pt110 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap24Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel)

private def box_111100101 : RayRectangle := box_11110010.half true true

private def pw438 := cornerPower qLo qHi (56470429/67108864:ℚ) (7606644373320,7606644373337) (by decide +kernel)

private def pw439 := cornerPower qLo qHi (60970083/67108864:ℚ) (8589453782528,8589453782540) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (52581475/67108864:ℚ) (6793252911393,6793252911414) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (35804259/67108864:ℚ) (3694456810977,3694456811005) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw277,pw141,![pw438,pw439,pw440,pw441]⟩

private theorem check_111100101 : CornerCheck form profiles criticalQ box_111100101 :=
  cornerCheck_leaf box_111100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt89 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap26Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel)

private theorem check_11110010 : CornerCheck form profiles criticalQ box_11110010 :=
  cornerCheck_split box_11110010 true check_111100100 check_111100101

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw442 := cornerPower qLo qHi (29373499/33554432:ℚ) (8098383647671,8098383647686) (by decide +kernel)

private def pw443 := cornerPower qLo qHi (29346757/33554432:ℚ) (8086701038007,8086701038021) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (20958149/33554432:ℚ) (4742839962046,4742839962073) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw141,pw141,![pw442,pw443,pw443,pw444]⟩

private theorem check_11110011 : CornerCheck form profiles criticalQ box_11110011 :=
  cornerCheck_leaf box_11110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt113 pt111 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111001 : CornerCheck form profiles criticalQ box_1111001 :=
  cornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : CornerCheck form profiles criticalQ box_111100 :=
  cornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half true false

private def box_11110100 : RayRectangle := box_1111010.half false false

private def box_111101000 : RayRectangle := box_11110100.half true false

private def box_1111010000 : RayRectangle := box_111101000.half false false

private def pw445 := cornerPower qLo qHi (9/16:ℚ) (4017478628693,4017478628721) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (110664289/134217728:ℚ) (7365061244122,7365061244140) (by decide +kernel)

private def pw447 := cornerPower qLo qHi (124216735/134217728:ℚ) (8845004752957,8845004752968) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (99050911/134217728:ℚ) (6178200030789,6178200030812) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (65496479/134217728:ℚ) (3207291818389,3207291818416) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw445,pw141,![pw446,pw447,pw448,pw449]⟩

private def pw450 := cornerPower qLo qHi (113715597/134217728:ℚ) (7689512225357,7689512225373) (by decide +kernel)

private def pw451 := cornerPower qLo qHi (129554035/134217728:ℚ) (9454893849800,9454893849807) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (95999603/134217728:ℚ) (5879276034009,5879276034033) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (70833779/134217728:ℚ) (3631305583729,3631305583757) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw445,pw364,![pw450,pw451,pw452,pw453]⟩

private def gap34Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (9/16:ℚ) pw14.cert.values.hi

private theorem gap34 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010000 : CornerCheck form profiles criticalQ box_1111010000 :=
  cornerCheck_leaf box_1111010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt89 pt97 pt115 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_1111010001 : RayRectangle := box_111101000.half false true

private def pw454 := cornerPower qLo qHi (57996083/67108864:ℚ) (7934930657364,7934930657379) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (63638733/67108864:ℚ) (9192917440147,9192917440155) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (51055821/67108864:ℚ) (6483508356760,6483508356782) (by decide +kernel)

private def pw457 := cornerPower qLo qHi (38472909/67108864:ℚ) (4140317578675,4140317578703) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw277,pw364,![pw454,pw455,pw456,pw457]⟩

private def pw458 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def gap35Cap : ℚ := cornerSeparatedError qHi (9/16:ℚ) (5/8:ℚ) pw458.cert.values.hi

private theorem gap35 : MomentGapBound criticalQ ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap35Cap:ℝ) :=
  momentGapBound_rational_separated pw458 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_1111010001 : CornerCheck form profiles criticalQ box_1111010001 :=
  cornerCheck_leaf box_1111010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt115 pt116 pt113 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private theorem check_111101000 : CornerCheck form profiles criticalQ box_111101000 :=
  cornerCheck_split box_111101000 false check_1111010000 check_1111010001

private def box_111101001 : RayRectangle := box_11110100.half true true

private def box_1111010010 : RayRectangle := box_111101001.half false false

private def pw459 := cornerPower qLo qHi (116766905/134217728:ℚ) (8019096465149,8019096465164) (by decide +kernel)

private def pw460 := cornerPower qLo qHi (134891335/134217728:ℚ) (10079662198886,10079662198889) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (92948295/134217728:ℚ) (5585859170272,5585859170296) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (76171079/134217728:ℚ) (4074439577117,4074439577144) (by decide +kernel)

private def pt118 : CornerPoint qLo qHi := ⟨pw445,pw347,![pw459,pw460,pw461,pw462]⟩

private theorem check_1111010010 : CornerCheck form profiles criticalQ box_1111010010 :=
  cornerCheck_leaf box_1111010010 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt98 pt116 pt118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111010011 : RayRectangle := box_111101001.half false true

private def pw463 := cornerPower qLo qHi (59521737/67108864:ℚ) (8268308135376,8268308135390) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (66307383/67108864:ℚ) (9811370280665,9811370280669) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (49530167/67108864:ℚ) (6179131618514,6179131618537) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (41141559/67108864:ℚ) (4604652146852,4604652146879) (by decide +kernel)

private def pt119 : CornerPoint qLo qHi := ⟨pw277,pw347,![pw463,pw464,pw465,pw466]⟩

private theorem check_1111010011 : CornerCheck form profiles criticalQ box_1111010011 :=
  cornerCheck_leaf box_1111010011 qloPos qBounds.1 qBounds.2 qOne.le
    pt116 pt118 pt117 pt119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111101001 : CornerCheck form profiles criticalQ box_111101001 :=
  cornerCheck_split box_111101001 false check_1111010010 check_1111010011

private theorem check_11110100 : CornerCheck form profiles criticalQ box_11110100 :=
  cornerCheck_split box_11110100 true check_111101000 check_111101001

private def box_11110101 : RayRectangle := box_1111010.half false true

private def box_111101010 : RayRectangle := box_11110101.half true false

private def pw467 := cornerPower qLo qHi (15068163/16777216:ℚ) (8434246804409,8434246804421) (by decide +kernel)

private def pw468 := cornerPower qLo qHi (15340541/16777216:ℚ) (8677165760931,8677165760942) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (14291965/16777216:ℚ) (7756080485516,7756080485532) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (11146237/16777216:ℚ) (5230267935336,5230267935362) (by decide +kernel)

private def pt120 : CornerPoint qLo qHi := ⟨pw141,pw364,![pw467,pw468,pw469,pw470]⟩

private theorem check_111101010 : CornerCheck form profiles criticalQ box_111101010 :=
  cornerCheck_leaf box_111101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt113 pt117 pt114 pt120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111101011 : RayRectangle := box_11110101.half true true

private def box_1111010110 : RayRectangle := box_111101011.half false false

private def pw471 := cornerPower qLo qHi (118268735/134217728:ℚ) (8183183107741,8183183107755) (by decide +kernel)

private def pw472 := cornerPower qLo qHi (125000897/134217728:ℚ) (8933667908903,8933667908913) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (108223681/134217728:ℚ) (7109281142151,7109281142171) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (83057857/134217728:ℚ) (4673557552493,4673557552520) (by decide +kernel)

private def pt121 : CornerPoint qLo qHi := ⟨pw323,pw364,![pw471,pw472,pw473,pw474]⟩

private def pw475 := cornerPower qLo qHi (121320043/134217728:ℚ) (8520323443335,8520323443348) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (130338197/134217728:ℚ) (9545759140238,9545759140244) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (105172373/134217728:ℚ) (6794217705379,6794217705400) (by decide +kernel)

private def pw478 := cornerPower qLo qHi (88395157/134217728:ℚ) (5158426710350,5158426710376) (by decide +kernel)

private def pt122 : CornerPoint qLo qHi := ⟨pw323,pw347,![pw475,pw476,pw477,pw478]⟩

private theorem check_1111010110 : CornerCheck form profiles criticalQ box_1111010110 :=
  cornerCheck_leaf box_1111010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt117 pt119 pt121 pt122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private def box_1111010111 : RayRectangle := box_111101011.half false true

private def pw479 := cornerPower qLo qHi (30899153/33554432:ℚ) (8775120430915,8775120430926) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (32015407/33554432:ℚ) (9282848114381,9282848114388) (by decide +kernel)

private def pw481 := cornerPower qLo qHi (27821103/33554432:ℚ) (7430581616074,7430581616092) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (23626799/33554432:ℚ) (5735072071605,5735072071630) (by decide +kernel)

private def pt123 : CornerPoint qLo qHi := ⟨pw141,pw347,![pw479,pw480,pw481,pw482]⟩

private theorem check_1111010111 : CornerCheck form profiles criticalQ box_1111010111 :=
  cornerCheck_leaf box_1111010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt121 pt122 pt120 pt123 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_111101011 : CornerCheck form profiles criticalQ box_111101011 :=
  cornerCheck_split box_111101011 false check_1111010110 check_1111010111

private theorem check_11110101 : CornerCheck form profiles criticalQ box_11110101 :=
  cornerCheck_split box_11110101 true check_111101010 check_111101011

private theorem check_1111010 : CornerCheck form profiles criticalQ box_1111010 :=
  cornerCheck_split box_1111010 false check_11110100 check_11110101

private def box_1111011 : RayRectangle := box_111101.half true true

private def box_11110110 : RayRectangle := box_1111011.half false false

private def box_111101100 : RayRectangle := box_11110110.half false false

private def box_1111011000 : RayRectangle := box_111101100.half true false

private def pw483 := cornerPower qLo qHi (119818213/134217728:ℚ) (8353757849507,8353757849520) (by decide +kernel)

private def pw484 := cornerPower qLo qHi (140228635/134217728:ℚ) (10719062471000,10719062471008) (by decide +kernel)

private def pw485 := cornerPower qLo qHi (89896987/134217728:ℚ) (5298023783697,5298023783722) (by decide +kernel)

private def pw486 := cornerPower qLo qHi (81508379/134217728:ℚ) (4536125214372,4536125214399) (by decide +kernel)

private def pt124 : CornerPoint qLo qHi := ⟨pw445,pw389,![pw483,pw484,pw485,pw486]⟩

private theorem check_1111011000 : CornerCheck form profiles criticalQ box_1111011000 :=
  cornerCheck_leaf box_1111011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt101 pt118 pt124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111011001 : RayRectangle := box_111101100.half true true

private def pw487 := cornerPower qLo qHi (122869521/134217728:ℚ) (8693442302422,8693442302433) (by decide +kernel)

private def pw488 := cornerPower qLo qHi (145565935/134217728:ℚ) (11372860818330,11372860818343) (by decide +kernel)

private def pw489 := cornerPower qLo qHi (86845679/134217728:ℚ) (5015847756054,5015847756080) (by decide +kernel)

private def pt125 : CornerPoint qLo qHi := ⟨pw445,pw0,![pw487,pw488,pw489,pw489]⟩

private theorem check_1111011001 : CornerCheck form profiles criticalQ box_1111011001 :=
  cornerCheck_leaf box_1111011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt102 pt124 pt125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap34Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101100 : CornerCheck form profiles criticalQ box_111101100 :=
  cornerCheck_split box_111101100 true check_1111011000 check_1111011001

private def box_111101101 : RayRectangle := box_11110110.half false true

private def box_1111011010 : RayRectangle := box_111101101.half true false

private def pw490 := cornerPower qLo qHi (61047391/67108864:ℚ) (8606722225999,8606722226011) (by decide +kernel)

private def pw491 := cornerPower qLo qHi (68976033/67108864:ℚ) (10444558814989,10444558814995) (by decide +kernel)

private def pw492 := cornerPower qLo qHi (48004513/67108864:ℚ) (5880190726395,5880190726419) (by decide +kernel)

private def pw493 := cornerPower qLo qHi (43810209/67108864:ℚ) (5086952869002,5086952869028) (by decide +kernel)

private def pt126 : CornerPoint qLo qHi := ⟨pw277,pw389,![pw490,pw491,pw492,pw493]⟩

private theorem check_1111011010 : CornerCheck form profiles criticalQ box_1111011010 :=
  cornerCheck_leaf box_1111011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt118 pt124 pt119 pt126 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111011011 : RayRectangle := box_111101101.half true true

private def pw494 := cornerPower qLo qHi (62573045/67108864:ℚ) (8950120292934,8950120292943) (by decide +kernel)

private def pw495 := cornerPower qLo qHi (71644683/67108864:ℚ) (11092243602191,11092243602202) (by decide +kernel)

private def pw496 := cornerPower qLo qHi (46478859/67108864:ℚ) (5586756742929,5586756742954) (by decide +kernel)

private def pt127 : CornerPoint qLo qHi := ⟨pw277,pw0,![pw494,pw495,pw496,pw496]⟩

private theorem check_1111011011 : CornerCheck form profiles criticalQ box_1111011011 :=
  cornerCheck_leaf box_1111011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt124 pt125 pt126 pt127 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap35Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap35) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111101101 : CornerCheck form profiles criticalQ box_111101101 :=
  cornerCheck_split box_111101101 true check_1111011010 check_1111011011

private theorem check_11110110 : CornerCheck form profiles criticalQ box_11110110 :=
  cornerCheck_split box_11110110 false check_111101100 check_111101101

private def box_11110111 : RayRectangle := box_1111011.half false true

private def box_111101110 : RayRectangle := box_11110111.half true false

private def box_1111011100 : RayRectangle := box_111101110.half false false

private def pw497 := cornerPower qLo qHi (124371351/134217728:ℚ) (8862460942104,8862460942115) (by decide +kernel)

private def pw498 := cornerPower qLo qHi (135675497/134217728:ℚ) (10172692389686,10172692389690) (by decide +kernel)

private def pw499 := cornerPower qLo qHi (102121065/134217728:ℚ) (6484456676343,6484456676365) (by decide +kernel)

private def pw500 := cornerPower qLo qHi (93732457/134217728:ℚ) (5660735131271,5660735131296) (by decide +kernel)

private def pt128 : CornerPoint qLo qHi := ⟨pw323,pw389,![pw497,pw498,pw499,pw500]⟩

private theorem check_1111011100 : CornerCheck form profiles criticalQ box_1111011100 :=
  cornerCheck_leaf box_1111011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt119 pt126 pt122 pt128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap24Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111011101 : RayRectangle := box_111101110.half false true

private def pw501 := cornerPower qLo qHi (7915495/8388608:ℚ) (9120952805245,9120952805253) (by decide +kernel)

private def pw502 := cornerPower qLo qHi (8337433/8388608:ℚ) (9903481472957,9903481472960) (by decide +kernel)

private def pw503 := cornerPower qLo qHi (6764569/8388608:ℚ) (7110262263283,7110262263302) (by decide +kernel)

private def pw504 := cornerPower qLo qHi (6240281/8388608:ℚ) (6256837823447,6256837823470) (by decide +kernel)

private def pt129 : CornerPoint qLo qHi := ⟨pw141,pw389,![pw501,pw502,pw503,pw504]⟩

private theorem check_1111011101 : CornerCheck form profiles criticalQ box_1111011101 :=
  cornerCheck_leaf box_1111011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt122 pt128 pt123 pt129 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap26Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private theorem check_111101110 : CornerCheck form profiles criticalQ box_111101110 :=
  cornerCheck_split box_111101110 false check_1111011100 check_1111011101

private def box_111101111 : RayRectangle := box_11110111.half true true

private def pw505 := cornerPower qLo qHi (32424807/33554432:ℚ) (9471693981837,9471693981843) (by decide +kernel)

private def pw506 := cornerPower qLo qHi (34684057/33554432:ℚ) (10538814498629,10538814498636) (by decide +kernel)

private def pw507 := cornerPower qLo qHi (26295449/33554432:ℚ) (6795182549931,6795182549951) (by decide +kernel)

private def pt130 : CornerPoint qLo qHi := ⟨pw141,pw0,![pw505,pw506,pw507,pw507]⟩

private theorem check_111101111 : CornerCheck form profiles criticalQ box_111101111 :=
  cornerCheck_leaf box_111101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt126 pt127 pt129 pt130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11110111 : CornerCheck form profiles criticalQ box_11110111 :=
  cornerCheck_split box_11110111 true check_111101110 check_111101111

private theorem check_1111011 : CornerCheck form profiles criticalQ box_1111011 :=
  cornerCheck_split box_1111011 false check_11110110 check_11110111

private theorem check_111101 : CornerCheck form profiles criticalQ box_111101 :=
  cornerCheck_split box_111101 true check_1111010 check_1111011

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw508 := cornerPower qLo qHi (15062207/16777216:ℚ) (8428963453431,8428963453443) (by decide +kernel)

private def pw509 := cornerPower qLo qHi (12200769/16777216:ℚ) (6035981105306,6035981105329) (by decide +kernel)

private def pw510 := cornerPower qLo qHi (18492225/16777216:ℚ) (11667967552122,11667967552137) (by decide +kernel)

private def pt131 : CornerPoint qLo qHi := ⟨pw0,pw277,![pw508,pw509,pw510,pw509]⟩

private theorem check_1111100 : CornerCheck form profiles criticalQ box_1111100 :=
  cornerCheck_leaf box_1111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt107 pt111 pt108 pt131 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw511 := cornerPower qLo qHi (57972259/67108864:ℚ) (7929764995677,7929764995692) (by decide +kernel)

private def pw512 := cornerPower qLo qHi (51079645/67108864:ℚ) (6488304120139,6488304120161) (by decide +kernel)

private def pw513 := cornerPower qLo qHi (67856861/67108864:ℚ) (10177235327175,10177235327179) (by decide +kernel)

private def pw514 := cornerPower qLo qHi (42691037/67108864:ℚ) (4882530011800,4882530011827) (by decide +kernel)

private def pt132 : CornerPoint qLo qHi := ⟨pw347,pw277,![pw511,pw512,pw513,pw514]⟩

private def pw515 := cornerPower qLo qHi (61023567/67108864:ℚ) (8601399246742,8601399246753) (by decide +kernel)

private def pw516 := cornerPower qLo qHi (56416945/67108864:ℚ) (7595228883284,7595228883301) (by decide +kernel)

private def pw517 := cornerPower qLo qHi (64805553/67108864:ℚ) (9461496163213,9461496163219) (by decide +kernel)

private def pw518 := cornerPower qLo qHi (48028337/67108864:ℚ) (5884816730859,5884816730883) (by decide +kernel)

private def pt133 : CornerPoint qLo qHi := ⟨pw347,pw141,![pw515,pw516,pw517,pw518]⟩

private theorem check_11111010 : CornerCheck form profiles criticalQ box_11111010 :=
  cornerCheck_leaf box_11111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt111 pt114 pt132 pt133 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw519 := cornerPower qLo qHi (7912517/8388608:ℚ) (9115514569622,9115514569630) (by decide +kernel)

private def pw520 := cornerPower qLo qHi (6767547/8388608:ℚ) (7115224129916,7115224129935) (by decide +kernel)

private def pw521 := cornerPower qLo qHi (8864699/8388608:ℚ) (10914354086250,10914354086260) (by decide +kernel)

private def pt134 : CornerPoint qLo qHi := ⟨pw0,pw141,![pw519,pw520,pw521,pw520]⟩

private theorem check_11111011 : CornerCheck form profiles criticalQ box_11111011 :=
  cornerCheck_leaf box_11111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt132 pt133 pt131 pt134 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_1111101 : CornerCheck form profiles criticalQ box_1111101 :=
  cornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : CornerCheck form profiles criticalQ box_111110 :=
  cornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def box_111111000 : RayRectangle := box_11111100.half false false

private def pw522 := cornerPower qLo qHi (119770565/134217728:ℚ) (8348493166912,8348493166926) (by decide +kernel)

private def pw523 := cornerPower qLo qHi (115110459/134217728:ℚ) (7839543456362,7839543456378) (by decide +kernel)

private def pw524 := cornerPower qLo qHi (123499067/134217728:ℚ) (8764146297082,8764146297093) (by decide +kernel)

private def pw525 := cornerPower qLo qHi (89944635/134217728:ℚ) (5302475215771,5302475215797) (by decide +kernel)

private def pt135 : CornerPoint qLo qHi := ⟨pw364,pw141,![pw522,pw523,pw524,pw525]⟩

private def pw526 := cornerPower qLo qHi (125873181/134217728:ℚ) (9032677715527,9032677715536) (by decide +kernel)

private def pw527 := cornerPower qLo qHi (125785059/134217728:ℚ) (9022657023855,9022657023865) (by decide +kernel)

private def pw528 := cornerPower qLo qHi (117396451/134217728:ℚ) (8087729929696,8087729929711) (by decide +kernel)

private def pw529 := cornerPower qLo qHi (100619235/134217728:ℚ) (6333961662428,6333961662450) (by decide +kernel)

private def pt136 : CornerPoint qLo qHi := ⟨pw364,pw347,![pw526,pw527,pw528,pw529]⟩

private theorem check_111111000 : CornerCheck form profiles criticalQ box_111111000 :=
  cornerCheck_leaf box_111111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt114 pt123 pt135 pt136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap30Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private def box_111111001 : RayRectangle := box_11111100.half false true

private def pw530 := cornerPower qLo qHi (64074875/67108864:ℚ) (9292974464825,9292974464832) (by decide +kernel)

private def pw531 := cornerPower qLo qHi (61754245/67108864:ℚ) (8765206194456,8765206194467) (by decide +kernel)

private def pw532 := cornerPower qLo qHi (53365637/67108864:ℚ) (6954523860444,6954523860464) (by decide +kernel)

private def pt137 : CornerPoint qLo qHi := ⟨pw347,pw347,![pw530,pw531,pw531,pw532]⟩

private theorem check_111111001 : CornerCheck form profiles criticalQ box_111111001 :=
  cornerCheck_leaf box_111111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt135 pt136 pt133 pt137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap31Cap) (ey:=gap28Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel)

private theorem check_11111100 : CornerCheck form profiles criticalQ box_11111100 :=
  cornerCheck_split box_11111100 false check_111111000 check_111111001

private def box_11111101 : RayRectangle := box_1111110.half true true

private def box_111111010 : RayRectangle := box_11111101.half true false

private def pw533 := cornerPower qLo qHi (65600529/67108864:ℚ) (9646113889073,9646113889078) (by decide +kernel)

private def pw534 := cornerPower qLo qHi (64422895/67108864:ℚ) (9373101491321,9373101491328) (by decide +kernel)

private def pw535 := cornerPower qLo qHi (60228591/67108864:ℚ) (8424476536585,8424476536598) (by decide +kernel)

private def pw536 := cornerPower qLo qHi (56034287/67108864:ℚ) (7513740093940,7513740093957) (by decide +kernel)

private def pt138 : CornerPoint qLo qHi := ⟨pw347,pw389,![pw533,pw534,pw535,pw536]⟩

private theorem check_111111010 : CornerCheck form profiles criticalQ box_111111010 :=
  cornerCheck_leaf box_111111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt123 pt129 pt137 pt138 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_111111011 : RayRectangle := box_11111101.half true true

private def pw537 := cornerPower qLo qHi (67126183/67108864:ℚ) (10004090672349,10004090672352) (by decide +kernel)

private def pw538 := cornerPower qLo qHi (67091545/67108864:ℚ) (9995909945142,9995909945145) (by decide +kernel)

private def pw539 := cornerPower qLo qHi (58702937/67108864:ℚ) (8088758869696,8088758869711) (by decide +kernel)

private def pt139 : CornerPoint qLo qHi := ⟨pw347,pw0,![pw537,pw538,pw539,pw539]⟩

private theorem check_111111011 : CornerCheck form profiles criticalQ box_111111011 :=
  cornerCheck_leaf box_111111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt129 pt130 pt138 pt139 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap28Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_11111101 : CornerCheck form profiles criticalQ box_11111101 :=
  cornerCheck_split box_11111101 true check_111111010 check_111111011

private theorem check_1111110 : CornerCheck form profiles criticalQ box_1111110 :=
  cornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def box_111111100 : RayRectangle := box_11111110.half true false

private def pw540 := cornerPower qLo qHi (62549221/67108864:ℚ) (8944719881017,8944719881027) (by decide +kernel)

private def pw541 := cornerPower qLo qHi (59085595/67108864:ℚ) (8172488335696,8172488335710) (by decide +kernel)

private def pw542 := cornerPower qLo qHi (63279899/67108864:ℚ) (9110896068464,9110896068473) (by decide +kernel)

private def pw543 := cornerPower qLo qHi (50696987/67108864:ℚ) (6411433656318,6411433656340) (by decide +kernel)

private def pt140 : CornerPoint qLo qHi := ⟨pw347,pw364,![pw540,pw541,pw542,pw543]⟩

private def pw544 := cornerPower qLo qHi (32412895/33554432:ℚ) (9466179467566,9466179467573) (by decide +kernel)

private def pw545 := cornerPower qLo qHi (28404513/33554432:ℚ) (7679060360781,7679060360798) (by decide +kernel)

private def pw546 := cornerPower qLo qHi (34695969/33554432:ℚ) (10544551819854,10544551819861) (by decide +kernel)

private def pt141 : CornerPoint qLo qHi := ⟨pw0,pw364,![pw544,pw545,pw546,pw545]⟩

private theorem check_111111100 : CornerCheck form profiles criticalQ box_111111100 :=
  cornerCheck_leaf box_111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt133 pt140 pt134 pt141 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap30Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel)

private def box_111111101 : RayRectangle := box_11111110.half true true

private def pw547 := cornerPower qLo qHi (16587861/16777216:ℚ) (9821705638322,9821705638327) (by decide +kernel)

private def pw548 := cornerPower qLo qHi (14869419/16777216:ℚ) (8258609283002,8258609283016) (by decide +kernel)

private def pw549 := cornerPower qLo qHi (16966571/16777216:ℚ) (10179475398632,10179475398636) (by decide +kernel)

private def pt142 : CornerPoint qLo qHi := ⟨pw0,pw347,![pw547,pw548,pw549,pw548]⟩

private theorem check_111111101 : CornerCheck form profiles criticalQ box_111111101 :=
  cornerCheck_leaf box_111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt140 pt137 pt141 pt142 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap29Cap) (ey:=gap31Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel)

private theorem check_11111110 : CornerCheck form profiles criticalQ box_11111110 :=
  cornerCheck_split box_11111110 true check_111111100 check_111111101

private def box_11111111 : RayRectangle := box_1111111.half true true

private def box_111111110 : RayRectangle := box_11111111.half false false

private def box_1111111100 : RayRectangle := box_111111110.half true false

private def pw550 := cornerPower qLo qHi (130426319/134217728:ℚ) (9555990372971,9555990372977) (by decide +kernel)

private def pw551 := cornerPower qLo qHi (121231921/134217728:ℚ) (8510516479377,8510516479389) (by decide +kernel)

private def pw552 := cornerPower qLo qHi (129620529/134217728:ℚ) (9462586435613,9462586435620) (by decide +kernel)

private def pw553 := cornerPower qLo qHi (112843313/134217728:ℚ) (7596234239796,7596234239813) (by decide +kernel)

private def pt143 : CornerPoint qLo qHi := ⟨pw389,pw347,![pw550,pw551,pw552,pw553]⟩

private def pw554 := cornerPower qLo qHi (133477627/134217728:ℚ) (9912743343028,9912743343032) (by decide +kernel)

private def pw555 := cornerPower qLo qHi (126569221/134217728:ℚ) (9111971252876,9111971252885) (by decide +kernel)

private def pw556 := cornerPower qLo qHi (118180613/134217728:ℚ) (8173521242199,8173521242213) (by decide +kernel)

private def pt144 : CornerPoint qLo qHi := ⟨pw389,pw389,![pw554,pw555,pw555,pw556]⟩

private theorem check_1111111100 : CornerCheck form profiles criticalQ box_1111111100 :=
  cornerCheck_leaf box_1111111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt137 pt138 pt143 pt144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111101 : RayRectangle := box_111111110.half true true

private def pw557 := cornerPower qLo qHi (136528935/134217728:ℚ) (10274299252734,10274299252739) (by decide +kernel)

private def pw558 := cornerPower qLo qHi (131906521/134217728:ℚ) (9728449978331,9728449978336) (by decide +kernel)

private def pw559 := cornerPower qLo qHi (123517913/134217728:ℚ) (8766266139134,8766266139145) (by decide +kernel)

private def pt145 : CornerPoint qLo qHi := ⟨pw389,pw0,![pw557,pw558,pw559,pw559]⟩

private theorem check_1111111101 : CornerCheck form profiles criticalQ box_1111111101 :=
  cornerCheck_leaf box_1111111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt138 pt139 pt144 pt145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap32Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

private theorem check_111111110 : CornerCheck form profiles criticalQ box_111111110 :=
  cornerCheck_split box_111111110 true check_1111111100 check_1111111101

private def box_111111111 : RayRectangle := box_11111111.half false true

private def box_1111111110 : RayRectangle := box_111111111.half true false

private def pw560 := cornerPower qLo qHi (33938549/33554432:ℚ) (10182046368123,10182046368127) (by decide +kernel)

private def pw561 := cornerPower qLo qHi (31073163/33554432:ℚ) (8853574215973,8853574215983) (by decide +kernel)

private def pw562 := cornerPower qLo qHi (33170315/33554432:ℚ) (9819168634108,9819168634112) (by decide +kernel)

private def pt146 : CornerPoint qLo qHi := ⟨pw0,pw389,![pw560,pw561,pw562,pw561]⟩

private theorem check_1111111110 : CornerCheck form profiles criticalQ box_1111111110 :=
  cornerCheck_leaf box_1111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt143 pt144 pt142 pt146 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap32Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel)

private def box_1111111111 : RayRectangle := box_111111111.half true true

private def pw563 := cornerPower qLo qHi (542209/524288:ℚ) (10547156439187,10547156439194) (by decide +kernel)

private def pw564 := cornerPower qLo qHi (506367/524288:ℚ) (9463676754378,9463676754385) (by decide +kernel)

private def pt147 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw563,pw564,pw564,pw564]⟩

private theorem check_1111111111 : CornerCheck form profiles criticalQ box_1111111111 :=
  cornerCheck_leaf box_1111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt144 pt145 pt146 pt147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap33Cap) (ey:=gap33Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel)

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

def weights : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)], ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)], ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)], ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)], ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)], ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)], ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)], ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)], ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox010Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(39/100:ℚ), (6/25:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (4/25:ℚ), (4/25:ℚ)], ![(39/100:ℚ), (29/100:ℚ), (37/200:ℚ), (27/200:ℚ)], ![(87/200:ℚ), (29/100:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(89/200:ℚ), (37/200:ℚ), (37/200:ℚ), (37/200:ℚ)], ![(49/100:ℚ), (17/100:ℚ), (17/100:ℚ), (17/100:ℚ)], ![(49/100:ℚ), (37/200:ℚ), (37/200:ℚ), (7/50:ℚ)], ![(49/100:ℚ), (47/200:ℚ), (37/200:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (11/100:ℚ), (11/100:ℚ)], ![(49/100:ℚ), (29/100:ℚ), (13/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(333333333/1000000000:ℚ), (333333333/1000000000:ℚ), (166666667/500000000:ℚ)], ![(283191787/1000000000:ℚ), (90409671/250000000:ℚ), (355169529/1000000000:ℚ)], ![(70538159/250000000:ℚ), (70261097/200000000:ℚ), (366541879/1000000000:ℚ)], ![(7963023/31250000:ℚ), (68750313/200000000:ℚ), (401431699/1000000000:ℚ)], ![(8468199/25000000:ℚ), (331186827/1000000000:ℚ), (330085213/1000000000:ℚ)], ![(333703469/1000000000:ℚ), (66651893/200000000:ℚ), (166518533/500000000:ℚ)], ![(9970243/31250000:ℚ), (159139833/500000000:ℚ), (181336279/500000000:ℚ)], ![(269297201/1000000000:ℚ), (318309173/1000000000:ℚ), (206196813/500000000:ℚ)], ![(8636927/40000000:ℚ), (391278767/1000000000:ℚ), (196399029/500000000:ℚ)], ![(13486489/62500000:ℚ), (186153871/500000000:ℚ), (205954217/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q := by
  intro x y hx hy
  refine ⟨cornerShift 2 HlawkaCompactBox010Chart2.center x y,?_⟩
  intro j
  have H := HlawkaCompactBox010Chart2.verified x y hx hy j
  fin_cases j <;> exact H


#print axioms solution

