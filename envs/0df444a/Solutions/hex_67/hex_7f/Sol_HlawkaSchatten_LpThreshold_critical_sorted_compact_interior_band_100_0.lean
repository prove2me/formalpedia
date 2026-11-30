-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_sorted_compact_interior_band_100_0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T14:18:58.230497+00:00
-- url     : https://prove2.me/submissions/98d0b96d-3b81-4bd3-8add-11837459e9a1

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

namespace HlawkaCompactBox1000Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(2106991/4194304:ℚ), (-484131/4194304:ℚ), (891/8192:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)],
  cornerProfileOf 0 ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)] ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)],
  cornerProfileOf 0 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)],
  cornerProfileOf 0 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)],
  cornerProfileOf 0 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]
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

private def pw1 := cornerPower qLo qHi (3164617/4194304:ℚ) (6398787271623,6398787271645) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (5223991/4194304:ℚ) (14161664835374,14161664835410) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (2230089/4194304:ℚ) (3674388038146,3674388038173) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (4061367/4194304:ℚ) (9502329139021,9502329139027) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (4327241/4194304:ℚ) (10506984948465,10506984948472) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (7980033/16777216:ℚ) (3079700587674,3079700587702) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (17185791/16777216:ℚ) (10388725514246,10388725514252) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16368641/16777216:ℚ) (9616773228622,9616773228628) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (4241921/16777216:ℚ) (1131170423145,1131170423164) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (12535295/16777216:ℚ) (6300383531952,6300383531975) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (12630529/16777216:ℚ) (6376417279061,6376417279083) (by decide +kernel)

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

private def pw16 := cornerPower qLo qHi (1650799/8388608:ℚ) (760367043173,760367043190) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6737809/8388608:ℚ) (7065732792680,7065732792699) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (10039407/8388608:ℚ) (13294005653148,13294005653176) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw16,pw17,pw16,pw18]⟩

private def pw19 := cornerPower qLo qHi (218257/8388608:ℚ) (30780488041,30780488045) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (4412561/8388608:ℚ) (3612407747400,3612407747428) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (3976047/8388608:ℚ) (3062628426894,3062628426921) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (8170351/8388608:ℚ) (9590769855690,9590769855695) (by decide +kernel)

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

private def pw23 := cornerPower qLo qHi (1762825/4194304:ℚ) (2531277456520,2531277456546) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (3480055/4194304:ℚ) (7438768993723,7438768993741) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (4908553/4194304:ℚ) (12830475845045,12830475845069) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw23,pw24,pw25,pw23]⟩

private def pw26 := cornerPower qLo qHi (2372865/16777216:ℚ) (450462426512,450462426525) (by decide +kernel)

private def pw27 := cornerPower qLo qHi (10210047/16777216:ℚ) (4551305869758,4551305869785) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (14955777/16777216:ℚ) (8334759472848,8334759472861) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (10761473/16777216:ℚ) (4947010970340,4947010970366) (by decide +kernel)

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

private def pw32 := cornerPower qLo qHi (1295561/4194304:ℚ) (1553634659183,1553634659205) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2898743/4194304:ℚ) (5567913284678,5567913284703) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (5489865/4194304:ℚ) (15320922171093,15320922171140) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw32,pw33,pw34,pw32]⟩

private def pw35 := cornerPower qLo qHi (503809/16777216:ℚ) (38633810150,38633810154) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (7884799/16777216:ℚ) (3021651719678,3021651719705) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (17281025/16777216:ℚ) (10480117170033,10480117170040) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (8892417/16777216:ℚ) (3656164425170,3656164425198) (by decide +kernel)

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

private def pw39 := cornerPower qLo qHi (3805407/33554432:ℚ) (317437065247,317437065258) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (21360417/33554432:ℚ) (4887932432368,4887932432394) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20582623/33554432:ℚ) (4608854748778,4608854748805) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (28971231/33554432:ℚ) (7923305980161,7923305980177) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw39,pw40,pw41,pw42]⟩

private def pw43 := cornerPower qLo qHi (67295/33554432:ℚ) (529834604,529834607) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (16709921/33554432:ℚ) (3312166760048,3312166760076) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (25233119/33554432:ℚ) (6365243128722,6365243128744) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw43,pw44,pw45,pw45]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw46 := cornerPower qLo qHi (1152785/8388608:ℚ) (430382805682,430382805694) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (3249937/8388608:ℚ) (2224788517130,2224788517155) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (5138671/8388608:ℚ) (4598943014229,4598943014256) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (7235823/8388608:ℚ) (7911198694284,7911198694299) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw46,pw47,pw48,pw49]⟩

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_leaf box_001101 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def pw50 := cornerPower qLo qHi (3670817/33554432:ℚ) (299827450599,299827450609) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (12059425/33554432:ℚ) (1975175771998,1975175772023) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (29883615/33554432:ℚ) (8322423731175,8322423731188) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (21495007/33554432:ℚ) (4936836634787,4936836634813) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw50,pw51,pw52,pw53]⟩

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_leaf box_001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt9 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw54 := cornerPower qLo qHi (1801761/33554432:ℚ) (97054143566,97054143572) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (14384673/33554432:ℚ) (2611991179208,2611991179234) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (27558367/33554432:ℚ) (7319668162642,7319668162661) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (23364063/33554432:ℚ) (5634319636895,5634319636920) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw54,pw55,pw56,pw57]⟩

private def pw58 := cornerPower qLo qHi (4543845/67108864:ℚ) (140156740618,140156740625) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (29709669/67108864:ℚ) (2748591398505,2748591398532) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (45787803/67108864:ℚ) (5455675697664,5455675697689) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (54176411/67108864:ℚ) (7122731630312,7122731630331) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw58,pw59,pw60,pw61]⟩

private def pw62 := cornerPower qLo qHi (8281957/67108864:ℚ) (362934882982,362934882993) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (25059173/67108864:ℚ) (2098612210056,2098612210082) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (50438299/67108864:ℚ) (6359658766490,6359658766512) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw62,pw63,pw64,pw64]⟩

private def pw65 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw66.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt14 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw67 := cornerPower qLo qHi (1620049/8388608:ℚ) (738040861324,738040861340) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (2668625/8388608:ℚ) (1627930752906,1627930752929) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (5719983/8388608:ℚ) (5450400350209,5450400350234) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (6768559/8388608:ℚ) (7116910588973,7116910588993) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw67,pw68,pw69,pw70]⟩

private def gap5Cap : ℚ := pw65.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_leaf box_00111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw71 := cornerPower qLo qHi (12020069/67108864:ℚ) (654989621596,654989621611) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (20408677/67108864:ℚ) (1515757777933,1515757777956) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (55088795/67108864:ℚ) (7313788216220,7313788216238) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (46700187/67108864:ℚ) (5628981164452,5628981164477) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw71,pw72,pw73,pw74]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt16 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw75 := cornerPower qLo qHi (10151013/67108864:ℚ) (501074165444,501074165457) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (22733925/67108864:ℚ) (1798458693909,1798458693933) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (52763547/67108864:ℚ) (6830573336194,6830573336214) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (48569243/67108864:ℚ) (5990207404706,5990207404730) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw75,pw76,pw77,pw78]⟩

private def pw79 := cornerPower qLo qHi (1853681/8388608:ℚ) (913716709848,913716709866) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (2377969/8388608:ℚ) (1355997370677,1355997370698) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (6010639/8388608:ℚ) (5895846378353,5895846378377) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (6534927/8388608:ℚ) (6731504626392,6731504626413) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw15,pw65,![pw79,pw80,pw81,pw82]⟩

private def pw83 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw84 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw84.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_leaf box_001111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt19 pt17 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw85 := cornerPower qLo qHi (24980461/134217728:ℚ) (696057999793,696057999808) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (41757677/134217728:ℚ) (1571474848577,1571474848599) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (100848659/134217728:ℚ) (6356867263791,6356867263813) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw85,pw86,pw87,pw87]⟩

private def pw88 := cornerPower qLo qHi (28718573/134217728:ℚ) (868229572733,868229572750) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (37107181/134217728:ℚ) (1303266236241,1303266236262) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (105499155/134217728:ℚ) (6827707249016,6827707249036) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (97110547/134217728:ℚ) (5987476894268,5987476894291) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw88,pw89,pw90,pw91]⟩

private def gap7Cap : ℚ := pw83.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt18 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw92 := cornerPower qLo qHi (26849517/134217728:ℚ) (780390294711,780390294727) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (39432429/134217728:ℚ) (1435056924582,1435056924604) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (103173907/134217728:ℚ) (6590735367960,6590735367981) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (98979603/134217728:ℚ) (6171151975956,6171151975979) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (1970497/8388608:ℚ) (1006648168082,1006648168101) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (2232641/8388608:ℚ) (1227018230101,1227018230121) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (6155967/8388608:ℚ) (6123379224590,6123379224614) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (6418111/8388608:ℚ) (6541785779612,6541785779633) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw101 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw101.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt21 pt23 pt20 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def pw102 := cornerPower qLo qHi (2087313/8388608:ℚ) (1102860221145,1102860221164) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (6301295/8388608:ℚ) (6354076213438,6354076213461) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw102,pw102,pw103,pw103]⟩

private def gap9Cap : ℚ := pw100.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_leaf box_00111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt22 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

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

private def pw104 := cornerPower qLo qHi (1376837/16777216:ℚ) (190102789896,190102789904) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (9765445/16777216:ℚ) (4241208851653,4241208851680) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (23788987/16777216:ℚ) (17392786145730,17392786145798) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw104,pw105,pw104,pw106]⟩

private def pw107 := cornerPower qLo qHi (5114949/16777216:ℚ) (1521779687520,1521779687542) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (3273659/16777216:ℚ) (750193987033,750193987049) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (20050875/16777216:ℚ) (13264698688978,13264698689006) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw107,pw107,pw108,pw109]⟩

private def gap10Cap : ℚ := pw13.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_leaf box_0100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt5 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_0101 : RayRectangle := box_010.half false true

private def pw110 := cornerPower qLo qHi (756909/2097152:ℚ) (1988462507281,1988462507305) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (3437395/2097152:ℚ) (21884277384187,21884277384305) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw110,pw110,pw110,pw111]⟩

private def pw112 := cornerPower qLo qHi (1224173/2097152:ℚ) (4260457072280,4260457072308) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (175597/2097152:ℚ) (196253122764,196253122772) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2970131/2097152:ℚ) (17360421278845,17360421278912) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw112,pw113,pw113,pw114]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def box_0110 : RayRectangle := box_011.half false false

private def box_01100 : RayRectangle := box_0110.half true false

private def box_011000 : RayRectangle := box_01100.half false false

private def pw115 := cornerPower qLo qHi (5551463/33554432:ℚ) (577565880132,577565880146) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (13940071/33554432:ℚ) (2485196478811,2485196478837) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (11225753/33554432:ℚ) (1763176518213,1763176518237) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (36391577/33554432:ℚ) (11372907007283,11372907007296) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw115,pw116,pw117,pw118]⟩

private def pw119 := cornerPower qLo qHi (9289575/33554432:ℚ) (1306113000085,1306113000106) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (15876249/33554432:ℚ) (3054105487429,3054105487456) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (32653465/33554432:ℚ) (9577777915994,9577777916000) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw119,pw119,pw120,pw121]⟩

private def gap12Cap : ℚ := pw30.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_uniform pw30 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_leaf box_011000 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt12 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_011001 : RayRectangle := box_01100.half false true

private def pw122 := cornerPower qLo qHi (6984005/16777216:ℚ) (2493095622798,2493095622824) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (2789701/16777216:ℚ) (582179717555,582179717569) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (5598907/16777216:ℚ) (1756226374300,1756226374323) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (18181819/16777216:ℚ) (11359071250453,11359071250466) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw122,pw123,pw124,pw125]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw31.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw31 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt31 pt27 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 false check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half true true

private def box_011010 : RayRectangle := box_01101.half false false

private def box_0110100 : RayRectangle := box_011010.half true false

private def box_01101000 : RayRectangle := box_0110100.half false false

private def pw126 := cornerPower qLo qHi (13900715/67108864:ℚ) (824695043310,824695043327) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (22289323/67108864:ℚ) (1743032079632,1743032079656) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (36430933/67108864:ℚ) (3797469051404,3797469051431) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (61596757/67108864:ℚ) (8729803394946,8729803394957) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (17638827/67108864:ℚ) (1202901636032,1202901636052) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (41081429/67108864:ℚ) (4593990100853,4593990100880) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (57858645/67108864:ℚ) (7905147614161,7905147614177) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw130,pw130,pw131,pw132]⟩

private def gap14Cap : ℚ := pw65.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw65 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_leaf box_01101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt17 pt33 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_01101001 : RayRectangle := box_0110100.half false true

private def pw133 := cornerPower qLo qHi (11158631/33554432:ℚ) (1746496236216,1746496236240) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (6964327/33554432:ℚ) (827323744679,827323744696) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (18201497/33554432:ℚ) (3792854214435,3792854214463) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (30784409/33554432:ℚ) (8723528321083,8723528321094) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw133,pw134,pw135,pw136]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw66.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw66 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt34 pt31 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 false check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half true true

private def box_01101010 : RayRectangle := box_0110101.half false false

private def box_011010100 : RayRectangle := box_01101010.half true false

private def pw137 := cornerPower qLo qHi (19507883/67108864:ℚ) (1411097671030,1411097671051) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (15313579/67108864:ℚ) (961445158588,961445158606) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (43406677/67108864:ℚ) (5012889018993,5012889019019) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (55989589/67108864:ℚ) (7504242621261,7504242621278) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw137,pw138,pw139,pw140]⟩

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_leaf box_011010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt20 pt34 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_011010101 : RayRectangle := box_01101010.half true true

private def box_0110101010 : RayRectangle := box_011010101.half false false

private def box_01101010100 : RayRectangle := box_0110101010.half true false

private def pw141 := cornerPower qLo qHi (34337331/134217728:ℚ) (1152480257959,1152480257979) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (91491789/134217728:ℚ) (5447763382865,5447763382890) (by decide +kernel)

private def pw143 := cornerPower qLo qHi (108269005/134217728:ℚ) (7114000727028,7114000727047) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw141,pw141,pw142,pw143]⟩

private def pw144 := cornerPower qLo qHi (36206387/134217728:ℚ) (1253479392328,1253479392349) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32012083/134217728:ℚ) (1031257842986,1031257843004) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (93817037/134217728:ℚ) (5668833249184,5668833249208) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (106399949/134217728:ℚ) (6920337391864,6920337391884) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw144,pw145,pw146,pw147]⟩

private def gap16Cap : ℚ := pw83.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw83 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt24 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap8Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half true true

private def pw148 := cornerPower qLo qHi (38075443/134217728:ℚ) (1357575911367,1357575911388) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (29686835/134217728:ℚ) (915081312026,915081312044) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (96142285/134217728:ℚ) (5893131824416,5893131824440) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (104530893/134217728:ℚ) (6728653953864,6728653953885) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw65,pw15,![pw148,pw149,pw150,pw151]⟩

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_leaf box_01101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt25 pt38 pt39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap9Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel)

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 true check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half false true

private def pw152 := cornerPower qLo qHi (21376939/67108864:ℚ) (1631308712185,1631308712208) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (12988331/67108864:ℚ) (740564143252,740564143268) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (45731925/67108864:ℚ) (5445126886523,5445126886548) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (54120533/67108864:ℚ) (7111091304295,7111091304314) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw30,pw15,![pw152,pw153,pw154,pw155]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw84.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw84 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt39 pt36 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 false check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 true check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half false true

private def pw156 := cornerPower qLo qHi (13027687/33554432:ℚ) (2232371786452,2232371786477) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (4639079/33554432:ℚ) (434523229182,434523229194) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (20526745/33554432:ℚ) (4589039157484,4589039157511) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (28915353/33554432:ℚ) (7899098243039,7899098243054) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw156,pw157,pw158,pw159]⟩

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_leaf box_01101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt40 pt35 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 false check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 true check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half false true

private def pw160 := cornerPower qLo qHi (8853061/16777216:ℚ) (3630550687641,3630550687668) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (464453/16777216:ℚ) (33960970283,33960970287) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (7924155/16777216:ℚ) (3045591317104,3045591317131) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (16312763/16777216:ℚ) (9564792477220,9564792477226) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw160,pw161,pw162,pw163]⟩

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_leaf box_011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt41 pt32 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 false check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 true check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half false true

private def pw164 := cornerPower qLo qHi (1691437/2097152:ℚ) (7112226529844,7112226529863) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (405715/2097152:ℚ) (740071592269,740071592285) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (2502867/2097152:ℚ) (13235415602893,13235415602921) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw164,pw165,pw165,pw166]⟩

private theorem check_0111 : CornerCheck form profiles criticalQ box_0111 :=
  cornerCheck_leaf box_0111 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt42 pt29 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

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

private def pw167 := cornerPower qLo qHi (828297/4194304:ℚ) (764601980416,764601980432) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (2317431/4194304:ℚ) (3905076178284,3905076178312) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (6071177/4194304:ℚ) (17970723667626,17970723667700) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw167,pw168,pw169,pw167]⟩

private def pw170 := cornerPower qLo qHi (1365247/16777216:ℚ) (187572696463,187572696471) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (5559551/16777216:ℚ) (1736700408714,1736700408738) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (19606273/16777216:ℚ) (12801550515684,12801550515708) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (7023361/16777216:ℚ) (2515399429261,2515399429287) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw170,pw171,pw172,pw173]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt44 pt9 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw174 := cornerPower qLo qHi (361033/4194304:ℚ) (205038694922,205038694930) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1736119/4194304:ℚ) (2470767659403,2470767659429) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (6652489/4194304:ℚ) (20773345336181,20773345336286) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw174,pw175,pw176,pw174]⟩

private def pw177 := cornerPower qLo qHi (3234303/16777216:ℚ) (735949796997,735949797013) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (21931521/16777216:ℚ) (15290038321442,15290038321489) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5154305/16777216:ℚ) (1540379802950,1540379802972) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw177,pw177,pw178,pw179]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt46 pt45 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw180 := cornerPower qLo qHi (7408929/33554432:ℚ) (912585118256,912585118273) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (34534111/33554432:ℚ) (10466692803923,10466692803929) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (17756895/33554432:ℚ) (3647065164294,3647065164321) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw180,pw180,pw181,pw182]⟩

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_leaf box_100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt45 pt13 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_100101 : RayRectangle := box_10010.half false true

private def box_1001010 : RayRectangle := box_100101.half true false

private def box_10010100 : RayRectangle := box_1001010.half false false

private def pw183 := cornerPower qLo qHi (5539873/33554432:ℚ) (575655889845,575655889859) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (9734177/33554432:ℚ) (1406568442693,1406568442715) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (32208863/33554432:ℚ) (9371909540288,9371909540295) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (19625951/33554432:ℚ) (4273973566190,4273973566217) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw183,pw184,pw185,pw186]⟩

private def pw187 := cornerPower qLo qHi (15758181/67108864:ℚ) (1006061709057,1006061709075) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (59739291/67108864:ℚ) (8316258389377,8316258389391) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (42962075/67108864:ℚ) (4931752366586,4931752366613) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw187,pw187,pw188,pw189]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt49 pt18 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half false true

private def box_100101010 : RayRectangle := box_10010101.half true false

private def box_1001010100 : RayRectangle := box_100101010.half false false

private def pw190 := cornerPower qLo qHi (13889125/67108864:ℚ) (823605479325,823605479342) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (18083429/67108864:ℚ) (1251311048712,1251311048733) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (57414043/67108864:ℚ) (7809085109181,7809085109197) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (44831131/67108864:ℚ) (5276115154884,5276115154910) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (32456685/134217728:ℚ) (1054050815577,1054050815596) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (110149651/134217728:ℚ) (7310848897043,7310848897061) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (93372435/134217728:ℚ) (5626312628676,5626312628701) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw194,pw194,pw195,pw196]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt51 pt22 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half false true

private def box_10010101010 : RayRectangle := box_1001010101.half true false

private def pw197 := cornerPower qLo qHi (30587629/134217728:ℚ) (959479135406,959479135424) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (34781933/134217728:ℚ) (1176221095550,1176221095570) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (107824403/134217728:ℚ) (7067754326296,7067754326315) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (95241491/134217728:ℚ) (5805858226662,5805858226687) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (2204129/8388608:ℚ) (1202275323486,1202275323506) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1941985/8388608:ℚ) (983660070234,983660070253) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (6446623/8388608:ℚ) (6587906846704,6587906846726) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (6184479/8388608:ℚ) (6168391305765,6168391305788) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw15,pw83,![pw201,pw202,pw203,pw204]⟩

private def gap18Cap : ℚ := pw100.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_uniform pw100 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_leaf box_10010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt53 pt25 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_10010101011 : RayRectangle := box_1001010101.half true true

private def pw205 := cornerPower qLo qHi (2320945/8388608:ℚ) (1304821845966,1304821845986) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (1796657/8388608:ℚ) (869568710035,869568710052) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (6591951/8388608:ℚ) (6824841605800,6824841605820) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (6067663/8388608:ℚ) (5984746843323,5984746843347) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw15,pw65,![pw205,pw206,pw207,pw208]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw101.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw101 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt52 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 true check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 false check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half true true

private def box_1001010110 : RayRectangle := box_100101011.half false false

private def pw209 := cornerPower qLo qHi (36194797/134217728:ℚ) (1252843485085,1252843485105) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (27806189/134217728:ℚ) (824918803431,824918803448) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (114800147/134217728:ℚ) (7806073830350,7806073830366) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (89634323/134217728:ℚ) (5273509632313,5273509632339) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw65,pw30,![pw209,pw210,pw211,pw212]⟩

private theorem check_1001010110 : CornerCheck form profiles criticalQ box_1001010110 :=
  cornerCheck_leaf box_1001010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt50 pt52 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1001010111 : RayRectangle := box_100101011.half false true

private def pw213 := cornerPower qLo qHi (2554577/8388608:ℚ) (1519047950115,1519047950137) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (1506001/8388608:ℚ) (657404261422,657404261437) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (6882607/8388608:ℚ) (7307910013950,7307910013968) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (5834031/8388608:ℚ) (5623644559942,5623644559966) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw15,pw30,![pw213,pw214,pw215,pw216]⟩

private theorem check_1001010111 : CornerCheck form profiles criticalQ box_1001010111 :=
  cornerCheck_leaf box_1001010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_split box_100101011 false check_1001010110 check_1001010111

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 true check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 false check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half true true

private def box_10010110 : RayRectangle := box_1001011.half false false

private def pw217 := cornerPower qLo qHi (19496293/67108864:ℚ) (1409769133336,1409769133358) (by decide +kernel)

private def pw218 := cornerPower qLo qHi (11107685/67108864:ℚ) (577958302017,577958302031) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (64389787/67108864:ℚ) (9365467885475,9365467885482) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (39223963/67108864:ℚ) (4269152861328,4269152861355) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw217,pw218,pw219,pw220]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt48 pt50 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half false true

private def box_100101110 : RayRectangle := box_10010111.half false false

private def pw221 := cornerPower qLo qHi (43671021/134217728:ℚ) (1687120387450,1687120387473) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (18505197/134217728:ℚ) (432627517084,432627517096) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (124101139/134217728:ℚ) (8831962232701,8831962232711) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (82158099/134217728:ℚ) (4593568363705,4593568363732) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw221,pw222,pw223,pw224]⟩

private theorem check_100101110 : CornerCheck form profiles criticalQ box_100101110 :=
  cornerCheck_leaf box_100101110 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt58 pt56 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_100101111 : RayRectangle := box_10010111.half false true

private def pw225 := cornerPower qLo qHi (3021841/8388608:ℚ) (1982433540110,1982433540134) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (924689/8388608:ℚ) (303452410491,303452410501) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (7463919/8388608:ℚ) (8310094734042,8310094734055) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (5366767/8388608:ℚ) (4926670032133,4926670032159) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw225,pw226,pw227,pw228]⟩

private theorem check_100101111 : CornerCheck form profiles criticalQ box_100101111 :=
  cornerCheck_leaf box_100101111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt59 pt57 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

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

private def pw229 := cornerPower qLo qHi (11147041/33554432:ℚ) (1743621968660,1743621968683) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (2758433/33554432:ℚ) (190623780727,190623780735) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (39184607/33554432:ℚ) (12787096888116,12787096888140) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (14018783/33554432:ℚ) (2507474251222,2507474251249) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw229,pw230,pw231,pw232]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt48 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw233 := cornerPower qLo qHi (26972517/67108864:ℚ) (2358192543145,2358192543171) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1806693/67108864:ℚ) (32491851690,32491851694) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (73690779/67108864:ℚ) (11598509802018,11598509802033) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (31747739/67108864:ℚ) (3053380013527,3053380013554) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw233,pw234,pw235,pw236]⟩

private theorem check_1001110 : CornerCheck form profiles criticalQ box_1001110 :=
  cornerCheck_leaf box_1001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt48 pt61 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw237 := cornerPower qLo qHi (3956369/8388608:ℚ) (3038639368248,3038639368275) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (237935/8388608:ℚ) (35293601908,35293601912) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8626543/8388608:ℚ) (10453274789392,10453274789398) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (4432239/8388608:ℚ) (3637974274435,3637974274463) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw237,pw238,pw239,pw240]⟩

private theorem check_1001111 : CornerCheck form profiles criticalQ box_1001111 :=
  cornerCheck_leaf box_1001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt62 pt60 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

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

private def pw241 := cornerPower qLo qHi (573495/4194304:ℚ) (426958759821,426958759833) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (7815113/4194304:ℚ) (26814907688965,26814907689146) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw241,pw241,pw242,pw241]⟩

private def pw243 := cornerPower qLo qHi (6972415/16777216:ℚ) (2486541328666,2486541328692) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (1416193/16777216:ℚ) (198787145228,198787145237) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (26582017/16777216:ℚ) (20738786530397,20738786530502) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw243,pw244,pw245,pw244]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt64 pt47 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def pw246 := cornerPower qLo qHi (18623265/33554432:ℚ) (3933095482696,3933095482723) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (6542559/33554432:ℚ) (749329909938,749329909954) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (48485599/33554432:ℚ) (17921595057798,17921595057871) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw246,pw247,pw248,pw247]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt47 pt65 pt61 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half false true

private def pw249 := cornerPower qLo qHi (5825425/8388608:ℚ) (5610501938185,5610501938209) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (2563183/8388608:ℚ) (1527166908791,1527166908813) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (10951791/8388608:ℚ) (15259177477724,15259177477771) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw249,pw250,pw251,pw250]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt66 pt63 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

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

private def pw252 := cornerPower qLo qHi (39944499/134217728:ℚ) (1464705742428,1464705742450) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (27361587/134217728:ℚ) (804111307338,804111307354) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (98467533/134217728:ℚ) (6120626462328,6120626462351) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (102661837/134217728:ℚ) (6538965030896,6538965030918) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw65,pw83,![pw252,pw253,pw254,pw255]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt54 pt39 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def pw256 := cornerPower qLo qHi (41813555/134217728:ℚ) (1574809119305,1574809119328) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (25036339/134217728:ℚ) (698527384637,698527384652) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (100792781/134217728:ℚ) (6351285615485,6351285615507) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw65,pw65,![pw256,pw257,pw258,pw258]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw259 := cornerPower qLo qHi (23245995/67108864:ℚ) (1863086189407,1863086189431) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (10663083/67108864:ℚ) (541723977395,541723977409) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (48057173/67108864:ℚ) (5890417731887,5890417731911) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (52251477/67108864:ℚ) (6725803727001,6725803727021) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw30,pw65,![pw259,pw260,pw261,pw262]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt69 pt40 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw263 := cornerPower qLo qHi (45551667/134217728:ℚ) (1803716217000,1803716217024) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (20385843/134217728:ℚ) (504356913372,504356913386) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (105443277/134217728:ℚ) (6821976406594,6821976406615) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (97054669/134217728:ℚ) (5982017251927,5982017251951) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw65,pw30,![pw263,pw264,pw265,pw266]⟩

private theorem check_1100000010 : CornerCheck form profiles criticalQ box_1100000010 :=
  cornerCheck_leaf box_1100000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt57 pt69 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw267 := cornerPower qLo qHi (25115051/67108864:ℚ) (2106033995027,2106033995052) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (8337835/67108864:ℚ) (366823641388,366823641400) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (50382421/67108864:ℚ) (6348495469982,6348495470004) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw30,pw30,![pw267,pw268,pw269,pw269]⟩

private theorem check_1100000011 : CornerCheck form profiles criticalQ box_1100000011 :=
  cornerCheck_leaf box_1100000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt69 pt71 pt70 pt72 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw270 := cornerPower qLo qHi (14896743/33554432:ℚ) (2760891863912,2760891863939) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (2313831/33554432:ℚ) (144276505948,144276505955) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (22851993/33554432:ℚ) (5439855307083,5439855307108) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (27046297/33554432:ℚ) (7105273776653,7105273776673) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw13,pw30,![pw270,pw271,pw272,pw273]⟩

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_leaf box_11000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt72 pt41 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw274 := cornerPower qLo qHi (53027891/134217728:ℚ) (2294963917560,2294963917586) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (11084851/134217728:ℚ) (192025444048,192025444056) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (114744269/134217728:ℚ) (7800052558721,7800052558738) (by decide +kernel)

private def pw277 := cornerPower qLo qHi (89578445/134217728:ℚ) (5268300012319,5268300012344) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw65,pw13,![pw274,pw275,pw276,pw277]⟩

private theorem check_110000100 : CornerCheck form profiles criticalQ box_110000100 :=
  cornerCheck_leaf box_110000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt60 pt71 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw278 := cornerPower qLo qHi (28853163/67108864:ℚ) (2624062716616,2624062716643) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (3687339/67108864:ℚ) (100656387835,100656387842) (by decide +kernel)

private def pw280 := cornerPower qLo qHi (55032917/67108864:ℚ) (7302033556200,7302033556219) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (46644309/67108864:ℚ) (5618309823828,5618309823853) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw30,pw13,![pw278,pw279,pw280,pw281]⟩

private theorem check_110000101 : CornerCheck form profiles criticalQ box_110000101 :=
  cornerCheck_leaf box_110000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt74 pt72 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw282 := cornerPower qLo qHi (16765799/33554432:ℚ) (3329738792797,3329738792825) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (11417/33554432:ℚ) (31844643,31844646) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (25177241/33554432:ℚ) (6342916536538,6342916536560) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw282,pw283,pw284,pw284]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt75 pt73 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def pw285 := cornerPower qLo qHi (10722117/16777216:ℚ) (4918366811463,4918366811489) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (1860795/16777216:ℚ) (306426942798,306426942808) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (10249403/16777216:ℚ) (4579143182991,4579143183019) (by decide +kernel)

private def pw288 := cornerPower qLo qHi (14443707/16777216:ℚ) (7887004629167,7887004629183) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw285,pw286,pw287,pw288]⟩

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_leaf box_110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt76 pt42 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw289 := cornerPower qLo qHi (36329387/67108864:ℚ) (3780706063865,3780706063892) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (5613653/67108864:ℚ) (195951460197,195951460205) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (64333909/67108864:ℚ) (9352589480538,9352589480545) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (39168085/67108864:ℚ) (4259517476806,4259517476833) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw30,pw3,![pw289,pw290,pw291,pw292]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt63 pt75 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw293 := cornerPower qLo qHi (20503911/33554432:ℚ) (4580950781722,4580950781749) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (4661913/33554432:ℚ) (437917969543,437917969555) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (29827737/33554432:ℚ) (8297772484067,8297772484080) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (21439129/33554432:ℚ) (4916511166553,4916511166580) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw293,pw294,pw295,pw296]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt78 pt76 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def pw297 := cornerPower qLo qHi (12591173/16777216:ℚ) (6344955086461,6344955086484) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (4186043/16777216:ℚ) (1107644549860,1107644549880) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (12574651/16777216:ℚ) (6331764101354,6331764101376) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw297,pw298,pw299,pw299]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt79 pt77 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def box_11010 : RayRectangle := box_1101.half true false

private def pw300 := cornerPower qLo qHi (1925069/2097152:ℚ) (8731027878705,8731027878716) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (696371/2097152:ℚ) (1742356506126,1742356506150) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (2269235/2097152:ℚ) (11331418389608,11331418389621) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw300,pw301,pw301,pw302]⟩

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_leaf box_11010 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt77 pt43 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_11011 : RayRectangle := box_1101.half true true

private def pw303 := cornerPower qLo qHi (2158701/2097152:ℚ) (10469145223146,10469145223152) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (987027/2097152:ℚ) (3028589309543,3028589309571) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (2035603/2097152:ℚ) (9538841111682,9538841111688) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw303,pw304,pw304,pw305]⟩

private theorem check_11011 : CornerCheck form profiles criticalQ box_11011 :=
  cornerCheck_leaf box_11011 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt80 pt81 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_1101 : CornerCheck form profiles criticalQ box_1101 :=
  cornerCheck_split box_1101 true check_11010 check_11011

private theorem check_110 : CornerCheck form profiles criticalQ box_110 :=
  cornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def pw306 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (4890897/8388608:ℚ) (4252468384255,4252468384282) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (1400559/8388608:ℚ) (585960569311,585960569326) (by decide +kernel)

private def pw309 := cornerPower qLo qHi (9789167/8388608:ℚ) (12772649287666,12772649287690) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (3497711/8388608:ℚ) (2499558307073,2499558307099) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw15,pw306,![pw307,pw308,pw309,pw310]⟩

private def pw311 := cornerPower qLo qHi (24242023/33554432:ℚ) (5973561749588,5973561749612) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9312409/33554432:ℚ) (1311205111559,1311205111580) (by decide +kernel)

private def pw313 := cornerPower qLo qHi (34478233/33554432:ℚ) (10439863128572,10439863128578) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (17701017/33554432:ℚ) (3628891761067,3628891761094) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw13,pw306,![pw311,pw312,pw313,pw314]⟩

private def gap20Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt83 pt79 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap20Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half true true

private def pw315 := cornerPower qLo qHi (27980135/33554432:ℚ) (7498015300923,7498015300940) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (13962905/33554432:ℚ) (2491651604462,2491651604488) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (39128729/33554432:ℚ) (12758207716120,12758207716143) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw315,pw316,pw317,pw316]⟩

private def pw318 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap21Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw318.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw318 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt67 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap21Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def pw319 := cornerPower qLo qHi (16329285/16777216:ℚ) (9580151311334,9580151311340) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (8836539/16777216:ℚ) (3619817629673,3619817629701) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (17225147/16777216:ℚ) (10426457823602,10426457823608) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw319,pw320,pw321,pw320]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt79 pt85 pt80 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pw322 := cornerPower qLo qHi (2625965/2097152:ℚ) (14281896830759,14281896830796) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (1568339/2097152:ℚ) (6309480969489,6309480969512) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw322,pw323,pw323,pw323]⟩

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_leaf box_1111 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt86 pt82 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 true check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 false check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root true check_0 check_1

def weights : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]

def coeffs : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (j : Fin 10) :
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

end HlawkaCompactBox1000Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaCompactBox1001Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

def center : Fin 3 → ℚ := ![(1671179/2097152:ℚ), (726157/4194304:ℚ), (-465525/2097152:ℚ)]

private def form : CornerChart := cornerChartOf 0 center

private def profiles : List CornerProfile := [
  cornerProfileOf 0 ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)] ![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)],
  cornerProfileOf 0 ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)] ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)],
  cornerProfileOf 0 ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)],
  cornerProfileOf 0 ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)] ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)] ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)] ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)] ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)],
  cornerProfileOf 0 ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)] ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]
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

private def box_00000 : RayRectangle := box_0000.half false false

private def box_000000 : RayRectangle := box_00000.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (7741555/8388608:ℚ) (8805327592397,8805327592407) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (9035661/8388608:ℚ) (11249851376128,11249851376140) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (12920433/16777216:ℚ) (6609937792523,6609937792544) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (16439695/16777216:ℚ) (9683021566070,9683021566076) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (17114737/16777216:ℚ) (10320730905640,10320730905646) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (27498073/33554432:ℚ) (7294302108269,7294302108288) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (31222183/33554432:ℚ) (8920965706797,8920965706807) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (35886681/33554432:ℚ) (11123836548395,11123836548406) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (22372719/33554432:ℚ) (5260139599055,5260139599080) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (27958929/33554432:ℚ) (7489010419994,7489010420012) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (30761327/33554432:ℚ) (8713163578474,8713163578485) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def gap0Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-3/4:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000000 : CornerCheck form profiles criticalQ box_000000 :=
  cornerCheck_leaf box_000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_000001 : RayRectangle := box_00000.half true true

private def pw15 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw16 := cornerPower qLo qHi (2589439/4194304:ℚ) (4656106611235,4656106611262) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (3702017/4194304:ℚ) (8204667059189,8204667059203) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (4686591/4194304:ℚ) (11923140859389,11923140859406) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw16,pw17,pw18,pw16]⟩

private def pw19 := cornerPower qLo qHi (17247365/33554432:ℚ) (3482593825251,3482593825279) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (24695675/33554432:ℚ) (6151705584440,6151705584463) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (34024581/33554432:ℚ) (10222985871809,10222985871813) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (25635973/33554432:ℚ) (6527062137899,6527062137921) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw19,pw20,pw21,pw22]⟩

private def pw23 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerSeparatedError qHi (-3/4:ℚ) (-1/2:ℚ) pw23.cert.values.hi

private theorem gap1 : MomentGapBound criticalQ ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000001 : CornerCheck form profiles criticalQ box_000001 :=
  cornerCheck_leaf box_000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt1 pt4 pt3 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00000 : CornerCheck form profiles criticalQ box_00000 :=
  cornerCheck_split box_00000 true check_000000 check_000001

private def box_00001 : RayRectangle := box_0000.half false true

private def box_000010 : RayRectangle := box_00001.half true false

private def pw24 := cornerPower qLo qHi (12014963/16777216:ℚ) (5890938191053,5890938191077) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (13150861/16777216:ℚ) (6797752029193,6797752029213) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (20403571/16777216:ℚ) (13636410895511,13636410895542) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw24,pw25,pw24,pw26]⟩

private def pw27 := cornerPower qLo qHi (4726143/8388608:ℚ) (4027673172301,4027673172328) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (5759617/8388608:ℚ) (5510379316874,5510379316899) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (6823295/8388608:ℚ) (7208345530803,7208345530821) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (8920447/8388608:ℚ) (11023342346471,11023342346481) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw27,pw28,pw29,pw30]⟩

private theorem check_000010 : CornerCheck form profiles criticalQ box_000010 :=
  cornerCheck_leaf box_000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt2 pt3 pt6 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_000011 : RayRectangle := box_00001.half true true

private def pw31 := cornerPower qLo qHi (6889609/16777216:ℚ) (2439899069991,2439899070017) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (9887607/16777216:ℚ) (4325607623710,4325607623737) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (15278217/16777216:ℚ) (8621357964499,8621357964511) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw31,pw32,pw33,pw33]⟩

private theorem check_000011 : CornerCheck form profiles criticalQ box_000011 :=
  cornerCheck_leaf box_000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt3 pt5 pt7 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00001 : CornerCheck form profiles criticalQ box_00001 :=
  cornerCheck_split box_00001 true check_000010 check_000011

private theorem check_0000 : CornerCheck form profiles criticalQ box_0000 :=
  cornerCheck_split box_0000 false check_00000 check_00001

private def box_0001 : RayRectangle := box_000.half true true

private def box_00010 : RayRectangle := box_0001.half true false

private def box_000100 : RayRectangle := box_00010.half false false

private def pw34 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (7795079/16777216:ℚ) (2967337698668,2967337698695) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (13176441/16777216:ℚ) (6818721023446,6818721023467) (by decide +kernel)

private def pw37 := cornerPower qLo qHi (20377991/16777216:ℚ) (13609324318782,13609324318814) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw34,![pw35,pw36,pw37,pw35]⟩

private def pw38 := cornerPower qLo qHi (12122011/33554432:ℚ) (1991447496724,1991447496749) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (21432421/33554432:ℚ) (4914073231170,4914073231196) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (37287835/33554432:ℚ) (11820032352040,11820032352056) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (20510619/33554432:ℚ) (4583326377340,4583326377368) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw34,![pw38,pw39,pw40,pw41]⟩

private def pw42 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerSeparatedError qHi (-1/2:ℚ) (-1/4:ℚ) pw42.cert.values.hi

private theorem gap2 : MomentGapBound criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_000100 : CornerCheck form profiles criticalQ box_000100 :=
  cornerCheck_leaf box_000100 qloPos qBounds.1 qBounds.2 qOne.le
    pt4 pt9 pt5 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_000101 : RayRectangle := box_00010.half false true

private def pw43 := cornerPower qLo qHi (1081733/4194304:ℚ) (1167310644641,1167310644661) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (2063995/4194304:ℚ) (3250190338177,3250190338205) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (4227461/4194304:ℚ) (10125584549601,10125584549605) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (3178885/4194304:ℚ) (6444573046695,6444573046717) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw15,pw34,![pw43,pw44,pw45,pw46]⟩

private theorem check_000101 : CornerCheck form profiles criticalQ box_000101 :=
  cornerCheck_leaf box_000101 qloPos qBounds.1 qBounds.2 qOne.le
    pt5 pt10 pt8 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_00010 : CornerCheck form profiles criticalQ box_00010 :=
  cornerCheck_split box_00010 false check_000100 check_000101

private def box_00011 : RayRectangle := box_0001.half true true

private def box_000110 : RayRectangle := box_00011.half false false

private def pw47 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (2616201/8388608:ℚ) (1577535672065,1577535672088) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5772407/8388608:ℚ) (5529786357719,5529786357744) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (11004809/8388608:ℚ) (15376424652481,15376424652528) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (6996657/33554432:ℚ) (833419252921,833419252938) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (18169167/33554432:ℚ) (3782181914998,3782181915026) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (40551089/33554432:ℚ) (13501043429171,13501043429201) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (15385265/33554432:ℚ) (2905765182993,2905765183020) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw51,pw52,pw53,pw54]⟩

private def gap3Cap : ℚ := pw13.cert.values.hi

private theorem gap3 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_000110 : CornerCheck form profiles criticalQ box_000110 :=
  cornerCheck_leaf box_000110 qloPos qBounds.1 qBounds.2 qOne.le
    pt9 pt12 pt10 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private def box_000111 : RayRectangle := box_00011.half false true

private def box_0001110 : RayRectangle := box_000111.half true false

private def pw55 := cornerPower qLo qHi (4779667/16777216:ℚ) (1366736126165,1366736126186) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (9900397/16777216:ℚ) (4334479382191,4334479382218) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (19459731/16777216:ℚ) (12650230210441,12650230210464) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (8973971/16777216:ℚ) (3709452751358,3709452751386) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw55,pw56,pw57,pw58]⟩

private def pw59 := cornerPower qLo qHi (6091187/33554432:ℚ) (669062630568,669062630583) (by decide +kernel)

private def pw60 := cornerPower qLo qHi (14880333/33554432:ℚ) (2756072988769,2756072988796) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (35451315/33554432:ℚ) (10910704649007,10910704649017) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (22868403/33554432:ℚ) (5446048035508,5446048035533) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw59,pw60,pw61,pw62]⟩

private def pw63 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw64 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerSeparatedError qHi (-1/4:ℚ) (-1/8:ℚ) pw64.cert.values.hi

private theorem gap4 : MomentGapBound criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentGapBound_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001110 : CornerCheck form profiles criticalQ box_0001110 :=
  cornerCheck_leaf box_0001110 qloPos qBounds.1 qBounds.2 qOne.le
    pt10 pt14 pt11 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0001111 : RayRectangle := box_000111.half true true

private def pw65 := cornerPower qLo qHi (1764255/16777216:ℚ) (281614748706,281614748716) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (6624353/16777216:ℚ) (2292696110667,2292696110693) (by decide +kernel)

private def pw67 := cornerPower qLo qHi (18541471/16777216:ℚ) (11717254736663,11717254736679) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (10152863/16777216:ℚ) (4510970202784,4510970202811) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw65,pw66,pw67,pw68]⟩

private def gap5Cap : ℚ := pw63.cert.values.hi

private theorem gap5 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentGapBound_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0001111 : CornerCheck form profiles criticalQ box_0001111 :=
  cornerCheck_leaf box_0001111 qloPos qBounds.1 qBounds.2 qOne.le
    pt14 pt13 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_000111 : CornerCheck form profiles criticalQ box_000111 :=
  cornerCheck_split box_000111 true check_0001110 check_0001111

private theorem check_00011 : CornerCheck form profiles criticalQ box_00011 :=
  cornerCheck_split box_00011 false check_000110 check_000111

private theorem check_0001 : CornerCheck form profiles criticalQ box_0001 :=
  cornerCheck_split box_0001 true check_00010 check_00011

private theorem check_000 : CornerCheck form profiles criticalQ box_000 :=
  cornerCheck_split box_000 true check_0000 check_0001

private def box_001 : RayRectangle := box_00.half false true

private def box_0010 : RayRectangle := box_001.half true false

private def box_00100 : RayRectangle := box_0010.half false false

private def box_001000 : RayRectangle := box_00100.half true false

private def pw69 := cornerPower qLo qHi (20561779/33554432:ℚ) (4601459314452,4601459314479) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (21381261/33554432:ℚ) (4895494480560,4895494480586) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (45727603/33554432:ℚ) (16332933842316,16332933842373) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw69,pw70,pw69,pw71]⟩

private def pw72 := cornerPower qLo qHi (15436425/33554432:ℚ) (2921094649725,2921094649752) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (18118007/33554432:ℚ) (3765316424698,3765316424726) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (23825033/33554432:ℚ) (5811525038541,5811525038565) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (40602249/33554432:ℚ) (13528050316771,13528050316802) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw34,pw3,![pw72,pw73,pw74,pw75]⟩

private theorem check_001000 : CornerCheck form profiles criticalQ box_001000 :=
  cornerCheck_leaf box_001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt6 pt7 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_001001 : RayRectangle := box_00100.half true true

private def pw76 := cornerPower qLo qHi (10311071/33554432:ℚ) (1540962695673,1540962695696) (by decide +kernel)

private def pw77 := cornerPower qLo qHi (14854753/33554432:ℚ) (2748567497384,2748567497411) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (27088287/33554432:ℚ) (7122765596228,7122765596247) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (35476895/33554432:ℚ) (10923185138447,10923185138457) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw34,pw15,![pw76,pw77,pw78,pw79]⟩

private theorem check_001001 : CornerCheck form profiles criticalQ box_001001 :=
  cornerCheck_leaf box_001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt7 pt8 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_00100 : CornerCheck form profiles criticalQ box_00100 :=
  cornerCheck_split box_00100 true check_001000 check_001001

private def box_00101 : RayRectangle := box_0010.half false true

private def box_001010 : RayRectangle := box_00101.half true false

private def pw80 := cornerPower qLo qHi (16693/32768:ℚ) (3433522128678,3433522128706) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (16075/32768:ℚ) (3234243823243,3234243823270) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (49461/32768:ℚ) (19204890380144,19204890380232) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw80,pw81,pw80,pw82]⟩

private def pw83 := cornerPower qLo qHi (5984139/16777216:ℚ) (1951566728716,1951566728740) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (6598773/16777216:ℚ) (2278679870890,2278679870916) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (10178443/16777216:ℚ) (4528997091077,4528997091104) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (22761355/16777216:ℚ) (16217092922740,16217092922796) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw83,pw84,pw85,pw86]⟩

private theorem check_001010 : CornerCheck form profiles criticalQ box_001010 :=
  cornerCheck_leaf box_001010 qloPos qBounds.1 qBounds.2 qOne.le
    pt17 pt18 pt20 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap0Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel)

private def box_001011 : RayRectangle := box_00101.half true true

private def box_0010110 : RayRectangle := box_001011.half false false

private def pw87 := cornerPower qLo qHi (27404703/67108864:ℚ) (2418361650295,2418361650321) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (31315553/67108864:ℚ) (2987762189274,2987762189301) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (44181919/67108864:ℚ) (5155530229499,5155530229524) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (86124959/67108864:ℚ) (14850098192310,14850098192352) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (17153995/67108864:ℚ) (1150919799198,1150919799218) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (24789045/67108864:ℚ) (2062870067843,2062870067868) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (50708427/67108864:ℚ) (6413726881387,6413726881409) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (75874251/67108864:ℚ) (12147909008329,12147909008347) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw91,pw92,pw93,pw94]⟩

private theorem check_0010110 : CornerCheck form profiles criticalQ box_0010110 :=
  cornerCheck_leaf box_0010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt18 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private def box_0010111 : RayRectangle := box_001011.half false true

private def pw95 := cornerPower qLo qHi (1710731/8388608:ℚ) (804582229358,804582229375) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2483573/8388608:ℚ) (1452674337218,1452674337240) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (5905035/8388608:ℚ) (5732510383825,5732510383850) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (10099339/8388608:ℚ) (13420009139443,13420009139473) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw95,pw96,pw97,pw98]⟩

private theorem check_0010111 : CornerCheck form profiles criticalQ box_0010111 :=
  cornerCheck_leaf box_0010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt22 pt23 pt21 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap1Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel)

private theorem check_001011 : CornerCheck form profiles criticalQ box_001011 :=
  cornerCheck_split box_001011 false check_0010110 check_0010111

private theorem check_00101 : CornerCheck form profiles criticalQ box_00101 :=
  cornerCheck_split box_00101 true check_001010 check_001011

private theorem check_0010 : CornerCheck form profiles criticalQ box_0010 :=
  cornerCheck_split box_0010 false check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half true true

private def box_00110 : RayRectangle := box_0011.half false false

private def box_001100 : RayRectangle := box_00110.half true false

private def pw99 := cornerPower qLo qHi (5185717/33554432:ℚ) (518428417305,518428417319) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (11591499/33554432:ℚ) (1855090071926,1855090071950) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (30351541/33554432:ℚ) (8529911745957,8529911745970) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw34,pw34,![pw99,pw100,pw101,pw101]⟩

private theorem check_001100 : CornerCheck form profiles criticalQ box_001100 :=
  cornerCheck_leaf box_001100 qloPos qBounds.1 qBounds.2 qOne.le
    pt8 pt11 pt19 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_001101 : RayRectangle := box_00110.half true true

private def box_0011010 : RayRectangle := box_001101.half true false

private def pw102 := cornerPower qLo qHi (40985/524288:ℚ) (176008531385,176008531393) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (155623/524288:ℚ) (1458607383136,1458607383158) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (499737/524288:ℚ) (9268036758252,9268036758260) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (434201/524288:ℚ) (7416938870624,7416938870641) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw34,pw13,![pw102,pw103,pw104,pw105]⟩

private theorem check_0011010 : CornerCheck form profiles criticalQ box_0011010 :=
  cornerCheck_leaf box_0011010 qloPos qBounds.1 qBounds.2 qOne.le
    pt11 pt15 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_0011011 : RayRectangle := box_001101.half true true

private def pw106 := cornerPower qLo qHi (60363/33554432:ℚ) (445975600,445975603) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (8328245/33554432:ℚ) (1098465451592,1098465451612) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (33614795/33554432:ℚ) (10028527801749,10028527801752) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (25226187/33554432:ℚ) (6362471808516,6362471808538) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw34,pw47,![pw106,pw107,pw108,pw109]⟩

private theorem check_0011011 : CornerCheck form profiles criticalQ box_0011011 :=
  cornerCheck_leaf box_0011011 qloPos qBounds.1 qBounds.2 qOne.le
    pt15 pt16 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_001101 : CornerCheck form profiles criticalQ box_001101 :=
  cornerCheck_split box_001101 true check_0011010 check_0011011

private theorem check_00110 : CornerCheck form profiles criticalQ box_00110 :=
  cornerCheck_split box_00110 true check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half false true

private def box_001110 : RayRectangle := box_00111.half true false

private def box_0011100 : RayRectangle := box_001110.half false false

private def pw110 := cornerPower qLo qHi (6903287/67108864:ℚ) (271953445560,271953445570) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (18262537/67108864:ℚ) (1271011357892,1271011357912) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (57234935/67108864:ℚ) (7770508913992,7770508914008) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (65623543/67108864:ℚ) (9651478036455,9651478036460) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw13,pw34,![pw110,pw111,pw112,pw113]⟩

private theorem check_0011100 : CornerCheck form profiles criticalQ box_0011100 :=
  cornerCheck_leaf box_0011100 qloPos qBounds.1 qBounds.2 qOne.le
    pt19 pt25 pt23 pt28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_0011101 : RayRectangle := box_001110.half false true

private def pw114 := cornerPower qLo qHi (858785/16777216:ℚ) (89965132499,89965132505) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (3335519/16777216:ℚ) (772786081854,772786081871) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (13441697/16777216:ℚ) (7037563484351,7037563484371) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (17636001/16777216:ℚ) (10823365730745,10823365730754) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw47,pw34,![pw114,pw115,pw116,pw117]⟩

private theorem check_0011101 : CornerCheck form profiles criticalQ box_0011101 :=
  cornerCheck_leaf box_0011101 qloPos qBounds.1 qBounds.2 qOne.le
    pt23 pt28 pt24 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_001110 : CornerCheck form profiles criticalQ box_001110 :=
  cornerCheck_split box_001110 false check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half true true

private def box_0011110 : RayRectangle := box_001111.half false false

private def box_00111100 : RayRectangle := box_0011110.half true false

private def pw118 := cornerPower qLo qHi (1777933/67108864:ℚ) (31675895717,31675895722) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (14999283/67108864:ℚ) (930357838845,930357838863) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (60498189/67108864:ℚ) (8484323723654,8484323723666) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw118,pw119,pw120,pw120]⟩

private theorem check_00111100 : CornerCheck form profiles criticalQ box_00111100 :=
  cornerCheck_leaf box_00111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt25 pt26 pt28 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111101 : RayRectangle := box_0011110.half true true

private def box_001111010 : RayRectangle := box_00111101.half true false

private def pw121 := cornerPower qLo qHi (2683403/67108864:ℚ) (60823787367,60823787372) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (18288117/67108864:ℚ) (1273834194248,1273834194269) (by decide +kernel)

private def pw123 := cornerPower qLo qHi (65597963/67108864:ℚ) (9645515869059,9645515869064) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (53015051/67108864:ℚ) (6882249672355,6882249672375) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw34,pw63,![pw121,pw122,pw123,pw124]⟩

private def pw125 := cornerPower qLo qHi (98093/8388608:ℚ) (8665032885,8665032889) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (1670957/8388608:ℚ) (775135708260,775135708277) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (7766227/8388608:ℚ) (8849846562868,8849846562879) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (7241939/8388608:ℚ) (7921799726753,7921799726768) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw13,pw63,![pw125,pw126,pw127,pw128]⟩

private def pw129 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw130 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerSeparatedError qHi (-1/8:ℚ) (-1/16:ℚ) pw130.cert.values.hi

private theorem gap6 : MomentGapBound criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111010 : CornerCheck form profiles criticalQ box_001111010 :=
  cornerCheck_leaf box_001111010 qloPos qBounds.1 qBounds.2 qOne.le
    pt26 pt31 pt30 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_001111011 : RayRectangle := box_00111101.half true true

private def pw131 := cornerPower qLo qHi (3347421/67108864:ℚ) (86351241999,86351242005) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (11736029/67108864:ℚ) (630628125630,630628125645) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (63761443/67108864:ℚ) (9221028393720,9221028393728) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (55372835/67108864:ℚ) (7373647508755,7373647508773) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw13,pw47,![pw131,pw132,pw133,pw134]⟩

private def gap7Cap : ℚ := pw129.cert.values.hi

private theorem gap7 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_001111011 : CornerCheck form profiles criticalQ box_001111011 :=
  cornerCheck_leaf box_001111011 qloPos qBounds.1 qBounds.2 qOne.le
    pt31 pt27 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_00111101 : CornerCheck form profiles criticalQ box_00111101 :=
  cornerCheck_split box_00111101 true check_001111010 check_001111011

private theorem check_0011110 : CornerCheck form profiles criticalQ box_0011110 :=
  cornerCheck_split box_0011110 true check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half false true

private def box_00111110 : RayRectangle := box_0011111.half true false

private def pw135 := cornerPower qLo qHi (845107/33554432:ℚ) (29234887028,29234887032) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (5039411/33554432:ℚ) (495437925239,495437925252) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (28515021/33554432:ℚ) (7726465680725,7726465680742) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (32709325/33554432:ℚ) (9603759917526,9603759917532) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw135,pw136,pw137,pw138]⟩

private theorem check_00111110 : CornerCheck form profiles criticalQ box_00111110 :=
  cornerCheck_leaf box_00111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt28 pt30 pt29 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_00111111 : RayRectangle := box_0011111.half true true

private def box_001111110 : RayRectangle := box_00111111.half false false

private def box_0011111100 : RayRectangle := box_001111110.half true false

private def pw139 := cornerPower qLo qHi (87719/134217728:ℚ) (89607472,89607475) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (25078105/134217728:ℚ) (700375232832,700375232847) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (117528231/134217728:ℚ) (8102123969782,8102123969796) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (125916839/134217728:ℚ) (9037643755236,9037643755245) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (5037635/134217728:ℚ) (55017912676,55017912681) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (21814851/134217728:ℚ) (561530360612,561530360626) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (120791485/134217728:ℚ) (8461563539499,8461563539511) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw63,pw63,![pw143,pw144,pw145,pw145]⟩

private theorem check_0011111100 : CornerCheck form profiles criticalQ box_0011111100 :=
  cornerCheck_leaf box_0011111100 qloPos qBounds.1 qBounds.2 qOne.le
    pt30 pt32 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111101 : RayRectangle := box_001111110.half true true

private def pw146 := cornerPower qLo qHi (10162989/134217728:ℚ) (167337151261,167337151269) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (18551597/134217728:ℚ) (434348100249,434348100261) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (124054739/134217728:ℚ) (8826728989591,8826728989601) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (115666131/134217728:ℚ) (7899609057492,7899609057508) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw63,pw47,![pw146,pw147,pw148,pw149]⟩

private theorem check_0011111101 : CornerCheck form profiles criticalQ box_0011111101 :=
  cornerCheck_leaf box_0011111101 qloPos qBounds.1 qBounds.2 qOne.le
    pt32 pt33 pt36 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_001111110 : CornerCheck form profiles criticalQ box_001111110 :=
  cornerCheck_split box_001111110 true check_0011111100 check_0011111101

private def box_001111111 : RayRectangle := box_00111111.half false true

private def box_0011111110 : RayRectangle := box_001111111.half true false

private def pw150 := cornerPower qLo qHi (4252891/67108864:ℚ) (126201159735,126201159741) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (8447195/67108864:ℚ) (374478574095,374478574106) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (58661669/67108864:ℚ) (8079748032201,8079748032215) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (62855973/67108864:ℚ) (9014346179628,9014346179637) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw47,pw63,![pw150,pw151,pw152,pw153]⟩

private theorem check_0011111110 : CornerCheck form profiles criticalQ box_0011111110 :=
  cornerCheck_leaf box_0011111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt35 pt36 pt34 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_0011111111 : RayRectangle := box_001111111.half true true

private def box_00111111110 : RayRectangle := box_0011111111.half false false

private def pw154 := cornerPower qLo qHi (13543417/268435456:ℚ) (87927901892,87927901897) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (38709241/268435456:ℚ) (464522291584,464522291596) (by decide +kernel)

private def pw156 := cornerPower qLo qHi (238114823/268435456:ℚ) (8269842504336,8269842504349) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (246503431/268435456:ℚ) (8736341167257,8736341167268) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw129,pw63,![pw154,pw155,pw156,pw157]⟩

private def pw158 := cornerPower qLo qHi (23794125/268435456:ℚ) (214799265272,214799265281) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (32182733/268435456:ℚ) (346661545655,346661545666) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (244641331/268435456:ℚ) (8631973253812,8631973253824) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (236252723/268435456:ℚ) (8167575098766,8167575098780) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw129,pw47,![pw158,pw159,pw160,pw161]⟩

private def pw162 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw163 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap8Cap : ℚ := cornerSeparatedError qHi (-1/16:ℚ) (-1/32:ℚ) pw163.cert.values.hi

private theorem gap8 : MomentGapBound criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentGapBound_rational_separated pw163 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111110 : CornerCheck form profiles criticalQ box_00111111110 :=
  cornerCheck_leaf box_00111111110 qloPos qBounds.1 qBounds.2 qOne.le
    pt36 pt37 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_00111111111 : RayRectangle := box_0011111111.half false true

private def pw164 := cornerPower qLo qHi (425973/4194304:ℚ) (266496729315,266496729324) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (3768331/4194304:ℚ) (8438825927825,8438825927838) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw47,pw47,![pw164,pw164,pw165,pw165]⟩

private def gap9Cap : ℚ := pw162.cert.values.hi

private theorem gap9 : MomentGapBound criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentGapBound_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_00111111111 : CornerCheck form profiles criticalQ box_00111111111 :=
  cornerCheck_leaf box_00111111111 qloPos qBounds.1 qBounds.2 qOne.le
    pt39 pt40 pt38 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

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

private def box_010000 : RayRectangle := box_01000.half false false

private def pw166 := cornerPower qLo qHi (2669725/16777216:ℚ) (542998145454,542998145468) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (9913187/16777216:ℚ) (4343357847542,4343357847569) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (23641245/16777216:ℚ) (17221892507168,17221892507234) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw0,pw34,![pw166,pw167,pw168,pw166]⟩

private def pw169 := cornerPower qLo qHi (1871303/33554432:ℚ) (103058033578,103058033584) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (14905913/33554432:ℚ) (2763586031312,2763586031339) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (43814343/33554432:ℚ) (15263141077049,15263141077095) (by decide +kernel)

private def pw172 := cornerPower qLo qHi (10259911/33554432:ℚ) (1528862100301,1528862100324) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw34,![pw169,pw170,pw171,pw172]⟩

private def gap10Cap : ℚ := pw13.cert.values.hi

private theorem gap10 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentGapBound_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_010000 : CornerCheck form profiles criticalQ box_010000 :=
  cornerCheck_leaf box_010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt12 pt42 pt13 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap0Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_010001 : RayRectangle := box_01000.half false true

private def pw173 := cornerPower qLo qHi (399211/8388608:ℚ) (80150652464,80150652469) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (2496363/8388608:ℚ) (1464549349347,1464549349369) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (10086549/8388608:ℚ) (13393082108155,13393082108184) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (3795093/8388608:ℚ) (2844670477702,2844670477729) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw15,pw34,![pw173,pw174,pw175,pw176]⟩

private theorem check_010001 : CornerCheck form profiles criticalQ box_010001 :=
  cornerCheck_leaf box_010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt13 pt43 pt16 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap1Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_01000 : CornerCheck form profiles criticalQ box_01000 :=
  cornerCheck_split box_01000 false check_010000 check_010001

private def box_01001 : RayRectangle := box_0100.half true true

private def pw177 := cornerPower qLo qHi (13381/2097152:ℚ) (3317288895,3317288898) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1035195/2097152:ℚ) (3266165781207,3266165781234) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (3159109/2097152:ℚ) (19143433325196,19143433325282) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw177,pw178,pw179,pw177]⟩

private def pw180 := cornerPower qLo qHi (3361099/16777216:ℚ) (782200368573,782200368589) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (21804725/16777216:ℚ) (15150166967684,15150166967730) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (5027509/16777216:ℚ) (1480753844002,1480753844024) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw180,pw180,pw181,pw182]⟩

private def gap11Cap : ℚ := cornerSeparatedError qHi (-1:ℚ) (-1/2:ℚ) pw23.cert.values.hi

private theorem gap11 : MomentGapBound criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap12Cap : ℚ := cornerSeparatedError qHi (1/4:ℚ) (1/2:ℚ) pw42.cert.values.hi

private theorem gap12 : MomentGapBound criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentGapBound_rational_separated pw42 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_01001 : CornerCheck form profiles criticalQ box_01001 :=
  cornerCheck_leaf box_01001 qloPos qBounds.1 qBounds.2 qOne.le
    pt42 pt45 pt44 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_0100 : CornerCheck form profiles criticalQ box_0100 :=
  cornerCheck_split box_0100 true check_01000 check_01001

private def box_0101 : RayRectangle := box_010.half true true

private def pw183 := cornerPower qLo qHi (2509153/8388608:ℚ) (1476460004717,1476460004739) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (14268063/8388608:ℚ) (23206594404030,23206594404164) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw183,pw183,pw184,pw183]⟩

private def pw185 := cornerPower qLo qHi (8486453/16777216:ℚ) (3395166740817,3395166740845) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (97845/16777216:ℚ) (2876778905,2876778908) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (25067979/16777216:ℚ) (18898030727051,18898030727134) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw185,pw186,pw187,pw186]⟩

private def gap13Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (1:ℚ) pw23.cert.values.hi

private theorem gap13 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0101 : CornerCheck form profiles criticalQ box_0101 :=
  cornerCheck_leaf box_0101 qloPos qBounds.1 qBounds.2 qOne.le
    pt45 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap11Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private theorem check_010 : CornerCheck form profiles criticalQ box_010 :=
  cornerCheck_split box_010 true check_0100 check_0101

private def box_011 : RayRectangle := box_01.half false true

private def box_0110 : RayRectangle := box_011.half true false

private def box_01100 : RayRectangle := box_0110.half false false

private def box_011000 : RayRectangle := box_01100.half true false

private def box_0110000 : RayRectangle := box_011000.half true false

private def pw188 := cornerPower qLo qHi (965833/33554432:ℚ) (36125505757,36125505761) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (11617079/33554432:ℚ) (1861582767912,1861582767936) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (38714569/33554432:ℚ) (12544838126476,12544838126498) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (17743049/33554432:ℚ) (3642558857592,3642558857619) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw188,pw189,pw190,pw191]⟩

private def pw192 := cornerPower qLo qHi (1251157/16777216:ℚ) (163342974867,163342974875) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (3348309/16777216:ℚ) (777487966239,777487966256) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (17623211/16777216:ℚ) (10810927471158,10810927471167) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (11331755/16777216:ℚ) (5368913166098,5368913166124) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw34,pw13,![pw192,pw193,pw194,pw195]⟩

private def gap14Cap : ℚ := pw63.cert.values.hi

private theorem gap14 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentGapBound_rational_uniform pw63 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110000 : CornerCheck form profiles criticalQ box_0110000 :=
  cornerCheck_leaf box_0110000 qloPos qBounds.1 qBounds.2 qOne.le
    pt16 pt49 pt27 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_0110001 : RayRectangle := box_011000.half true true

private def pw196 := cornerPower qLo qHi (5064991/33554432:ℚ) (499429762598,499429762611) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (36878049/33554432:ℚ) (11614808770841,11614808770856) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (20100833/33554432:ℚ) (4439039858312,4439039858339) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw34,pw34,![pw196,pw196,pw197,pw198]⟩

private def gap15Cap : ℚ := cornerSeparatedError qHi (1/8:ℚ) (1/4:ℚ) pw64.cert.values.hi

private theorem gap15 : MomentGapBound criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentGapBound_rational_separated pw64 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_0110001 : CornerCheck form profiles criticalQ box_0110001 :=
  cornerCheck_leaf box_0110001 qloPos qBounds.1 qBounds.2 qOne.le
    pt49 pt44 pt50 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_011000 : CornerCheck form profiles criticalQ box_011000 :=
  cornerCheck_split box_011000 true check_0110000 check_0110001

private def box_011001 : RayRectangle := box_01100.half true true

private def pw199 := cornerPower qLo qHi (10190345/33554432:ℚ) (1512464593649,1512464593672) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (1801737/33554432:ℚ) (97052094549,97052094555) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (40141303/33554432:ℚ) (13285441028300,13285441028329) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (14975479/33554432:ℚ) (2784056249043,2784056249070) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw34,pw15,![pw199,pw200,pw201,pw202]⟩

private theorem check_011001 : CornerCheck form profiles criticalQ box_011001 :=
  cornerCheck_leaf box_011001 qloPos qBounds.1 qBounds.2 qOne.le
    pt44 pt46 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_01100 : CornerCheck form profiles criticalQ box_01100 :=
  cornerCheck_split box_01100 true check_011000 check_011001

private def box_01101 : RayRectangle := box_0110.half false true

private def box_011010 : RayRectangle := box_01101.half true false

private def box_0110100 : RayRectangle := box_011010.half false false

private def box_01101000 : RayRectangle := box_0110100.half true false

private def box_011010000 : RayRectangle := box_01101000.half true false

private def pw203 := cornerPower qLo qHi (2441951/67108864:ℚ) (52380651990,52380651995) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (15024863/67108864:ℚ) (932873867456,932873867474) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (68861217/67108864:ℚ) (10417016416921,10417016416927) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (47889697/67108864:ℚ) (5857915263820,5857915263844) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw34,pw63,![pw203,pw204,pw205,pw206]⟩

private def pw207 := cornerPower qLo qHi (2955049/33554432:ℚ) (212603798127,212603798136) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (5052201/33554432:ℚ) (497432366067,497432366080) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (32696535/33554432:ℚ) (9597808648613,9597808648619) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (26405079/33554432:ℚ) (6840139609195,6840139609215) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw13,pw63,![pw207,pw208,pw209,pw210]⟩

private def gap16Cap : ℚ := pw129.cert.values.hi

private theorem gap16 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentGapBound_rational_uniform pw129 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010000 : CornerCheck form profiles criticalQ box_011010000 :=
  cornerCheck_leaf box_011010000 qloPos qBounds.1 qBounds.2 qOne.le
    pt27 pt53 pt33 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_011010001 : RayRectangle := box_01101000.half true true

private def pw211 := cornerPower qLo qHi (8472775/67108864:ℚ) (376277520850,376277520861) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (67024697/67108864:ℚ) (9980128914837,9980128914840) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (50247481/67108864:ℚ) (6321567041348,6321567041370) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw211,pw211,pw212,pw213]⟩

private def gap17Cap : ℚ := cornerSeparatedError qHi (1/16:ℚ) (1/8:ℚ) pw130.cert.values.hi

private theorem gap17 : MomentGapBound criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentGapBound_rational_separated pw130 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011010001 : CornerCheck form profiles criticalQ box_011010001 :=
  cornerCheck_leaf box_011010001 qloPos qBounds.1 qBounds.2 qOne.le
    pt53 pt50 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_01101000 : CornerCheck form profiles criticalQ box_01101000 :=
  cornerCheck_split box_01101000 true check_011010000 check_011010001

private def box_01101001 : RayRectangle := box_0110100.half true true

private def pw214 := cornerPower qLo qHi (13598129/67108864:ℚ) (796424003044,796424003061) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (5209521/67108864:ℚ) (174068426772,174068426780) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (70287951/67108864:ℚ) (10761165849356,10761165849364) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (45122127/67108864:ℚ) (5330498204828,5330498204854) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw13,pw34,![pw214,pw215,pw216,pw217]⟩

private theorem check_01101001 : CornerCheck form profiles criticalQ box_01101001 :=
  cornerCheck_leaf box_01101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt50 pt51 pt55 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_0110100 : CornerCheck form profiles criticalQ box_0110100 :=
  cornerCheck_split box_0110100 true check_01101000 check_01101001

private def box_0110101 : RayRectangle := box_011010.half false true

private def box_01101010 : RayRectangle := box_0110101.half true false

private def box_011010100 : RayRectangle := box_01101010.half false false

private def box_0110101000 : RayRectangle := box_011010100.half true false

private def pw218 := cornerPower qLo qHi (15288343/134217728:ℚ) (319645044815,319645044826) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (127317993/134217728:ℚ) (9197557309262,9197557309270) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (110540777/134217728:ℚ) (7352036920006,7352036920025) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw63,pw63,![pw218,pw218,pw219,pw220]⟩

private theorem check_0110101000 : CornerCheck form profiles criticalQ box_0110101000 :=
  cornerCheck_leaf box_0110101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt33 pt54 pt37 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_0110101001 : RayRectangle := box_011010100.half true true

private def pw221 := cornerPower qLo qHi (20413697/134217728:ℚ) (505449584217,505449584230) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (12025089/134217728:ℚ) (218474411835,218474411844) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (130581247/134217728:ℚ) (9573987791096,9573987791102) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (105415423/134217728:ℚ) (6819120366340,6819120366361) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw221,pw222,pw223,pw224]⟩

private theorem check_0110101001 : CornerCheck form profiles criticalQ box_0110101001 :=
  cornerCheck_leaf box_0110101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt54 pt55 pt57 pt58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_011010100 : CornerCheck form profiles criticalQ box_011010100 :=
  cornerCheck_split box_011010100 true check_0110101000 check_0110101001

private def box_011010101 : RayRectangle := box_01101010.half false true

private def box_0110101010 : RayRectangle := box_011010101.half true false

private def box_01101010100 : RayRectangle := box_0110101010.half false false

private def pw225 := cornerPower qLo qHi (34044833/268435456:ℚ) (378986365803,378986365814) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (25656225/268435456:ℚ) (242045797203,242045797212) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (251167839/268435456:ℚ) (8999800060221,8999800060230) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (226002015/268435456:ℚ) (7613066231080,7613066231097) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw129,pw63,![pw225,pw226,pw227,pw228]⟩

private theorem check_01101010100 : CornerCheck form profiles criticalQ box_01101010100 :=
  cornerCheck_leaf box_01101010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt37 pt57 pt40 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap8Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_01101010101 : RayRectangle := box_0110101010.half false true

private def pw229 := cornerPower qLo qHi (9378245/67108864:ℚ) (441975934597,441975934609) (by decide +kernel)

private def pw230 := cornerPower qLo qHi (5183941/67108864:ℚ) (172715677976,172715677984) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (61924923/67108864:ℚ) (8803633740435,8803633740446) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (57730619/67108864:ℚ) (7877441370585,7877441370601) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw47,pw63,![pw229,pw230,pw231,pw232]⟩

private theorem check_01101010101 : CornerCheck form profiles criticalQ box_01101010101 :=
  cornerCheck_leaf box_01101010101 qloPos qBounds.1 qBounds.2 qOne.le
    pt40 pt59 pt41 pt60 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap9Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_0110101010 : CornerCheck form profiles criticalQ box_0110101010 :=
  cornerCheck_split box_0110101010 false check_01101010100 check_01101010101

private def box_0110101011 : RayRectangle := box_011010101.half true true

private def pw233 := cornerPower qLo qHi (5970461/33554432:ℚ) (648167131029,648167131044) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (1776157/33554432:ℚ) (94877279548,94877279554) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31778275/33554432:ℚ) (9174108309643,9174108309651) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (27583971/33554432:ℚ) (7330449750023,7330449750041) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw47,pw13,![pw233,pw234,pw235,pw236]⟩

private theorem check_0110101011 : CornerCheck form profiles criticalQ box_0110101011 :=
  cornerCheck_leaf box_0110101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt57 pt58 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_011010101 : CornerCheck form profiles criticalQ box_011010101 :=
  cornerCheck_split box_011010101 true check_0110101010 check_0110101011

private theorem check_01101010 : CornerCheck form profiles criticalQ box_01101010 :=
  cornerCheck_split box_01101010 false check_011010100 check_011010101

private def box_01101011 : RayRectangle := box_0110101.half true true

private def box_011010110 : RayRectangle := box_01101011.half false false

private def pw237 := cornerPower qLo qHi (30664405/134217728:ℚ) (963299042489,963299042507) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (5498581/134217728:ℚ) (63207790875,63207790880) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (137107755/134217728:ℚ) (10343423099612,10343423099617) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (95164715/134217728:ℚ) (5798442011947,5798442011971) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw63,pw34,![pw237,pw238,pw239,pw240]⟩

private theorem check_011010110 : CornerCheck form profiles criticalQ box_011010110 :=
  cornerCheck_leaf box_011010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt55 pt56 pt58 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap6Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_011010111 : RayRectangle := box_01101011.half false true

private def pw241 := cornerPower qLo qHi (4266569/16777216:ℚ) (1141605676576,1141605676596) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (72265/16777216:ℚ) (1779543347,1779543350) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (16704951/16777216:ℚ) (9931816498409,9931816498413) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (12510647/16777216:ℚ) (6280759727754,6280759727776) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw47,pw34,![pw241,pw242,pw243,pw244]⟩

private theorem check_011010111 : CornerCheck form profiles criticalQ box_011010111 :=
  cornerCheck_leaf box_011010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt58 pt62 pt61 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap7Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_01101011 : CornerCheck form profiles criticalQ box_01101011 :=
  cornerCheck_split box_01101011 false check_011010110 check_011010111

private theorem check_0110101 : CornerCheck form profiles criticalQ box_0110101 :=
  cornerCheck_split box_0110101 true check_01101010 check_01101011

private theorem check_011010 : CornerCheck form profiles criticalQ box_011010 :=
  cornerCheck_split box_011010 false check_0110100 check_0110101

private def box_011011 : RayRectangle := box_01101.half true true

private def box_0110110 : RayRectangle := box_011011.half false false

private def pw245 := cornerPower qLo qHi (23848837/67108864:ℚ) (1940243548371,1940243548395) (by decide +kernel)

private def pw246 := cornerPower qLo qHi (1316987/67108864:ℚ) (19685867421,19685867425) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (76814459/67108864:ℚ) (12387361053335,12387361053356) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (34871419/67108864:ℚ) (3543063109666,3543063109693) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw245,pw246,pw247,pw248]⟩

private theorem check_0110110 : CornerCheck form profiles criticalQ box_0110110 :=
  cornerCheck_leaf box_0110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt51 pt52 pt56 pt64 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap4Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_0110111 : RayRectangle := box_011011.half false true

private def pw249 := cornerPower qLo qHi (3414623/8388608:ℚ) (2406104151600,2406104151626) (by decide +kernel)

private def pw250 := cornerPower qLo qHi (779681/8388608:ℚ) (231568011444,231568011453) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (9168289/8388608:ℚ) (11512695218100,11512695218114) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (4973985/8388608:ℚ) (4367537140134,4367537140162) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw47,pw15,![pw249,pw250,pw251,pw252]⟩

private theorem check_0110111 : CornerCheck form profiles criticalQ box_0110111 :=
  cornerCheck_leaf box_0110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt56 pt64 pt63 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap5Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_011011 : CornerCheck form profiles criticalQ box_011011 :=
  cornerCheck_split box_011011 false check_0110110 check_0110111

private theorem check_01101 : CornerCheck form profiles criticalQ box_01101 :=
  cornerCheck_split box_01101 true check_011010 check_011011

private theorem check_0110 : CornerCheck form profiles criticalQ box_0110 :=
  cornerCheck_split box_0110 false check_01100 check_01101

private def box_0111 : RayRectangle := box_011.half true true

private def box_01110 : RayRectangle := box_0111.half false false

private def pw253 := cornerPower qLo qHi (20441053/33554432:ℚ) (4558712116431,4558712116458) (by decide +kernel)

private def pw254 := cornerPower qLo qHi (4724771/33554432:ℚ) (447313348603,447313348615) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (46667811/33554432:ℚ) (16868391672770,16868391672832) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw253,pw254,pw255,pw254]⟩

private theorem check_01110 : CornerCheck form profiles criticalQ box_01110 :=
  cornerCheck_leaf box_01110 qloPos qBounds.1 qBounds.2 qOne.le
    pt46 pt48 pt52 pt66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap2Cap) (ey:=gap13Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel)

private def box_01111 : RayRectangle := box_0111.half false true

private def box_011110 : RayRectangle := box_01111.half true false

private def pw256 := cornerPower qLo qHi (15315699/33554432:ℚ) (2884968385108,2884968385135) (by decide +kernel)

private def pw257 := cornerPower qLo qHi (1461517/33554432:ℚ) (69654887055,69654887060) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (43404557/33554432:ℚ) (15037502927021,15037502927065) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (9850125/33554432:ℚ) (1433215656474,1433215656496) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw34,pw3,![pw256,pw257,pw258,pw259]⟩

private def pw260 := cornerPower qLo qHi (9391923/16777216:ℚ) (3986982532416,3986982532444) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (3190989/16777216:ℚ) (720389884507,720389884522) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (19968205/16777216:ℚ) (13178120867023,13178120867051) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7385293/16777216:ℚ) (2723925214681,2723925214708) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw47,pw3,![pw260,pw261,pw262,pw263]⟩

private def gap18Cap : ℚ := cornerSeparatedError qHi (1/2:ℚ) (3/4:ℚ) pw23.cert.values.hi

private theorem gap18 : MomentGapBound criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentGapBound_rational_separated pw23 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011110 : CornerCheck form profiles criticalQ box_011110 :=
  cornerCheck_leaf box_011110 qloPos qBounds.1 qBounds.2 qOne.le
    pt52 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_011111 : RayRectangle := box_01111.half true true

private def pw264 := cornerPower qLo qHi (1494325/2097152:ℚ) (5844098636137,5844098636161) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (602827/2097152:ℚ) (1386252430120,1386252430141) (by decide +kernel)

private def pw266 := cornerPower qLo qHi (2699979/2097152:ℚ) (14925149561712,14925149561756) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw47,pw0,![pw264,pw265,pw266,pw265]⟩

private def gap19Cap : ℚ := cornerSeparatedError qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap19 : MomentGapBound criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentGapBound_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_011111 : CornerCheck form profiles criticalQ box_011111 :=
  cornerCheck_leaf box_011111 qloPos qBounds.1 qBounds.2 qOne.le
    pt67 pt66 pt68 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap3Cap) (ey:=gap19Cap)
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

private def box_10000 : RayRectangle := box_1000.half false false

private def pw267 := cornerPower qLo qHi (13625485/33554432:ℚ) (2396894789684,2396894789710) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (11540339/33554432:ℚ) (1842129815485,1842129815509) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (55568525/33554432:ℚ) (22244977153690,22244977153813) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw267,pw268,pw267,pw269]⟩

private def pw270 := cornerPower qLo qHi (3374777/33554432:ℚ) (262417189758,262417189768) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (5013831/33554432:ℚ) (491457923155,491457923168) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (20151993/33554432:ℚ) (4456960253284,4456960253311) (by decide +kernel)

private def pw273 := cornerPower qLo qHi (45317817/33554432:ℚ) (16101556595155,16101556595209) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw34,pw15,![pw270,pw271,pw272,pw273]⟩

private theorem check_10000 : CornerCheck form profiles criticalQ box_10000 :=
  cornerCheck_leaf box_10000 qloPos qBounds.1 qBounds.2 qOne.le
    pt20 pt24 pt70 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_10001 : RayRectangle := box_1000.half false true

private def pw274 := cornerPower qLo qHi (5078669/16777216:ℚ) (1504707311986,1504707312008) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (3309939/16777216:ℚ) (763413933901,763413933917) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (30244493/16777216:ℚ) (25446834607757,25446834607920) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw274,pw275,pw274,pw276]⟩

private def pw277 := cornerPower qLo qHi (46685/16777216:ℚ) (890350313,890350316) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (8341923/16777216:ℚ) (3303978666322,3303978666350) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (25119139/16777216:ℚ) (18959196129897,18959196129982) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw277,pw277,pw278,pw279]⟩

private theorem check_10001 : CornerCheck form profiles criticalQ box_10001 :=
  cornerCheck_leaf box_10001 qloPos qBounds.1 qBounds.2 qOne.le
    pt70 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private theorem check_1000 : CornerCheck form profiles criticalQ box_1000 :=
  cornerCheck_split box_1000 false check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def box_1001000 : RayRectangle := box_100100.half false false

private def pw280 := cornerPower qLo qHi (10217701/67108864:ℚ) (506301643825,506301643838) (by decide +kernel)

private def pw281 := cornerPower qLo qHi (14948123/67108864:ℚ) (925333309647,925333309665) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (43772133/67108864:ℚ) (5079947318407,5079947318433) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (85715173/67108864:ℚ) (14738264875607,14738264875648) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw280,pw281,pw282,pw283]⟩

private def pw284 := cornerPower qLo qHi (33007/67108864:ℚ) (57104261,57104264) (by decide +kernel)

private def pw285 := cornerPower qLo qHi (8421615/67108864:ℚ) (372682811173,372682811184) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (50298641/67108864:ℚ) (6331771483618,6331771483641) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (75464465/67108864:ℚ) (12044085396763,12044085396781) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw13,pw34,![pw284,pw285,pw286,pw287]⟩

private theorem check_1001000 : CornerCheck form profiles criticalQ box_1001000 :=
  cornerCheck_leaf box_1001000 qloPos qBounds.1 qBounds.2 qOne.le
    pt24 pt29 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_1001001 : RayRectangle := box_100100.half false true

private def pw288 := cornerPower qLo qHi (1750577/33554432:ℚ) (92720709890,92720709896) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (23415247/33554432:ℚ) (5653895657997,5653895658022) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (40192463/33554432:ℚ) (13312288034891,13312288034920) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw34,pw34,![pw288,pw288,pw289,pw290]⟩

private theorem check_1001001 : CornerCheck form profiles criticalQ box_1001001 :=
  cornerCheck_leaf box_1001001 qloPos qBounds.1 qBounds.2 qOne.le
    pt74 pt75 pt71 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private theorem check_100100 : CornerCheck form profiles criticalQ box_100100 :=
  cornerCheck_split box_100100 false check_1001000 check_1001001

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw291 := cornerPower qLo qHi (5158361/67108864:ℚ) (171366828243,171366828251) (by decide +kernel)

private def pw292 := cornerPower qLo qHi (53561895/67108864:ℚ) (6995104484079,6995104484099) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (70339111/67108864:ℚ) (10773582955829,10773582955837) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw291,pw291,pw292,pw293]⟩

private theorem check_10010100 : CornerCheck form profiles criticalQ box_10010100 :=
  cornerCheck_leaf box_10010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt29 pt34 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw294 := cornerPower qLo qHi (6848575/134217728:ℚ) (89515065771,89515065777) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (15237183/134217728:ℚ) (317951363804,317951363815) (by decide +kernel)

private def pw296 := cornerPower qLo qHi (110591937/134217728:ℚ) (7357430703056,7357430703074) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (135757761/134217728:ℚ) (10182470170774,10182470170779) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw294,pw295,pw296,pw297]⟩

private def pw298 := cornerPower qLo qHi (11973929/134217728:ℚ) (217003045755,217003045764) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (113855191/134217728:ℚ) (7704478729658,7704478729674) (by decide +kernel)

private def pw300 := cornerPower qLo qHi (130632407/134217728:ℚ) (9579933605454,9579933605459) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw63,pw63,![pw298,pw298,pw299,pw300]⟩

private theorem check_1001010100 : CornerCheck form profiles criticalQ box_1001010100 :=
  cornerCheck_leaf box_1001010100 qloPos qBounds.1 qBounds.2 qOne.le
    pt34 pt38 pt78 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap6Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw301 := cornerPower qLo qHi (20479711/268435456:ℚ) (169347566072,169347566080) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (28868319/268435456:ℚ) (291805301644,291805301654) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (231178529/268435456:ℚ) (7891290058749,7891290058765) (by decide +kernel)

private def pw304 := cornerPower qLo qHi (256344353/268435456:ℚ) (9295552208327,9295552208335) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw129,pw63,![pw301,pw302,pw303,pw304]⟩

private def pw305 := cornerPower qLo qHi (30730419/268435456:ℚ) (322195991542,322195991553) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (22341811/268435456:ℚ) (194393573479,194393573487) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (237705037/268435456:ℚ) (8247296571604,8247296571618) (by decide +kernel)

private def pw308 := cornerPower qLo qHi (246093645/268435456:ℚ) (8713333559577,8713333559588) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw129,pw47,![pw305,pw306,pw307,pw308]⟩

private def gap20Cap : ℚ := pw162.cert.values.hi

private theorem gap20 : MomentGapBound criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentGapBound_rational_uniform pw162 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101010 : CornerCheck form profiles criticalQ box_10010101010 :=
  cornerCheck_leaf box_10010101010 qloPos qBounds.1 qBounds.2 qOne.le
    pt38 pt41 pt80 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw309 := cornerPower qLo qHi (17099283/134217728:ℚ) (381702375535,381702375546) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (8710675/134217728:ℚ) (131053310171,131053310178) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (117118445/134217728:ℚ) (8057394941680,8057394941694) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (125507053/134217728:ℚ) (8991070805527,8991070805536) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw63,pw47,![pw309,pw310,pw311,pw312]⟩

private def gap21Cap : ℚ := cornerSeparatedError qHi (1/32:ℚ) (1/16:ℚ) pw163.cert.values.hi

private theorem gap21 : MomentGapBound criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentGapBound_rational_separated pw163 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private theorem check_10010101011 : CornerCheck form profiles criticalQ box_10010101011 :=
  cornerCheck_leaf box_10010101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt80 pt81 pt79 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap7Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel)

private theorem check_1001010101 : CornerCheck form profiles criticalQ box_1001010101 :=
  cornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : CornerCheck form profiles criticalQ box_100101010 :=
  cornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw313 := cornerPower qLo qHi (10283715/67108864:ℚ) (511495983508,511495983521) (by decide +kernel)

private def pw314 := cornerPower qLo qHi (1895107/67108864:ℚ) (35047854865,35047854870) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (56825149/67108864:ℚ) (7682514911960,7682514911977) (by decide +kernel)

private def pw316 := cornerPower qLo qHi (65213757/67108864:ℚ) (9556129143910,9556129143916) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw13,pw47,![pw313,pw314,pw315,pw316]⟩

private theorem check_100101011 : CornerCheck form profiles criticalQ box_100101011 :=
  cornerCheck_leaf box_100101011 qloPos qBounds.1 qBounds.2 qOne.le
    pt78 pt82 pt77 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_10010101 : CornerCheck form profiles criticalQ box_10010101 :=
  cornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : CornerCheck form profiles criticalQ box_1001010 :=
  cornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def box_10010110 : RayRectangle := box_1001011.half true false

private def pw317 := cornerPower qLo qHi (2156627/16777216:ℚ) (387155835881,387155835893) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (59475/16777216:ℚ) (1306865691,1306865694) (by decide +kernel)

private def pw319 := cornerPower qLo qHi (12523437/16777216:ℚ) (6290939821257,6290939821280) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (18814893/16777216:ℚ) (11992297020391,11992297020409) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw34,pw13,![pw317,pw318,pw319,pw320]⟩

private theorem check_10010110 : CornerCheck form profiles criticalQ box_10010110 :=
  cornerCheck_leaf box_10010110 qloPos qBounds.1 qBounds.2 qOne.le
    pt75 pt77 pt76 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap4Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel)

private def box_10010111 : RayRectangle := box_1001011.half true true

private def pw321 := cornerPower qLo qHi (6875931/33554432:ℚ) (810742015342,810742015358) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (1512677/33554432:ℚ) (73558798792,73558798797) (by decide +kernel)

private def pw323 := cornerPower qLo qHi (26678501/33554432:ℚ) (6952740387674,6952740387694) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (35067109/33554432:ℚ) (10723884936404,10723884936412) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw34,pw47,![pw321,pw322,pw323,pw324]⟩

private theorem check_10010111 : CornerCheck form profiles criticalQ box_10010111 :=
  cornerCheck_leaf box_10010111 qloPos qBounds.1 qBounds.2 qOne.le
    pt77 pt83 pt84 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap5Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel)

private theorem check_1001011 : CornerCheck form profiles criticalQ box_1001011 :=
  cornerCheck_split box_1001011 true check_10010110 check_10010111

private theorem check_100101 : CornerCheck form profiles criticalQ box_100101 :=
  cornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : CornerCheck form profiles criticalQ box_10010 :=
  cornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def box_100110 : RayRectangle := box_10011.half true false

private def pw325 := cornerPower qLo qHi (1304681/8388608:ℚ) (523668185447,523668185460) (by decide +kernel)

private def pw326 := cornerPower qLo qHi (792471/8388608:ℚ) (237617591006,237617591015) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (4986775/8388608:ℚ) (4385350590869,4385350590896) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (11278231/8388608:ℚ) (15986325430372,15986325430426) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw15,pw34,![pw325,pw326,pw327,pw328]⟩

private theorem check_100110 : CornerCheck form profiles criticalQ box_100110 :=
  cornerCheck_leaf box_100110 qloPos qBounds.1 qBounds.2 qOne.le
    pt71 pt76 pt73 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_100111 : RayRectangle := box_10011.half true true

private def pw329 := cornerPower qLo qHi (5172039/16777216:ℚ) (1548788331592,1548788331614) (by decide +kernel)

private def pw330 := cornerPower qLo qHi (3216569/16777216:ℚ) (729564286648,729564286664) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (11605177/16777216:ℚ) (5575682309824,5575682309848) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (19993785/16777216:ℚ) (13204887679314,13204887679341) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw15,pw47,![pw329,pw330,pw331,pw332]⟩

private theorem check_100111 : CornerCheck form profiles criticalQ box_100111 :=
  cornerCheck_leaf box_100111 qloPos qBounds.1 qBounds.2 qOne.le
    pt76 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

private theorem check_10011 : CornerCheck form profiles criticalQ box_10011 :=
  cornerCheck_split box_10011 true check_100110 check_100111

private theorem check_1001 : CornerCheck form profiles criticalQ box_1001 :=
  cornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : CornerCheck form profiles criticalQ box_100 :=
  cornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def box_1010 : RayRectangle := box_101.half true false

private def pw333 := cornerPower qLo qHi (805261/8388608:ℚ) (243724556505,243724556514) (by decide +kernel)

private def pw334 := cornerPower qLo qHi (17582477/8388608:ℚ) (32314046683468,32314046683726) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw333,pw333,pw333,pw334]⟩

private def pw335 := cornerPower qLo qHi (219677/1048576:ℚ) (839659422943,839659422960) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (304611/1048576:ℚ) (1409632866851,1409632866872) (by decide +kernel)

private def pw337 := cornerPower qLo qHi (1877475/1048576:ℚ) (25174143244388,25174143244548) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw335,pw336,pw336,pw337]⟩

private theorem check_1010 : CornerCheck form profiles criticalQ box_1010 :=
  cornerCheck_leaf box_1010 qloPos qBounds.1 qBounds.2 qOne.le
    pt72 pt73 pt88 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap11Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel)

private def box_1011 : RayRectangle := box_101.half true true

private def box_10110 : RayRectangle := box_1011.half true false

private def pw338 := cornerPower qLo qHi (6077509/16777216:ℚ) (2000048811369,2000048811393) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (6505403/16777216:ℚ) (2227788766833,2227788766859) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (27476923/16777216:ℚ) (21856235626600,21856235626718) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw0,pw34,![pw338,pw339,pw339,pw340]⟩

private theorem check_10110 : CornerCheck form profiles criticalQ box_10110 :=
  cornerCheck_leaf box_10110 qloPos qBounds.1 qBounds.2 qOne.le
    pt73 pt86 pt89 pt90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap2Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel)

private def box_10111 : RayRectangle := box_1011.half true true

private def pw341 := cornerPower qLo qHi (4320093/8388608:ℚ) (3493163170222,3493163170250) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (4068515/8388608:ℚ) (3176283276303,3176283276330) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (12457123/8388608:ℚ) (18714671414307,18714671414389) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw0,pw47,![pw341,pw342,pw342,pw343]⟩

private theorem check_10111 : CornerCheck form profiles criticalQ box_10111 :=
  cornerCheck_leaf box_10111 qloPos qBounds.1 qBounds.2 qOne.le
    pt86 pt87 pt90 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap3Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel)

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

private def pw344 := cornerPower qLo qHi (40981127/268435456:ℚ) (508469466838,508469466851) (by decide +kernel)

private def pw345 := cornerPower qLo qHi (15815303/268435456:ℚ) (112427556498,112427556505) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (244231545/268435456:ℚ) (8609067557814,8609067557826) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (235842937/268435456:ℚ) (8145132559750,8145132559764) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw129,pw63,![pw344,pw345,pw346,pw347]⟩

private theorem check_11000000000 : CornerCheck form profiles criticalQ box_11000000000 :=
  cornerCheck_leaf box_11000000000 qloPos qBounds.1 qBounds.2 qOne.le
    pt41 pt60 pt81 pt92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap20Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private def box_11000000001 : RayRectangle := box_1100000000.half false true

private def pw348 := cornerPower qLo qHi (22224637/134217728:ℚ) (578340469815,578340469829) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (5447421/134217728:ℚ) (62278215691,62278215696) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (120381699/134217728:ℚ) (8416110904543,8416110904555) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw63,pw63,![pw348,pw349,pw350,pw350]⟩

private theorem check_11000000001 : CornerCheck form profiles criticalQ box_11000000001 :=
  cornerCheck_leaf box_11000000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt81 pt92 pt82 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap21Cap) (ey:=gap16Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel)

private theorem check_1100000000 : CornerCheck form profiles criticalQ box_1100000000 :=
  cornerCheck_split box_1100000000 false check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half true true

private def pw351 := cornerPower qLo qHi (27349991/134217728:ℚ) (803571239587,803571239604) (by decide +kernel)

private def pw352 := cornerPower qLo qHi (2184167/134217728:ℚ) (14630408830,14630408833) (by decide +kernel)

private def pw353 := cornerPower qLo qHi (123644953/134217728:ℚ) (8780560830723,8780560830734) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (115256345/134217728:ℚ) (7855296682951,7855296682966) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw63,pw13,![pw351,pw352,pw353,pw354]⟩

private theorem check_1100000001 : CornerCheck form profiles criticalQ box_1100000001 :=
  cornerCheck_leaf box_1100000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt60 pt61 pt93 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap17Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel)

private theorem check_110000000 : CornerCheck form profiles criticalQ box_110000000 :=
  cornerCheck_split box_110000000 true check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half false true

private def pw355 := cornerPower qLo qHi (15409069/67108864:ℚ) (970964685509,970964685527) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (1368147/67108864:ℚ) (20911621291,20911621295) (by decide +kernel)

private def pw357 := cornerPower qLo qHi (60088403/67108864:ℚ) (8393418485600,8393418485613) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw355,pw356,pw357,pw357]⟩

private theorem check_110000001 : CornerCheck form profiles criticalQ box_110000001 :=
  cornerCheck_leaf box_110000001 qloPos qBounds.1 qBounds.2 qOne.le
    pt82 pt94 pt83 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private theorem check_11000000 : CornerCheck form profiles criticalQ box_11000000 :=
  cornerCheck_split box_11000000 false check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half true true

private def box_110000010 : RayRectangle := box_11000001.half false false

private def pw358 := cornerPower qLo qHi (37600699/134217728:ℚ) (1330845342694,1330845342715) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (4342341/134217728:ℚ) (43478007601,43478007606) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (130171461/134217728:ℚ) (9526411652553,9526411652559) (by decide +kernel)

private def pw361 := cornerPower qLo qHi (105005637/134217728:ℚ) (6777153554288,6777153554309) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw63,pw34,![pw358,pw359,pw360,pw361]⟩

private theorem check_110000010 : CornerCheck form profiles criticalQ box_110000010 :=
  cornerCheck_leaf box_110000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt61 pt63 pt94 pt96 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap16Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private def box_110000011 : RayRectangle := box_11000001.half false true

private def pw362 := cornerPower qLo qHi (20534423/67108864:ℚ) (1530586693559,1530586693581) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (4631401/67108864:ℚ) (144461309813,144461309820) (by decide +kernel)

private def pw364 := cornerPower qLo qHi (63351657/67108864:ℚ) (9127276624030,9127276624038) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (54963049/67108864:ℚ) (7287345738557,7287345738576) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw13,pw34,![pw362,pw363,pw364,pw365]⟩

private theorem check_110000011 : CornerCheck form profiles criticalQ box_110000011 :=
  cornerCheck_leaf box_110000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt94 pt96 pt95 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap17Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap17) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_11000001 : CornerCheck form profiles criticalQ box_11000001 :=
  cornerCheck_split box_11000001 false check_110000010 check_110000011

private theorem check_1100000 : CornerCheck form profiles criticalQ box_1100000 :=
  cornerCheck_split box_1100000 true check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half false true

private def box_11000010 : RayRectangle := box_1100001.half true false

private def pw366 := cornerPower qLo qHi (589913/2097152:ℚ) (1339479828962,1339479828983) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (196519/2097152:ℚ) (234585603889,234585603898) (by decide +kernel)

private def pw368 := cornerPower qLo qHi (1769383/2097152:ℚ) (7638656745924,7638656745941) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (2031527/2097152:ℚ) (9508585829402,9508585829408) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw34,pw13,![pw366,pw367,pw368,pw369]⟩

private theorem check_11000010 : CornerCheck form profiles criticalQ box_11000010 :=
  cornerCheck_leaf box_11000010 qloPos qBounds.1 qBounds.2 qOne.le
    pt83 pt95 pt85 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_11000011 : RayRectangle := box_1100001.half true true

private def pw370 := cornerPower qLo qHi (12001285/33554432:ℚ) (1960104152122,1960104152147) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (4775931/33554432:ℚ) (455014431746,455014431758) (by decide +kernel)

private def pw372 := cornerPower qLo qHi (29941755/33554432:ℚ) (8348101524724,8348101524737) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw34,pw34,![pw370,pw371,pw372,pw372]⟩

private theorem check_11000011 : CornerCheck form profiles criticalQ box_11000011 :=
  cornerCheck_leaf box_11000011 qloPos qBounds.1 qBounds.2 qOne.le
    pt95 pt97 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_1100001 : CornerCheck form profiles criticalQ box_1100001 :=
  cornerCheck_split box_1100001 true check_11000010 check_11000011

private theorem check_110000 : CornerCheck form profiles criticalQ box_110000 :=
  cornerCheck_split box_110000 false check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half true true

private def box_1100010 : RayRectangle := box_110001.half false false

private def pw373 := cornerPower qLo qHi (30785131/67108864:ℚ) (2907950867115,2907950867142) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (11157909/67108864:ℚ) (582105710817,582105710831) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (69878165/67108864:ℚ) (10661897051808,10661897051816) (by decide +kernel)

private def pw376 := cornerPower qLo qHi (44712341/67108864:ℚ) (5253974186355,5253974186381) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw13,pw15,![pw373,pw374,pw375,pw376]⟩

private theorem check_1100010 : CornerCheck form profiles criticalQ box_1100010 :=
  cornerCheck_leaf box_1100010 qloPos qBounds.1 qBounds.2 qOne.le
    pt63 pt65 pt97 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private def box_1100011 : RayRectangle := box_110001.half false true

private def pw377 := cornerPower qLo qHi (17126639/33554432:ℚ) (3444036315418,3444036315446) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (8039185/33554432:ℚ) (1038653640866,1038653640885) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (33205009/33554432:ℚ) (9835451517278,9835451517283) (by decide +kernel)

private def pw380 := cornerPower qLo qHi (24816401/33554432:ℚ) (6199438123880,6199438123903) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw34,pw15,![pw377,pw378,pw379,pw380]⟩

private theorem check_1100011 : CornerCheck form profiles criticalQ box_1100011 :=
  cornerCheck_leaf box_1100011 qloPos qBounds.1 qBounds.2 qOne.le
    pt97 pt100 pt99 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_110001 : CornerCheck form profiles criticalQ box_110001 :=
  cornerCheck_split box_110001 false check_1100010 check_1100011

private theorem check_11000 : CornerCheck form profiles criticalQ box_11000 :=
  cornerCheck_split box_11000 true check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half false true

private def box_110010 : RayRectangle := box_11001.half true false

private def box_1100100 : RayRectangle := box_110010.half true false

private def pw381 := cornerPower qLo qHi (12906755/33554432:ℚ) (2199616817353,2199616817379) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (8064765/33554432:ℚ) (1043896667542,1043896667561) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (24841981/33554432:ℚ) (6209569395438,6209569395461) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (37424893/33554432:ℚ) (11888967591170,11888967591186) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw15,pw13,![pw381,pw382,pw383,pw384]⟩

private theorem check_1100100 : CornerCheck form profiles criticalQ box_1100100 :=
  cornerCheck_leaf box_1100100 qloPos qBounds.1 qBounds.2 qOne.le
    pt85 pt98 pt87 pt102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap14Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel)

private def box_1100101 : RayRectangle := box_110010.half true true

private def pw385 := cornerPower qLo qHi (1933679/4194304:ℚ) (2931000582790,2931000582817) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (1212049/4194304:ℚ) (1397924608254,1397924608275) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (3309201/4194304:ℚ) (6868297511629,6868297511649) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (4357777/4194304:ℚ) (10624743575175,10624743575182) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw15,pw34,![pw385,pw386,pw387,pw388]⟩

private theorem check_1100101 : CornerCheck form profiles criticalQ box_1100101 :=
  cornerCheck_leaf box_1100101 qloPos qBounds.1 qBounds.2 qOne.le
    pt98 pt99 pt102 pt103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap15Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel)

private theorem check_110010 : CornerCheck form profiles criticalQ box_110010 :=
  cornerCheck_split box_110010 true check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half true true

private def pw389 := cornerPower qLo qHi (10297393/16777216:ℚ) (4613172196125,4613172196152) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (6479823/16777216:ℚ) (2213920592040,2213920592066) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (14868431/16777216:ℚ) (8257739561081,8257739561095) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw389,pw390,pw391,pw391]⟩

private theorem check_110011 : CornerCheck form profiles criticalQ box_110011 :=
  cornerCheck_leaf box_110011 qloPos qBounds.1 qBounds.2 qOne.le
    pt99 pt101 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_11001 : CornerCheck form profiles criticalQ box_11001 :=
  cornerCheck_split box_11001 true check_110010 check_110011

private theorem check_1100 : CornerCheck form profiles criticalQ box_1100 :=
  cornerCheck_split box_1100 false check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def box_110100 : RayRectangle := box_11010.half true false

private def box_1101000 : RayRectangle := box_110100.half false false

private def pw392 := cornerPower qLo qHi (41035839/67108864:ℚ) (4585912319588,4585912319615) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (17684417/67108864:ℚ) (1207833113644,1207833113665) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (76404673/67108864:ℚ) (12282784755906,12282784755926) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (34461633/67108864:ℚ) (3477299193156,3477299193184) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw392,pw393,pw394,pw395]⟩

private theorem check_1101000 : CornerCheck form profiles criticalQ box_1101000 :=
  cornerCheck_leaf box_1101000 qloPos qBounds.1 qBounds.2 qOne.le
    pt65 pt68 pt100 pt105 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap14Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_1101001 : RayRectangle := box_110100.half false true

private def pw396 := cornerPower qLo qHi (22251993/33554432:ℚ) (5215222487767,5215222487793) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (11302439/33554432:ℚ) (1782305040988,1782305041011) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (36468263/33554432:ℚ) (11410914847995,11410914848008) (by decide +kernel)

private def pw399 := cornerPower qLo qHi (19691047/33554432:ℚ) (4296463870562,4296463870589) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw34,pw3,![pw396,pw397,pw398,pw399]⟩

private theorem check_1101001 : CornerCheck form profiles criticalQ box_1101001 :=
  cornerCheck_leaf box_1101001 qloPos qBounds.1 qBounds.2 qOne.le
    pt100 pt105 pt101 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap15Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private theorem check_110100 : CornerCheck form profiles criticalQ box_110100 :=
  cornerCheck_split box_110100 false check_1101000 check_1101001

private def box_110101 : RayRectangle := box_11010.half true true

private def pw400 := cornerPower qLo qHi (27377347/33554432:ℚ) (7243609700899,7243609700918) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (14565693/33554432:ℚ) (2664280145418,2664280145444) (by decide +kernel)

private def pw402 := cornerPower qLo qHi (39731517/33554432:ℚ) (13071122306651,13071122306678) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw34,pw0,![pw400,pw401,pw402,pw401]⟩

private theorem check_110101 : CornerCheck form profiles criticalQ box_110101 :=
  cornerCheck_leaf box_110101 qloPos qBounds.1 qBounds.2 qOne.le
    pt68 pt69 pt106 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap10Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_11010 : CornerCheck form profiles criticalQ box_11010 :=
  cornerCheck_split box_11010 true check_110100 check_110101

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def pw403 := cornerPower qLo qHi (6430035/8388608:ℚ) (6561059516262,6561059516284) (by decide +kernel)

private def pw404 := cornerPower qLo qHi (4055725/8388608:ℚ) (3160471772803,3160471772831) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (8250029/8388608:ℚ) (9739433743703,9739433743708) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (6152877/8388608:ℚ) (6118508331744,6118508331767) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw403,pw404,pw405,pw406]⟩

private theorem check_110110 : CornerCheck form profiles criticalQ box_110110 :=
  cornerCheck_leaf box_110110 qloPos qBounds.1 qBounds.2 qOne.le
    pt101 pt106 pt104 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_110111 : RayRectangle := box_11011.half true true

private def pw407 := cornerPower qLo qHi (15422747/16777216:ℚ) (8750979868619,8750979868630) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (9743077/16777216:ℚ) (4225821898656,4225821898684) (by decide +kernel)

private def pw409 := cornerPower qLo qHi (18131685/16777216:ℚ) (11309468436188,11309468436201) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw407,pw408,pw409,pw408]⟩

private theorem check_110111 : CornerCheck form profiles criticalQ box_110111 :=
  cornerCheck_leaf box_110111 qloPos qBounds.1 qBounds.2 qOne.le
    pt106 pt107 pt108 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap12Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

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

private def pw410 := cornerPower qLo qHi (13812225/33554432:ℚ) (2449168998848,2449168998874) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (11353599/33554432:ℚ) (1795108685740,1795108685763) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (19742207/33554432:ℚ) (4314169919564,4314169919591) (by decide +kernel)

private def pw413 := cornerPower qLo qHi (44908031/33554432:ℚ) (15871400002868,15871400002920) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw3,pw47,![pw410,pw411,pw412,pw413]⟩

private def pw414 := cornerPower qLo qHi (18937579/33554432:ℚ) (4038824692799,4038824692827) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (14616853/33554432:ℚ) (2679127325260,2679127325286) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (23005461/33554432:ℚ) (5497871806122,5497871806147) (by decide +kernel)

private def pw417 := cornerPower qLo qHi (39782677/33554432:ℚ) (13097808753807,13097808753834) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw3,pw34,![pw414,pw415,pw416,pw417]⟩

private theorem check_111000 : CornerCheck form profiles criticalQ box_111000 :=
  cornerCheck_leaf box_111000 qloPos qBounds.1 qBounds.2 qOne.le
    pt87 pt103 pt110 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap18Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private def box_111001 : RayRectangle := box_11100.half false true

private def pw418 := cornerPower qLo qHi (11202863/16777216:ℚ) (5272444861145,5272444861171) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (9768657/16777216:ℚ) (4243420081688,4243420081715) (by decide +kernel)

private def pw420 := cornerPower qLo qHi (22351569/16777216:ℚ) (15756780890821,15756780890872) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw0,pw34,![pw418,pw419,pw419,pw420]⟩

private theorem check_111001 : CornerCheck form profiles criticalQ box_111001 :=
  cornerCheck_leaf box_111001 qloPos qBounds.1 qBounds.2 qOne.le
    pt110 pt111 pt91 pt112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap19Cap) (ey:=gap10Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel)

private theorem check_11100 : CornerCheck form profiles criticalQ box_11100 :=
  cornerCheck_split box_11100 false check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half true true

private def pw421 := cornerPower qLo qHi (3441385/4194304:ℚ) (7308184329119,7308184329137) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (2850071/4194304:ℚ) (5420465632150,5420465632176) (by decide +kernel)

private def pw423 := cornerPower qLo qHi (4947223/4194304:ℚ) (12991051944422,12991051944448) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw421,pw422,pw422,pw423]⟩

private theorem check_11101 : CornerCheck form profiles criticalQ box_11101 :=
  cornerCheck_leaf box_11101 qloPos qBounds.1 qBounds.2 qOne.le
    pt103 pt104 pt112 pt113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap12Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel)

private theorem check_1110 : CornerCheck form profiles criticalQ box_1110 :=
  cornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw424 := cornerPower qLo qHi (16328217/16777216:ℚ) (9579158224702,9579158224708) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (13031911/16777216:ℚ) (6700557309274,6700557309295) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (17226215/16777216:ℚ) (10427482465177,10427482465183) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw424,pw425,pw425,pw426]⟩

private theorem check_11110 : CornerCheck form profiles criticalQ box_11110 :=
  cornerCheck_leaf box_11110 qloPos qBounds.1 qBounds.2 qOne.le
    pt104 pt108 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap18Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel)

private def box_11111 : RayRectangle := box_1111.half true true

private def pw427 := cornerPower qLo qHi (9445447/8388608:ℚ) (12069166055627,12069166055645) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (7331769/8388608:ℚ) (8078107099890,8078107099904) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw427,pw428,pw428,pw428]⟩

private theorem check_11111 : CornerCheck form profiles criticalQ box_11111 :=
  cornerCheck_leaf box_11111 qloPos qBounds.1 qBounds.2 qOne.le
    pt108 pt109 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (ex:=gap13Cap) (ey:=gap19Cap)
    (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentGapBound_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel)

private theorem check_1111 : CornerCheck form profiles criticalQ box_1111 :=
  cornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : CornerCheck form profiles criticalQ box_111 :=
  cornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : CornerCheck form profiles criticalQ box_11 :=
  cornerCheck_split box_11 false check_110 check_111

private theorem check_1 : CornerCheck form profiles criticalQ box_1 :=
  cornerCheck_split box_1 true check_10 check_11

private theorem check_root : CornerCheck form profiles criticalQ box_root :=
  cornerCheck_split box_root false check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]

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

end HlawkaCompactBox1001Chart0
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 10 → Fin 4 → ℚ := ![![(91/300:ℚ), (91/300:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(19/60:ℚ), (29/100:ℚ), (59/300:ℚ), (59/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(119/300:ℚ), (29/100:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(119/300:ℚ), (19/60:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)]]
      let A : Fin 10 → Fin 3 → ℚ := ![![(159888783/500000000:ℚ), (170066439/500000000:ℚ), (85022389/250000000:ℚ)], ![(63955579/200000000:ℚ), (34001577/100000000:ℚ), (68041267/200000000:ℚ)], ![(279709439/1000000000:ℚ), (71859861/200000000:ℚ), (45123907/125000000:ℚ)], ![(27958681/100000000:ℚ), (178765681/500000000:ℚ), (90720457/250000000:ℚ)], ![(53029093/200000000:ℚ), (181787819/500000000:ℚ), (371278897/1000000000:ℚ)], ![(281639877/1000000000:ℚ), (362405633/1000000000:ℚ), (35595449/100000000:ℚ)], ![(140509787/500000000:ℚ), (356335207/1000000000:ℚ), (362645219/1000000000:ℚ)], ![(132833701/500000000:ℚ), (356991957/1000000000:ℚ), (377340641/1000000000:ℚ)], ![(249761347/1000000000:ℚ), (187460069/500000000:ℚ), (75063703/200000000:ℚ)], ![(249761347/1000000000:ℚ), (46224297/125000000:ℚ), (380444277/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 10,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(103/300:ℚ), (103/300:ℚ), (47/300:ℚ), (47/300:ℚ)], ![(103/300:ℚ), (103/300:ℚ), (59/300:ℚ), (7/60:ℚ)], ![(107/300:ℚ), (107/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(37/100:ℚ), (103/300:ℚ), (59/300:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (13/100:ℚ), (13/100:ℚ)], ![(119/300:ℚ), (103/300:ℚ), (17/100:ℚ), (9/100:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (31/300:ℚ), (31/300:ℚ)], ![(119/300:ℚ), (119/300:ℚ), (7/60:ℚ), (9/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(28580247/100000000:ℚ), (71419753/200000000:ℚ), (71419753/200000000:ℚ)], ![(28580247/100000000:ℚ), (178549409/500000000:ℚ), (44637339/125000000:ℚ)], ![(264762939/1000000000:ℚ), (91497353/250000000:ℚ), (369247649/1000000000:ℚ)], ![(264960631/1000000000:ℚ), (182807741/500000000:ℚ), (369423887/1000000000:ℚ)], ![(244764653/1000000000:ℚ), (188608761/500000000:ℚ), (15120713/40000000:ℚ)], ![(48727773/200000000:ℚ), (188073549/500000000:ℚ), (380214037/1000000000:ℚ)], ![(99315483/500000000:ℚ), (400684517/1000000000:ℚ), (400684517/1000000000:ℚ)], ![(99315483/500000000:ℚ), (200342257/500000000:ℚ), (10017113/25000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · refine ⟨cornerShift 0 HlawkaCompactBox1000Chart0.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1000Chart0.verified x y hx hy j
    fin_cases j <;> exact H
  · refine ⟨cornerShift 0 HlawkaCompactBox1001Chart0.center x y,?_⟩
    intro j
    have H := HlawkaCompactBox1001Chart0.verified x y hx hy j
    fin_cases j <;> exact H


#print axioms solution

