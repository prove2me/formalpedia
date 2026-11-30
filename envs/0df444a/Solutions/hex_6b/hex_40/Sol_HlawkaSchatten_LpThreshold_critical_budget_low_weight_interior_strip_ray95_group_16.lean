-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_16
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:40:08.37512+00:00
-- url     : https://prove2.me/submissions/36061fcd-5fb4-4958-b4a3-a10fc954de22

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

structure RayProfile where
  weights : Fin 4 → ℚ
  coefficients : Fin 3 → ℚ

def RayProfile.signed (p : RayProfile) : Fin (4+3) → ℚ :=
  Fin.addCases p.weights (fun j => -p.coefficients j)

structure RayTrial where
  center : ℚ
  horizontal : ℚ
  vertical : ℚ

def rayMeasurements {R : Type*} [Field R] (x : Fin 3 → R) (h : R) : Fin (4+3) → R :=
  Fin.addCases (fun i => (signCenters (x 0) (x 1) (x 2) i-h)/2) x

private def horizontalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,1,0],![1,0,0],![1,0,0]] main
private def verticalRay {R : Type*} [Zero R] [One R] (main : Fin 3) : Fin 3 → R :=
  ![![0,0,1],![0,0,1],![0,1,0]] main

def RayTrial.midpoints (t : RayTrial) (r : RayRectangle) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (rayPoint main r.horizontal.midpoint r.vertical.midpoint) t.center
def RayTrial.first (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (horizontalRay main) t.horizontal
def RayTrial.second (t : RayTrial) (main : Fin 3) : Fin (4+3) → ℚ :=
  rayMeasurements (verticalRay main) t.vertical

def RayTrial.translation (t : RayTrial) (r : RayRectangle) (x y : ℝ) : ℝ :=
  (t.center:ℝ)+(t.horizontal:ℝ)*(x-r.horizontal.midpoint)+
    (t.vertical:ℝ)*(y-r.vertical.midpoint)

private theorem measurements_affine (t : RayTrial) (r : RayRectangle) (main : Fin 3) (x y : ℝ)
    (i : Fin (4+3)) :
    rayMeasurements (rayPoint main x y) (t.translation r x y) i =
      (t.midpoints r main i:ℝ)+(t.first main i:ℝ)*(x-r.horizontal.midpoint)+
        (t.second main i:ℝ)*(y-r.vertical.midpoint) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_left,RayTrial.translation]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,signCenters,
      Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  · simp only [rayMeasurements,RayTrial.midpoints,RayTrial.first,RayTrial.second,
      Fin.addCases_right]
    fin_cases main <;> fin_cases j <;> simp [rayPoint,horizontalRay,verticalRay,
      Matrix.cons_val_two]

structure RayLeaf where
  trial : RayTrial
  powers : Fin (4+3) → PowerRowCertificate

def RayLeaf.Valid (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Prop :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (∀ i,(leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi) ∧
    profiles.Forall (fun p => affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0)

instance (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Decidable (leaf.Valid r main lo hi profiles) := by
  unfold RayLeaf.Valid
  infer_instance

def RayLeaf.check (leaf : RayLeaf) (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) : Bool :=
  let c := leaf.trial.midpoints r main
  let u := leaf.trial.first main
  let v := leaf.trial.second main
  let rx := r.horizontal.radius
  let ry := r.vertical.radius
  (List.finRange (4+3)).all (fun i =>
    decide ((leaf.powers i).Valid (c i) (affineArgumentInterval (c i) (u i) (v i) rx ry) lo hi)) &&
    profiles.all (fun p => decide (affinePowerBound p.signed u v (fun i => (leaf.powers i).center.values)
      (fun i => (leaf.powers i).slopes (affineArgumentInterval (c i) (u i) (v i) rx ry)) rx ry hi≤0))

private theorem RayLeaf.valid_of_check {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : leaf.check r main lo hi profiles=true) :
    leaf.Valid r main lo hi profiles := by
  simp only [RayLeaf.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at H
  exact ⟨fun i => H.1 i (List.mem_finRange i),List.forall_iff_forall_mem.mpr H.2⟩

private theorem RayLeaf.sound {leaf : RayLeaf} {r : RayRectangle} {main : Fin 3}
    {lo hi : ℚ} {profiles : List RayProfile} {q x y : ℝ}
    (H : leaf.Valid r main lo hi profiles) (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) (leaf.trial.translation r x y)) := by
  rw [List.forall_iff_forall_mem] at ⊢
  intro p hp
  obtain ⟨valid,check⟩ := H
  have bound := (List.forall_iff_forall_mem.mp check) p hp
  have Hr := affinePowerSum_nonpos_of_certificate p.signed (leaf.trial.midpoints r main)
    (leaf.trial.first main) (leaf.trial.second main) leaf.powers hlo hl hh valid bound
    (RatInterval.centered hx) (RatInterval.centered hy)
  unfold affinePowerSum at Hr
  simp_rw [←measurements_affine] at Hr
  rw [Fin.sum_univ_add] at Hr
  simp only [RayProfile.signed,rayMeasurements,Fin.addCases_left,Fin.addCases_right,
    Rat.cast_neg,neg_mul,Finset.sum_neg_distrib] at Hr
  exact le_of_sub_nonpos (by simpa only [sub_eq_add_neg] using Hr)

inductive RayTree where
  | leaf (data : RayLeaf)
  | split (axis : Bool) (lower upper : RayTree)

def RayTree.Valid (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Prop
  | .leaf data => data.Valid r main lo hi profiles
  | .split axis lower upper =>
    lower.Valid (r.half axis false) main lo hi profiles ∧ upper.Valid (r.half axis true) main lo hi profiles

instance RayTree.validDecidable (r : RayRectangle) (main : Fin 3) (lo hi : ℚ)
    (profiles : List RayProfile) (tree : RayTree) :
    Decidable (tree.Valid r main lo hi profiles) :=
  match tree with
  | .leaf data => inferInstanceAs (Decidable (data.Valid r main lo hi profiles))
  | .split axis lower upper =>
    @instDecidableAnd _ _ (RayTree.validDecidable (r.half axis false) main lo hi profiles lower)
      (RayTree.validDecidable (r.half axis true) main lo hi profiles upper)

def RayTree.check (r : RayRectangle) (main : Fin 3) (lo hi : ℚ) (profiles : List RayProfile) :
    RayTree → Bool
  | .leaf data => data.check r main lo hi profiles
  | .split axis lower upper =>
    lower.check (r.half axis false) main lo hi profiles && upper.check (r.half axis true) main lo hi profiles

theorem RayTree.valid_of_check {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} (H : tree.check r main lo hi profiles=true) :
    tree.Valid r main lo hi profiles := by
  induction tree generalizing r with
  | leaf data => exact RayLeaf.valid_of_check H
  | split axis lower upper left right =>
    rw [RayTree.check,Bool.and_eq_true] at H
    exact ⟨left H.1,right H.2⟩

theorem RayTree.sound {tree : RayTree} {r : RayRectangle} {main : Fin 3} {lo hi : ℚ}
    {profiles : List RayProfile} {q x y : ℝ} (H : tree.Valid r main lo hi profiles)
    (hlo : 1<lo) (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ))
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ)) (fun j => (p.coefficients j:ℝ))
      (rayPoint main x y) h) := by
  induction tree generalizing r with
  | leaf data => exact ⟨_,RayLeaf.sound H hlo hl hh hx hy⟩
  | split axis lower upper left right =>
    obtain ⟨side,hs,ht⟩ := r.half_covers hx hy axis
    cases side
    · exact left H.1 hs ht
    · exact right H.2 hs ht

theorem RayTree.critical_root {tree : RayTree} {main : Fin 3}
    {profiles : List RayProfile} {x y : ℝ}
    (H : tree.Valid RayRectangle.root main (39624/25000) (396241/250000) profiles)
    (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, profiles.Forall (fun p => RayBudget criticalQ (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) :=
  RayTree.sound H (by norm_num) criticalQ_rational_bounds.1 criticalQ_rational_bounds.2
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hx))
    (by simpa [RayRectangle.root,RatInterval.Contains] using (abs_le.mp hy))

theorem scalarBudget_of_profile_mix {n : ℕ} {q cap : ℝ} (hq : 0<q)
    (p : Fin n → RayProfile) (μ : Fin n → ℝ) (hμ : ∀ i,0≤μ i)
    (hSum : ∑ i,μ i=1)
    (ha : ∀ i j,0≤(p i).coefficients j)
    (hs : ∀ i,∑ j,((p i).coefficients j:ℝ)≤cap)
    (charts : ∀ (main : Fin 3) (x y : ℝ), |x|≤1 → |y|≤1 →
      ∃ h,(List.ofFn p).Forall (fun profile =>
        RayBudget q (fun i => (profile.weights i:ℝ)) (fun j => (profile.coefficients j:ℝ))
          (rayPoint main x y) h)) :
    ScalarBudget q (fun j => ∑ i,μ i*((p i).weights j:ℝ)) cap := by
  let a := fun (j : Fin 3) => ∑ i,μ i*((p i).coefficients j:ℝ)
  apply scalarBudget_of_charts (a:=a) hq
  · intro j
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ i) (by exact_mod_cast ha i j)
  · unfold a
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ i,μ i*cap := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hμ i)
      _ = cap := by rw [← Finset.sum_mul,hSum,one_mul]
  · intro main x y hx hy
    obtain ⟨h,H⟩ := charts main x y hx hy
    refine ⟨h,?_⟩
    have ht (i : Fin n) := (List.forall_iff_forall_mem.mp H) (p i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold RayBudget a at *
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun j i =>
      μ i*((p i).coefficients j:ℝ)*moment q (rayPoint main x y j))]
    simp_rw [mul_assoc,← Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ht i) (hμ i)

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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure CornerBilinear where
  affine : CornerChart
  mixed : ℚ

def CornerBilinear.at (f : CornerBilinear) (x y : ℚ) : CornerChart :=
  ⟨fun i => f.affine.offsets i+f.mixed*x*y, f.affine.horizontal, f.affine.vertical⟩

noncomputable def CornerBilinear.residual (f : CornerBilinear) (p : CornerProfile) (q x y : ℝ) : ℝ :=
  (∑ i, (p.weight i:ℝ)*moment q ((f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+
    (f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y))-
    ((p.constant:ℝ)+(p.horizontal:ℝ)*moment q x+(p.vertical:ℝ)*moment q y)

theorem CornerBilinear.residual_at (f : CornerBilinear) (p : CornerProfile) (q : ℝ) (x y : ℚ) :
    (f.at x y).residual p q (x:ℝ) (y:ℝ) = f.residual p q x y := by
  unfold CornerChart.residual CornerBilinear.residual
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [CornerBilinear.at]
  push_cast
  congr 2 <;> ring

def segmentMinAbs (u v : ℚ) : ℚ :=
  if 0≤u ∧ 0≤v then min u v else if u≤0 ∧ v≤0 then min (-u) (-v) else 0

theorem segmentMinAbs_nonneg (u v : ℚ) : 0≤segmentMinAbs u v := by
  unfold segmentMinAbs
  split
  · rename_i h
    exact le_min h.1 h.2
  · split
    · rename_i h
      exact le_min (neg_nonneg.mpr h.1) (neg_nonneg.mpr h.2)
    · exact le_rfl

theorem segmentMinAbs_le {a b u v : ℚ} {z : ℝ} (ha : (a:ℝ)≤z) (hb : z≤(b:ℝ)) :
    (segmentMinAbs (u+v*a) (u+v*b):ℝ) ≤ |(u:ℝ)+(v:ℝ)*z| := by
  obtain ⟨θ,hθ,hθ',hZ⟩ := exists_blend ha hb
  have hP : 0≤1-θ := sub_nonneg.mpr hθ'
  have E : (u:ℝ)+(v:ℝ)*z = θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b) := by rw [hZ]; ring
  rw [E]
  unfold segmentMinAbs
  split
  · rename_i h
    push_cast
    refine le_trans ?_ (le_abs_self _)
    have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hθ)
      (mul_le_mul_of_nonneg_left (min_le_right ((u:ℝ)+v*a) ((u:ℝ)+v*b)) hP)
    nlinarith only [H]
  · split
    · push_cast
      refine le_trans ?_ (neg_le_abs _)
      have H := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hθ)
        (mul_le_mul_of_nonneg_left (min_le_right (-((u:ℝ)+v*a)) (-((u:ℝ)+v*b))) hP)
      nlinarith only [H]
    · exact_mod_cast abs_nonneg (θ*((u:ℝ)+(v:ℝ)*a)+(1-θ)*((u:ℝ)+(v:ℝ)*b))

def CornerBilinear.radiiValid {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) : Prop :=
  let inside := fun (x y : ℚ) i =>
    |(f.at x y).offsets i+f.affine.horizontal i*x+f.affine.vertical i*y| ≤ 1/(rad i).base
  ∀ i, 0 < (rad i).base ∧ inside r.horizontal.lo r.vertical.lo i ∧
    inside r.horizontal.lo r.vertical.hi i ∧ inside r.horizontal.hi r.vertical.lo i ∧ inside r.horizontal.hi r.vertical.hi i

instance {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle) (rad : Fin 4 → CubePower (2-hi) (2-lo)) :
    Decidable (f.radiiValid r rad) := by
  unfold CornerBilinear.radiiValid
  infer_instance

theorem CornerBilinear.radiiValid_sound {lo hi : ℚ} {f : CornerBilinear} {r : RayRectangle}
    {rad : Fin 4 → CubePower (2-hi) (2-lo)} (H : f.radiiValid r rad) (i : Fin 4) {x y : ℝ}
    (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*x+(f.affine.vertical i:ℝ)*y+(f.mixed:ℝ)*x*y| ≤ 1/(rad i).base := by
  obtain ⟨_,h00,h01,h10,h11⟩ := H i
  simp only [CornerBilinear.at] at h00 h01 h10 h11
  have rearrange (a b : ℚ) (h : |f.affine.offsets i+f.mixed*a*b+f.affine.horizontal i*a+
      f.affine.vertical i*b| ≤ 1/(rad i).base) :
      |(f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b| ≤ 1/(rad i).base := by
    rw [show (f.affine.offsets i:ℝ)+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b+(f.mixed:ℝ)*a*b =
      (f.affine.offsets i:ℝ)+(f.mixed:ℝ)*a*b+(f.affine.horizontal i:ℝ)*a+(f.affine.vertical i:ℝ)*b by ring]
    exact_mod_cast h
  exact abs_biaffine_rectangle_le (rearrange _ _ h00) (rearrange _ _ h01)
    (rearrange _ _ h10) (rearrange _ _ h11) hx.1 hx.2 hy.1 hy.2

def CornerBilinear.horizontalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.horizontal i+f.mixed*r.vertical.lo) (f.affine.horizontal i+f.mixed*r.vertical.hi)

def CornerBilinear.verticalMin (f : CornerBilinear) (r : RayRectangle) (i : Fin 4) : ℚ :=
  segmentMinAbs (f.affine.vertical i+f.mixed*r.horizontal.lo) (f.affine.vertical i+f.mixed*r.horizontal.hi)

theorem cornerBlendLower_of_abs {lo hi a b s : ℚ} (p : CubePower (2-hi) (2-lo))
    (hbase : 0 < p.base) (hlo : 1 ≤ lo) (hhi : hi < 2) {q t : ℝ}
    (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (ht : |(s:ℝ)|≤|t|) :
    (cornerBlendLower p a b s:ℝ) ≤ q*(q-1)/2*(1/(p.base:ℝ))^(q-2)*(t*(b-a))^2 := by
  refine (cornerBlendLower_sound p hbase hlo hhi hl hh).trans ?_
  have h : 1 ≤ q := (show (1:ℝ) ≤ lo by exact_mod_cast hlo).trans hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ht) (sq_nonneg _)

def CornerBilinear.margin {lo hi : ℚ} (f : CornerBilinear) (r : RayRectangle)
    (c00 c01 c10 c11 : CornerPoint lo hi) (rad : Fin 4 → CubePower (2-hi) (2-lo))
    (gx gy : ℚ) (p : CornerProfile) : ℚ :=
  let a := c00.upper p
  let b := c01.upper p
  let c := c10.upper p
  let d := c11.upper p
  let cx := p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i)
  let cy := p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i)
  min (blendCap (blendCap a b cy) (blendCap c d cy) cx) (blendCap (blendCap a c cx) (blendCap b d cx) cy)

theorem CornerBilinear.check {lo hi : ℚ} {q : ℝ} {f : CornerBilinear} {ps : List CornerProfile}
    (r : RayRectangle) (hlo : 1 ≤ lo) (hhi : hi < 2) (hl : (lo:ℝ) ≤ q) (hh : q ≤ (hi:ℝ)) (hq : 1 < q)
    (c00 c01 c10 c11 : CornerPoint lo hi)
    (m00 : c00.Matches (f.at r.horizontal.lo r.vertical.lo) r.horizontal.lo r.vertical.lo)
    (m01 : c01.Matches (f.at r.horizontal.lo r.vertical.hi) r.horizontal.lo r.vertical.hi)
    (m10 : c10.Matches (f.at r.horizontal.hi r.vertical.lo) r.horizontal.hi r.vertical.lo)
    (m11 : c11.Matches (f.at r.horizontal.hi r.vertical.hi) r.horizontal.hi r.vertical.hi)
    (rad : Fin 4 → CubePower (2-hi) (2-lo)) (hr : f.radiiValid r rad)
    {gx gy : ℚ} (hxg : MomentBlendGap q r.horizontal.lo r.horizontal.hi gx)
    (hyg : MomentBlendGap q r.vertical.lo r.vertical.hi gy)
    (hp : ps.Forall (fun p => p.Nonneg))
    (hm : ps.Forall (fun p => f.margin r c00 c01 c10 c11 rad gx gy p ≤ 0))
    {x y : ℝ} (hx : r.horizontal.Contains x) (hy : r.vertical.Contains y) :
    ps.Forall (fun p => f.residual p q x y ≤ 0) := by
  have hqp : q ≤ 2 := hh.trans (show (hi:ℝ) ≤ 2 by exact_mod_cast hhi.le)
  have hpos : 0 < lo := zero_lt_one.trans_le hlo
  apply List.forall_iff_forall_mem.mpr
  intro p hmem
  have hn := List.forall_iff_forall_mem.mp hp p hmem
  have hrad (i : Fin 4) : 0 < (1/(rad i).base:ℝ) := by
    have H : 0 < ((rad i).base:ℝ) := by exact_mod_cast (hr i).1
    exact one_div_pos.mpr H
  have hrX (i : Fin 4) (v : ℝ) (hv₀ : (r.vertical.lo:ℝ) ≤ v) (hv₁ : v ≤ (r.vertical.hi:ℝ)) :
      |(f.horizontalMin r i:ℝ)| ≤ |(f.affine.horizontal i:ℝ)+(f.mixed:ℝ)*v| := by
    unfold CornerBilinear.horizontalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hv₀ hv₁
  have hrY (i : Fin 4) (u : ℝ) (hu₀ : (r.horizontal.lo:ℝ) ≤ u) (hu₁ : u ≤ (r.horizontal.hi:ℝ)) :
      |(f.verticalMin r i:ℝ)| ≤ |(f.affine.vertical i:ℝ)+(f.mixed:ℝ)*u| := by
    unfold CornerBilinear.verticalMin
    rw [abs_of_nonneg (by exact_mod_cast segmentMinAbs_nonneg _ _)]
    exact segmentMinAbs_le hu₀ hu₁
  have H := biaffineMomentResidual_rectangle_blend
    (p00:=c00.upper p) (p01:=c01.upper p) (p10:=c10.upper p) (p11:=c11.upper p)
    (k:=(p.constant:ℝ)) (ax:=(p.horizontal:ℝ)) (ay:=(p.vertical:ℝ))
    (cx:=p.horizontal*gx-∑ i, p.weight i * cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i))
    (cy:=p.vertical*gy-∑ i, p.weight i * cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i))
    (fun i => (p.weight i:ℝ)) (fun i => (f.affine.offsets i:ℝ))
    (fun i => (f.affine.horizontal i:ℝ)) (fun i => (f.affine.vertical i:ℝ)) (fun _ => (f.mixed:ℝ))
    (fun i => 1/(rad i).base)
    (fun i => (cornerBlendLower (rad i) r.horizontal.lo r.horizontal.hi (f.horizontalMin r i):ℝ))
    (fun i => (cornerBlendLower (rad i) r.vertical.lo r.vertical.hi (f.verticalMin r i):ℝ))
    hq hqp (fun i => by exact_mod_cast hn.1 i) (by exact_mod_cast hn.2.1) (by exact_mod_cast hn.2.2)
    hrad (fun i _ _ ha hb hc hd => CornerBilinear.radiiValid_sound hr i ⟨ha,hb⟩ ⟨hc,hd⟩)
    (fun i v ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrX i v ha hb))
    (fun i u ha hb => cornerBlendLower_of_abs (rad i) (hr i).1 hlo hhi hl hh (hrY i u ha hb))
    hxg hyg (by push_cast; rfl) (by push_cast; rfl) hx.1 hx.2 hy.1 hy.2
    (by simpa only [f.residual_at,CornerBilinear.residual] using c00.sound _ _ m00 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c01.sound _ _ m01 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c10.sound _ _ m10 hn hpos hl hh)
    (by simpa only [f.residual_at,CornerBilinear.residual] using c11.sound _ _ m11 hn hpos hl hh)
  exact H.trans (by exact_mod_cast List.forall_iff_forall_mem.mp hm p hmem)

def cornerBilinearOf (main : Fin 3) (shift : Fin 3 → ℚ) (cross : ℚ) : CornerBilinear :=
  ⟨cornerChartOf main shift,-cross/2⟩

theorem rayBudget_of_bilinear_corner {main : Fin 3} {shift : Fin 3 → ℚ} {cross : ℚ}
    {w : Fin 4 → ℚ} {a : Fin 3 → ℚ} {q x y : ℝ}
    (h : (cornerBilinearOf main shift cross).residual (cornerProfileOf main w a) q x y ≤ 0) :
    RayBudget q (fun i => (w i:ℝ)) (fun j => (a j:ℝ)) (rayPoint main x y)
      (cornerShift main shift x y+(cross:ℝ)*x*y) := by
  let f := cornerChartOf main shift
  have hx (i : Fin 4) : (f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+((-cross/2:ℚ):ℝ)*x*y =
      (signCenters (rayPoint main x y 0) (rayPoint main x y 1) (rayPoint main x y 2) i-
        (cornerShift main shift x y+(cross:ℝ)*x*y))/2 := by
    fin_cases main <;> fin_cases i <;> simp [f,cornerChartOf,cornerShift,chartHorizontal,chartVertical,
      signCenters,rayPoint,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring
  have hy : (a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y =
      ∑ j, (a j:ℝ)*moment q (rayPoint main x y j) := by
    fin_cases main <;> simp [Fin.sum_univ_succ,chartHorizontal,chartVertical,rayPoint,moment,
      Matrix.cons_val_two] <;> ring
  change (∑ i,(w i:ℝ)*moment q ((f.offsets i:ℝ)+(f.horizontal i:ℝ)*x+(f.vertical i:ℝ)*y+
    ((-cross/2:ℚ):ℝ)*x*y))-((a main:ℝ)+(a (chartHorizontal main):ℝ)*moment q x+(a (chartVertical main):ℝ)*moment q y) ≤ 0 at h
  simp_rw [hx] at h
  rw [hy] at h
  exact sub_nonpos.mp h

def AdaptiveCornerCheck (main : Fin 3) (profiles : List RayProfile) (q : ℝ) (r : RayRectangle) : Prop :=
  ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
    ∃ h, profiles.Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h)

theorem adaptiveCornerCheck_of_bilinear {main : Fin 3} {profiles : List RayProfile}
    {q : ℝ} {r : RayRectangle} {shift : Fin 3 → ℚ} {cross : ℚ}
    (valid : ∀ x y : ℝ, r.horizontal.Contains x → r.vertical.Contains y →
      (profiles.map (fun p => cornerProfileOf main p.weights p.coefficients)).Forall
        (fun p => (cornerBilinearOf main shift cross).residual p q x y ≤ 0)) :
    AdaptiveCornerCheck main profiles q r := by
  intro x y hx hy
  refine ⟨cornerShift main shift x y+(cross:ℝ)*x*y,List.forall_iff_forall_mem.mpr ?_⟩
  intro p hmem
  have hm : cornerProfileOf main p.weights p.coefficients ∈
      profiles.map (fun p => cornerProfileOf main p.weights p.coefficients) := List.mem_map_of_mem hmem
  have h := List.forall_iff_forall_mem.mp (valid x y hx hy) _ hm
  exact rayBudget_of_bilinear_corner h

theorem adaptiveCornerCheck_split {main : Fin 3} {profiles : List RayProfile} {q : ℝ}
    (rect : RayRectangle) (axis : Bool)
    (h0 : AdaptiveCornerCheck main profiles q (rect.half axis false))
    (h1 : AdaptiveCornerCheck main profiles q (rect.half axis true)) :
    AdaptiveCornerCheck main profiles q rect := by
  intro x y hx hy
  obtain ⟨side,hx',hy'⟩ := RayRectangle.half_covers hx hy axis
  cases side
  · exact h0 x y hx' hy'
  · exact h1 x y hx' hy'


end HlawkaSchatten.Threshold
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip1010Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(23/50:ℚ), (563/1600:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(186933393/1000000000:ℚ), (404384507/1000000000:ℚ), (4086821/10000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)],![(17924573/100000000:ℚ), (41057627/100000000:ℚ), (205089/500000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (659/1600:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(7973747/62500000:ℚ), (21100783/50000000:ℚ), (112601097/250000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)],![(39682443/500000000:ℚ), (232144329/500000000:ℚ), (57043307/125000000:ℚ)]⟩,
  ⟨![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)],![(15879569/200000000:ℚ), (460301077/1000000000:ℚ), (230150539/500000000:ℚ)]⟩,
  ⟨![(749/1600:ℚ), (11/32:ℚ), (157/1600:ℚ), (9/100:ℚ)],![(187138551/1000000000:ℚ), (402649413/1000000000:ℚ), (102553009/250000000:ℚ)]⟩,
  ⟨![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)],![(7483247/125000000:ℚ), (472355551/1000000000:ℚ), (467778473/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (73/800:ℚ), (9/100:ℚ)],![(180455577/1000000000:ℚ), (408236619/1000000000:ℚ), (102826951/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (11/32:ℚ), (157/1600:ℚ), (133/1600:ℚ)],![(179151009/1000000000:ℚ), (51230973/125000000:ℚ), (411001207/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)],![(44803911/250000000:ℚ), (204318977/500000000:ℚ), (206073201/500000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (127/320:ℚ), (157/1600:ℚ), (3/100:ℚ)],![(127718451/1000000000:ℚ), (41569577/100000000:ℚ), (456585779/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)],![(11973501/200000000:ℚ), (472060063/1000000000:ℚ), (29254527/62500000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (1479823/33554432:ℚ) (71042746659,71042746664) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (65629041/33554432:ℚ) (28958279051022,28958279051233) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4570095/16777216:ℚ) (1272980147281,1272980147302) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (12207121/16777216:ℚ) (6040962560968,6040962560992) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (21347311/16777216:ℚ) (14649539647823,14649539647863) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw7,pw8]⟩

private def pw9 := cornerPower qLo qHi (20651021/33554432:ℚ) (4633153077715,4633153077742) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (12903411/33554432:ℚ) (2198713620714,2198713620740) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (46457843/33554432:ℚ) (16748260390238,16748260390299) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw10,pw11]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(22043601/33554432:ℚ), (3763221/33554432:ℚ), (886179/8388608:ℚ)]

private def mixed_0 : ℚ := (-4384845/16777216:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 1 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half true false

private def pw16 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw17 := cornerPower qLo qHi (6285397/16777216:ℚ) (2109562057795,2109562057820) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (14686123/16777216:ℚ) (8097836118443,8097836118457) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (18868309/16777216:ℚ) (12046304176516,12046304176534) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw16,![pw17,pw18,pw19,pw17]⟩

private def pw20 := cornerPower qLo qHi (13380825/33554432:ℚ) (2329039081192,2329039081218) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (20173607/33554432:ℚ) (4464539239077,4464539239104) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw20,pw21]⟩

private def pw22 := cornerPower qLo qHi (17089857/33554432:ℚ) (3432320380716,3432320380743) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (24853183/33554432:ℚ) (6214008006494,6214008006517) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (8701249/33554432:ℚ) (1177457482039,1177457482059) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (16464575/33554432:ℚ) (3235419497192,3235419497220) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw16,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(12536581/16777216:ℚ), (3396391/16777216:ℚ), (60659/524288:ℚ)]

private def mixed_1000 : ℚ := (-69607/1048576:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 1 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw29,pw13] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def pw30 := cornerPower qLo qHi (18228531/33554432:ℚ) (3801786794661,3801786794689) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (32103117/33554432:ℚ) (9323188314046,9323188314054) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (35005747/33554432:ℚ) (10694158126990,10694158126998) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw30,pw31,pw32,pw30]⟩

private def pw33 := cornerPower qLo qHi (7521087/16777216:ℚ) (2803733958647,2803733958674) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (13450433/16777216:ℚ) (7044814225153,7044814225172) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (11715391/16777216:ℚ) (5659842187165,5659842187190) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (867521/16777216:ℚ) (91419954327,91419954333) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw12,pw16,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (9252521/16777216:ℚ) (3893595963050,3893595963078) (by decide +kernel)

private def pw38 := cornerPower qLo qHi (15913303/16777216:ℚ) (9196232705486,9196232705494) (by decide +kernel)

private def pw39 := cornerPower qLo qHi (863913/16777216:ℚ) (90818063656,90818063662) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw37,pw38,pw37,pw39]⟩

private def pw40 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw40.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw41 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw41.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw42 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw43 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw44 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_10010 : Fin 3 → ℚ := ![(3722359/8388608:ℚ), (531661/16777216:ℚ), (2926305/4194304:ℚ)]

private def mixed_10010 : ℚ := (2194869/2097152:ℚ)

private def form_10010 : CornerBilinear := cornerBilinearOf 1 shift_10010 mixed_10010

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010) (cross:=mixed_10010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010) (ps:=profiles) box_10010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw42,pw43,pw44,pw42] (by decide +kernel) (gx:=gap3Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10011 : RayRectangle := box_1001.half false true

private def pw45 := cornerPower qLo qHi (21606249/33554432:ℚ) (4977392657220,4977392657247) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (28725399/33554432:ℚ) (7817010099613,7817010099629) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (4829033/33554432:ℚ) (463059039549,463059039562) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (11948183/33554432:ℚ) (1946375796442,1946375796466) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw45,pw46,pw47,pw48]⟩

private def gap5Cap : ℚ := 4*(pw16.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw16 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(7394449/8388608:ℚ), (4203751/16777216:ℚ), (-40261/524288:ℚ)]

private def mixed_10011 : ℚ := (-263381/524288:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 1 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt9 pt6 pt10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw43,pw50,pw40] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw51 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (24944167/33554432:ℚ) (6250102282755,6250102282778) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (33776089/33554432:ℚ) (10104903041029,10104903041032) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (33332775/33554432:ℚ) (9895501545167,9895501545170) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw0,pw51,![pw52,pw53,pw54,pw52]⟩

private def pw55 := cornerPower qLo qHi (1631923/2097152:ℚ) (6719696302417,6719696302438) (by decide +kernel)

private def pw56 := cornerPower qLo qHi (2038093/2097152:ℚ) (9557341301941,9557341301947) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (1107635/2097152:ℚ) (3635764234474,3635764234502) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (583347/2097152:ℚ) (1315926637730,1315926637751) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw51,![pw55,pw56,pw57,pw58]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw40.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw59 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw61 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_10100 : Fin 3 → ℚ := ![(9892277/8388608:ℚ), (14987295/16777216:ℚ), (-537689/524288:ℚ)]

private def mixed_10100 : ℚ := (-445045/1048576:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 1 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt11 pt9 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw61,pw14] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def pw62 := cornerPower qLo qHi (30120655/33554432:ℚ) (8427296470972,8427296470985) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (36988209/33554432:ℚ) (11669847216345,11669847216360) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw62,pw63,pw62,pw62]⟩

private def pw64 := cornerPower qLo qHi (15655539/16777216:ℚ) (8961256544282,8961256544292) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (17898893/16777216:ℚ) (11080194737883,11080194737894) (by decide +kernel)

private def pw66 := cornerPower qLo qHi (7266931/16777216:ℚ) (2655057824110,2655057824136) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw64,pw65,pw66,pw66]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_10101 : Fin 3 → ℚ := ![(7293473/8388608:ℚ), (5172243/16777216:ℚ), (-257457/1048576:ℚ)]

private def mixed_10101 : ℚ := (-11911/1048576:ℚ)

private def form_10101 : CornerBilinear := cornerBilinearOf 1 shift_10101 mixed_10101

private theorem check_10101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101) (cross:=mixed_10101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101) (ps:=profiles) box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt12 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw44,pw68,pw28] (by decide +kernel) (gx:=gap3Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw69 := cornerPower qLo qHi (20267903/33554432:ℚ) (4497659846741,4497659846768) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (30063745/33554432:ℚ) (8402073786244,8402073786256) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (11879295/33554432:ℚ) (1928619440842,1928619440867) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (4897921/33554432:ℚ) (473572446601,473572446614) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw16,pw12,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (26248741/33554432:ℚ) (6776061793979,6776061793999) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (32471515/33554432:ℚ) (9493328310512,9493328310518) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (9471525/33554432:ℚ) (1346891395624,1346891395645) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (1082917/33554432:ℚ) (43308753663,43308753667) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw16,pw51,![pw73,pw74,pw75,pw76]⟩

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw41.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw77 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_101100 : Fin 3 → ℚ := ![(-818333/4194304:ℚ), (216147/1048576:ℚ), (-80823/2097152:ℚ)]

private def mixed_101100 : ℚ := (203111/131072:ℚ)

private def form_101100 : CornerBilinear := cornerBilinearOf 1 shift_101100 mixed_101100

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100) (cross:=mixed_101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100) (ps:=profiles) box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt12 pt15 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw68,pw42,pw78] (by decide +kernel) (gx:=gap8Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw79 := cornerPower qLo qHi (16049529/16777216:ℚ) (9321320045781,9321320045789) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (17504903/16777216:ℚ) (10696123568041,10696123568049) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (3466617/16777216:ℚ) (821477053934,821477053951) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw16,pw0,![pw79,pw80,pw81,pw81]⟩

private def pw82 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def pw83 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_101101 : Fin 3 → ℚ := ![(375397/262144:ℚ), (4945737/8388608:ℚ), (-576505/1048576:ℚ)]

private def mixed_101101 : ℚ := (-650007/1048576:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw82,pw27,pw83] (by decide +kernel) (gx:=gap8Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw84 := cornerPower qLo qHi (5257241/8388608:ℚ) (4768264822666,4768264822692) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (7325671/8388608:ℚ) (8067460729481,8067460729496) (by decide +kernel)

private def pw86 := cornerPower qLo qHi (2111513/8388608:ℚ) (1123194796248,1123194796267) (by decide +kernel)

private def pw87 := cornerPower qLo qHi (2082791/8388608:ℚ) (1099075733524,1099075733544) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw84,pw85,pw86,pw87]⟩

private def pw88 := cornerPower qLo qHi (13182279/16777216:ℚ) (6823510015925,6823510015946) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (16177849/16777216:ℚ) (9439717331911,9439717331918) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (2696519/16777216:ℚ) (551660971022,551660971035) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (1497785/16777216:ℚ) (217242970587,217242970595) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw26,pw51,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw93 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap9Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw93.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw94 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_1011100 : Fin 3 → ℚ := ![(45603/2097152:ℚ), (4367891/16777216:ℚ), (-248023/2097152:ℚ)]

private def mixed_1011100 : ℚ := (161311/131072:ℚ)

private def form_1011100 : CornerBilinear := cornerBilinearOf 1 shift_1011100 mixed_1011100

private theorem check_1011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011100) (cross:=mixed_1011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011100) (ps:=profiles) box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt16 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw43,pw94,pw41] (by decide +kernel) (gx:=gap9Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1011101 : RayRectangle := box_101110.half false true

private def pw95 := cornerPower qLo qHi (26608615/33554432:ℚ) (6923895372501,6923895372521) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (32111641/33554432:ℚ) (9327112173217,9327112173224) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (1442791/33554432:ℚ) (68245668814,68245668819) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (6945817/33554432:ℚ) (823841302747,823841302764) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw3,pw51,![pw95,pw96,pw97,pw98]⟩

private def gap10Cap : ℚ := 4*(pw92.cert.values.hi)

private theorem gap10 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_uniform pw92 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1011101 : Fin 3 → ℚ := ![(853411/2097152:ℚ), (5175699/16777216:ℚ), (-404031/2097152:ℚ)]

private def mixed_1011101 : ℚ := (83307/131072:ℚ)

private def form_1011101 : CornerBilinear := cornerBilinearOf 1 shift_1011101 mixed_1011101

private theorem check_1011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011101) (cross:=mixed_1011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011101) (ps:=profiles) box_1011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt10 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw77,pw43,pw78,pw94] (by decide +kernel) (gx:=gap10Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw99 := cornerPower qLo qHi (32618597/33554432:ℚ) (9561573035233,9561573035239) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (34490267/33554432:ℚ) (10445639074701,10445639074707) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (3258469/33554432:ℚ) (248228100846,248228100856) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw99,pw100,pw101,pw101]⟩

private def pw102 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def shift_1011110 : Fin 3 → ℚ := ![(3192501/2097152:ℚ), (2567531/4194304:ℚ), (-2463457/4194304:ℚ)]

private def mixed_1011110 : ℚ := (-201861/262144:ℚ)

private def form_1011110 : CornerBilinear := cornerBilinearOf 1 shift_1011110 mixed_1011110

private theorem check_1011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011110) (cross:=mixed_1011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011110) (ps:=profiles) box_1011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt19 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw61,pw102,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def pw104 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (14989343/16777216:ℚ) (8364427425301,8364427425314) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (16467937/16777216:ℚ) (9709400041502,9709400041506) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (2406431/16777216:ℚ) (460603729769,460603729782) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (309279/16777216:ℚ) (17827458657,17827458661) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw26,pw104,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (30118353/33554432:ℚ) (8426275676138,8426275676151) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (32796207/33554432:ℚ) (9644222691745,9644222691750) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (758225/33554432:ℚ) (24616603580,24616603584) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (3436079/33554432:ℚ) (270012339453,270012339463) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw3,pw104,![pw109,pw110,pw111,pw112]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw14.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw113 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def shift_10111110 : Fin 3 → ℚ := ![(1226755/2097152:ℚ), (11227029/16777216:ℚ), (-706293/1048576:ℚ)]

private def mixed_10111110 : ℚ := (52195/131072:ℚ)

private def form_10111110 : CornerBilinear := cornerBilinearOf 1 shift_10111110 mixed_10111110

private theorem check_10111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111110) (cross:=mixed_10111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111110) (ps:=profiles) box_10111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt22 pt20 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw68,pw113,pw103] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_10111111 : RayRectangle := box_1011111.half true true

private def box_101111110 : RayRectangle := box_10111111.half false false

private def pw114 := cornerPower qLo qHi (30026299/33554432:ℚ) (8385492830256,8385492830269) (by decide +kernel)

private def pw115 := cornerPower qLo qHi (32888261/33554432:ℚ) (9687162640029,9687162640034) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (2763323/33554432:ℚ) (191159660736,191159660744) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1430981/33554432:ℚ) (67362388850,67362388856) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw92,pw104,![pw114,pw115,pw116,pw117]⟩

private def pw118 := cornerPower qLo qHi (32959455/33554432:ℚ) (9720420390242,9720420390247) (by decide +kernel)

private def pw119 := cornerPower qLo qHi (34149409/33554432:ℚ) (10282494715228,10282494715233) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (1502175/33554432:ℚ) (72751013752,72751013757) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw92,pw0,![pw118,pw119,pw120,pw120]⟩

private def pw121 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw122 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw122.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw123 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def gap13Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw123.cert.values.hi

private theorem gap13 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw124 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_101111110 : Fin 3 → ℚ := ![(1526839/524288:ℚ), (9288111/16777216:ℚ), (-1129249/2097152:ℚ)]

private def mixed_101111110 : ℚ := (-293245/131072:ℚ)

private def form_101111110 : CornerBilinear := cornerBilinearOf 1 shift_101111110 mixed_101111110

private theorem check_101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111110) (cross:=mixed_101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111110) (ps:=profiles) box_101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt21 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw60,pw124,pw93] (by decide +kernel) (gx:=gap12Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_101111111 : RayRectangle := box_10111111.half false true

private def box_1011111110 : RayRectangle := box_101111111.half true false

private def pw125 := cornerPower qLo qHi (15/16:ℚ) (9027666856548,9027666856557) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (31838127/33554432:ℚ) (9201509555732,9201509555740) (by decide +kernel)

private def pw127 := cornerPower qLo qHi (33173585/33554432:ℚ) (9820702913278,9820702913282) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (2477999/33554432:ℚ) (160834474261,160834474268) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (380847/33554432:ℚ) (8265116167,8265116171) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw92,pw125,![pw126,pw127,pw128,pw129]⟩

private def pw130 := cornerPower qLo qHi (31918989/33554432:ℚ) (9238577407628,9238577407636) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (33092723/33554432:ℚ) (9782788547341,9782788547345) (by decide +kernel)

private def pw132 := cornerPower qLo qHi (461709/33554432:ℚ) (11214503260,11214503263) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (1635443/33554432:ℚ) (83243005795,83243005801) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw3,pw125,![pw130,pw131,pw132,pw133]⟩

private def gap14Cap : ℚ := 4*(pw121.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw121 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap15Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) pw123.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw123 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw134 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_1011111110 : Fin 3 → ℚ := ![(399917/524288:ℚ), (11867767/16777216:ℚ), (-188015/262144:ℚ)]

private def mixed_1011111110 : ℚ := (1399/8192:ℚ)

private def form_1011111110 : CornerBilinear := cornerBilinearOf 1 shift_1011111110 mixed_1011111110

private theorem check_1011111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011111110) (cross:=mixed_1011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011111110) (ps:=profiles) box_1011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt26 pt23 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw68,pw134,pw93] (by decide +kernel) (gx:=gap14Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_1011111111 : RayRectangle := box_101111111.half true true

private def box_10111111110 : RayRectangle := box_1011111111.half false false

private def pw135 := cornerPower qLo qHi (31867001/33554432:ℚ) (9214739337544,9214739337552) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (33144711/33554432:ℚ) (9807158333904,9807158333909) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (1458297/33554432:ℚ) (69411810791,69411810796) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (638855/33554432:ℚ) (18763488100,18763488104) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw121,pw125,![pw135,pw136,pw137,pw138]⟩

private def pw139 := cornerPower qLo qHi (259231/262144:ℚ) (9824448896708,9824448896712) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (265057/262144:ℚ) (10176695959033,10176695959038) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (5279/262144:ℚ) (20507947939,20507947943) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw121,pw0,![pw139,pw140,pw141,pw141]⟩

private def pw142 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def pw143 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def gap16Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw143.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def gap17Cap : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) pw67.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111111110 : Fin 3 → ℚ := ![(3393999/524288:ℚ), (7498431/16777216:ℚ), (-229615/524288:ℚ)]

private def mixed_10111111110 : ℚ := (-193239/32768:ℚ)

private def form_10111111110 : CornerBilinear := cornerBilinearOf 1 shift_10111111110 mixed_10111111110

private theorem check_10111111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111111110) (cross:=mixed_10111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111111110) (ps:=profiles) box_10111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt25 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw60,pw134,pw122] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_10111111111 : RayRectangle := box_1011111111.half false true

private def pw144 := cornerPower qLo qHi (33551195/33554432:ℚ) (9998471027953,9998471027956) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (33557669/33554432:ℚ) (10001529058328,10001529058331) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (3237/33554432:ℚ) (4319297,4319300) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw144,pw145,pw146,pw146]⟩

private def gap18Cap : ℚ := 4*(pw142.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw142 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_10111111111 : Fin 3 → ℚ := ![(5236885/524288:ℚ), (9341317/16777216:ℚ), (-291815/524288:ℚ)]

private def mixed_10111111111 : ℚ := (-317639/32768:ℚ)

private def form_10111111111 : CornerBilinear := cornerBilinearOf 1 shift_10111111111 mixed_10111111111

private theorem check_10111111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111111111) (cross:=mixed_10111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111111111) (ps:=profiles) box_10111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt29 pt27 pt30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw60,pw122,pw122] (by decide +kernel) (gx:=gap18Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1011111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111111 :=
  adaptiveCornerCheck_split box_1011111111 false check_10111111110 check_10111111111

private theorem check_101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111111 :=
  adaptiveCornerCheck_split box_101111111 true check_1011111110 check_1011111111

private theorem check_10111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111 :=
  adaptiveCornerCheck_split box_10111111 false check_101111110 check_101111111

private theorem check_1011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111 :=
  adaptiveCornerCheck_split box_1011111 true check_10111110 check_10111111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw147 := cornerPower qLo qHi (8461901/16777216:ℚ) (3379611634862,3379611634890) (by decide +kernel)

private def pw148 := cornerPower qLo qHi (8315315/16777216:ℚ) (3287290956049,3287290956076) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (73293/16777216:ℚ) (1819832891,1819832894) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (16703923/16777216:ℚ) (9930847801821,9930847801825) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw147,pw148,pw149,pw150]⟩

private def pw151 := cornerPower qLo qHi (10729919/16777216:ℚ) (4924040398486,4924040398512) (by decide +kernel)

private def pw152 := cornerPower qLo qHi (10241601/16777216:ℚ) (4573619689093,4573619689121) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (1852993/16777216:ℚ) (304393087118,304393087128) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (14435905/16777216:ℚ) (7880253292906,7880253292922) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw12,pw16,![pw151,pw152,pw153,pw154]⟩

private def gap19Cap : ℚ := 4*(pw16.cert.values.hi)

private theorem gap19 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_uniform pw16 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw155 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(4845631/8388608:ℚ), (3396391/16777216:ℚ), (60659/524288:ℚ)]

private def mixed_11000 : ℚ := (-206751/524288:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw14,pw155,pw68] (by decide +kernel) (gx:=gap19Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw156 := cornerPower qLo qHi (6366335/8388608:ℚ) (6458339014603,6458339014625) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (6216577/8388608:ℚ) (6219210064199,6219210064222) (by decide +kernel)

private def pw158 := cornerPower qLo qHi (2022273/8388608:ℚ) (1048891905385,1048891905404) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw156,pw157,pw158,pw157]⟩

private def shift_11001 : Fin 3 → ℚ := ![(3507737/8388608:ℚ), (4203751/16777216:ℚ), (-40261/524288:ℚ)]

private def mixed_11001 : ℚ := (255445/1048576:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 1 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt10 pt32 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw123,pw78,pw123] (by decide +kernel) (gx:=gap19Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw159 := cornerPower qLo qHi (7179875/8388608:ℚ) (7814465930920,7814465930936) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (5403037/8388608:ℚ) (4979546701324,4979546701350) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (9597341/8388608:ℚ) (12378229579300,12378229579321) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw159,pw160,pw160,pw161]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw40.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw162 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(4661389/8388608:ℚ), (3580633/16777216:ℚ), (-625989/8388608:ℚ)]

private def mixed_1101 : ℚ := (473059/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt33 pt3 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw14,pw49,pw162] (by decide +kernel) (gx:=gap20Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def pw163 := cornerPower qLo qHi (11087143/16777216:ℚ) (5186386220832,5186386220858) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (14078681/16777216:ℚ) (7573428699863,7573428699881) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (601383/16777216:ℚ) (51147892187,51147892191) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (7787225/16777216:ℚ) (2962600426663,2962600426690) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (6882767/8388608:ℚ) (7308179280339,7308179280357) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (7797297/8388608:ℚ) (8906028085208,8906028085218) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (457265/8388608:ℚ) (99395130257,99395130263) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (2554417/8388608:ℚ) (1518897156309,1518897156331) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw26,pw51,![pw167,pw168,pw169,pw170]⟩

private def gap21Cap : ℚ := 4*(pw92.cert.values.hi)

private theorem gap21 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_uniform pw92 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw172 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1110000 : Fin 3 → ℚ := ![(2237947/2097152:ℚ), (5175699/16777216:ℚ), (-404031/2097152:ℚ)]

private def mixed_1110000 : ℚ := (-22151/32768:ℚ)

private def form_1110000 : CornerBilinear := cornerBilinearOf 1 shift_1110000 mixed_1110000

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110000) (cross:=mixed_1110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110000) (ps:=profiles) box_1110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt20 pt35 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw43,pw124,pw172] (by decide +kernel) (gx:=gap21Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw173 := cornerPower qLo qHi (23578163/33554432:ℚ) (5716371744501,5716371744526) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (26753485/33554432:ℚ) (6983738761914,6983738761934) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1587661/33554432:ℚ) (79421335231,79421335237) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (18364877/33554432:ℚ) (3846956324670,3846956324698) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw16,pw12,![pw173,pw174,pw175,pw176]⟩

private def pw177 := cornerPower qLo qHi (28089563/33554432:ℚ) (7544546066112,7544546066129) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (30630693/33554432:ℚ) (8654589436358,8654589436369) (by decide +kernel)

private def pw179 := cornerPower qLo qHi (5464869/33554432:ℚ) (563352064991,563352065005) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (13853477/33554432:ℚ) (2460772743369,2460772743395) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw16,pw51,![pw177,pw178,pw179,pw180]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw93.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110001 : Fin 3 → ℚ := ![(-997489/2097152:ℚ), (8411135/16777216:ℚ), (-501965/1048576:ℚ)]

private def mixed_1110001 : ℚ := (422691/262144:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt36 pt37 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw67,pw113,pw42] (by decide +kernel) (gx:=gap22Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw181 := cornerPower qLo qHi (27302247/33554432:ℚ) (7212141356470,7212141356489) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (31418009/33554432:ℚ) (9009810753762,9009810753771) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (39271/33554432:ℚ) (225631854,225631857) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (8349337/33554432:ℚ) (1102878016723,1102878016743) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw92,pw51,![pw181,pw182,pw183,pw184]⟩

private def pw185 := cornerPower qLo qHi (1899981/2097152:ℚ) (8551371543048,8551371543060) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (2032179/2097152:ℚ) (9513423103343,9513423103349) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (66099/2097152:ℚ) (41713996117,41713996121) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (328243/2097152:ℚ) (528952437316,528952437330) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw92,pw104,![pw185,pw186,pw187,pw188]⟩

private def gap23Cap : ℚ := 4*(pw121.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw121 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_111001000 : Fin 3 → ℚ := ![(-1059395/524288:ℚ), (11227029/16777216:ℚ), (-706293/1048576:ℚ)]

private def mixed_111001000 : ℚ := (412289/131072:ℚ)

private def form_111001000 : CornerBilinear := cornerBilinearOf 1 shift_111001000 mixed_111001000

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001000) (cross:=mixed_111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001000) (ps:=profiles) box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt23 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw68,pw122,pw41] (by decide +kernel) (gx:=gap23Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw189 := cornerPower qLo qHi (7642575/8388608:ℚ) (8627559522770,8627559522781) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (8086065/8388608:ℚ) (9434428833331,9434428833337) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (746033/8388608:ℚ) (215929713348,215929713356) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (1794609/8388608:ℚ) (867998192339,867998192357) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw26,pw104,![pw189,pw190,pw191,pw192]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw122.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw122 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_111001001 : Fin 3 → ℚ := ![(470453/1048576:ℚ), (4318893/8388608:ℚ), (-529257/1048576:ℚ)]

private def mixed_111001001 : ℚ := (58217/131072:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt40 pt36 pt41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw68,pw134,pw102] (by decide +kernel) (gx:=gap24Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def box_111001010 : RayRectangle := box_11100101.half false false

private def box_1110010100 : RayRectangle := box_111001010.half false false

private def pw193 := cornerPower qLo qHi (15136821/16777216:ℚ) (8495238985773,8495238985785) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (16320459/16777216:ℚ) (9571945539302,9571945539308) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (67531/16777216:ℚ) (1598347938,1598347941) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (2164683/16777216:ℚ) (389450521570,389450521581) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw121,pw104,![pw193,pw194,pw195,pw196]⟩

private def pw197 := cornerPower qLo qHi (4193901/4194304:ℚ) (9998477168231,9998477168234) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (4194707/4194304:ℚ) (10001522917359,10001522917362) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (131475/4194304:ℚ) (41352986793,41352986797) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw121,pw0,![pw197,pw198,pw199,pw199]⟩

private def gap25Cap : ℚ := 4*(pw142.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw142 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010100 : Fin 3 → ℚ := ![(-717933/524288:ℚ), (10688757/16777216:ℚ), (-667845/1048576:ℚ)]

private def mixed_1110010100 : ℚ := (38819/16384:ℚ)

private def form_1110010100 : CornerBilinear := cornerBilinearOf 1 shift_1110010100 mixed_1110010100

private theorem check_1110010100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010100) (cross:=mixed_1110010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010100) (ps:=profiles) box_1110010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt30 pt42 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw60,pw122,pw124] (by decide +kernel) (gx:=gap25Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_1110010101 : RayRectangle := box_111001010.half false true

private def pw200 := cornerPower qLo qHi (16824159/16777216:ℚ) (10044383859704,10044383859708) (by decide +kernel)

private def pw201 := cornerPower qLo qHi (16730273/16777216:ℚ) (9955688725659,9955688725662) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (1001633/16777216:ℚ) (114812198779,114812198785) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw92,pw0,![pw200,pw201,pw202,pw202]⟩

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw143.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw143 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110010101 : Fin 3 → ℚ := ![(97813/262144:ℚ), (4887599/8388608:ℚ), (-604679/1048576:ℚ)]

private def mixed_1110010101 : ℚ := (1809/4096:ℚ)

private def form_1110010101 : CornerBilinear := cornerBilinearOf 1 shift_1110010101 mixed_1110010101

private theorem check_1110010101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110010101) (cross:=mixed_1110010101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110010101) (ps:=profiles) box_1110010101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt43 pt40 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw60,pw122,pw113] (by decide +kernel) (gx:=gap26Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_111001010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001010 :=
  adaptiveCornerCheck_split box_111001010 false check_1110010100 check_1110010101

private def box_111001011 : RayRectangle := box_11100101.half false true

private def pw203 := cornerPower qLo qHi (16835371/16777216:ℚ) (10054995356640,10054995356643) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (16719061/16777216:ℚ) (9945116042436,9945116042440) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (2038997/16777216:ℚ) (354224485546,354224485557) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw203,pw204,pw205,pw205]⟩

private def shift_111001011 : Fin 3 → ℚ := ![(-19911/131072:ℚ), (5162869/8388608:ℚ), (-649825/1048576:ℚ)]

private def mixed_111001011 : ℚ := (37045/32768:ℚ)

private def form_111001011 : CornerBilinear := cornerBilinearOf 1 shift_111001011 mixed_111001011

private theorem check_111001011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001011) (cross:=mixed_111001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001011) (ps:=profiles) box_111001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt44 pt41 pt45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw93,pw103] (by decide +kernel) (gx:=gap24Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_split box_11100101 false check_111001010 check_111001011

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def box_11100110 : RayRectangle := box_1110011.half true false

private def pw206 := cornerPower qLo qHi (15411805/16777216:ℚ) (8741141558344,8741141558354) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (16045475/16777216:ℚ) (9317588525759,9317588525766) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (3462563/16777216:ℚ) (819954952080,819954952096) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (5559715/16777216:ℚ) (1736781607919,1736781607942) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw16,pw104,![pw206,pw207,pw208,pw209]⟩

private def shift_11100110 : Fin 3 → ℚ := ![(-292453/2097152:ℚ), (9871145/16777216:ℚ), (-1247265/2097152:ℚ)]

private def mixed_11100110 : ℚ := (305185/262144:ℚ)

private def form_11100110 : CornerBilinear := cornerBilinearOf 1 shift_11100110 mixed_11100110

private theorem check_11100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100110) (cross:=mixed_11100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100110) (ps:=profiles) box_11100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt41 pt38 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw43,pw103,pw83] (by decide +kernel) (gx:=gap22Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_11100111 : RayRectangle := box_1110011.half true true

private def box_111001110 : RayRectangle := box_11100111.half true false

private def pw210 := cornerPower qLo qHi (32124101/33554432:ℚ) (9332848990475,9332848990483) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (32887611/33554432:ℚ) (9686859191163,9686859191168) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (3527483/33554432:ℚ) (281484846506,281484846516) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (5624635/33554432:ℚ) (589678162837,589678162852) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw26,pw125,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (16128919/16777216:ℚ) (9394505936993,9394505937000) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (16376937/16777216:ℚ) (9624499480375,9624499480381) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (3794025/16777216:ℚ) (947800587602,947800587620) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (4842601/16777216:ℚ) (1395368518932,1395368518954) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw16,pw125,![pw214,pw215,pw216,pw217]⟩

private def pw218 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_111001110 : Fin 3 → ℚ := ![(42455/524288:ℚ), (4943731/8388608:ℚ), (-312399/524288:ℚ)]

private def mixed_111001110 : ℚ := (119573/131072:ℚ)

private def form_111001110 : CornerBilinear := cornerBilinearOf 1 shift_111001110 mixed_111001110

private theorem check_111001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001110) (cross:=mixed_111001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001110) (ps:=profiles) box_111001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt47 pt46 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw43,pw68,pw41,pw218] (by decide +kernel) (gx:=gap22Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_111001111 : RayRectangle := box_11100111.half true true

private def box_1110011110 : RayRectangle := box_111001111.half false false

private def pw219 := cornerPower qLo qHi (3/16:ℚ) (704262036380,704262036395) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (32190119/33554432:ℚ) (9363266629554,9363266629561) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (32821593/33554432:ℚ) (9656057335222,9656057335227) (by decide +kernel)

private def pw222 := cornerPower qLo qHi (5558617/33554432:ℚ) (578745998684,578745998698) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (7655769/33554432:ℚ) (961242066558,961242066577) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw219,pw125,![pw220,pw221,pw222,pw223]⟩

private def pw224 := cornerPower qLo qHi (33680997/33554432:ℚ) (10059849610976,10059849610980) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (33427867/33554432:ℚ) (9940282298129,9940282298132) (by decide +kernel)

private def pw226 := cornerPower qLo qHi (6164891/33554432:ℚ) (681939391005,681939391020) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw219,pw0,![pw224,pw225,pw226,pw226]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) pw93.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw93 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110011110 : Fin 3 → ℚ := ![(146113/1048576:ℚ), (1207207/2097152:ℚ), (-609591/1048576:ℚ)]

private def mixed_1110011110 : ℚ := (55763/65536:ℚ)

private def form_1110011110 : CornerBilinear := cornerBilinearOf 1 shift_1110011110 mixed_1110011110

private theorem check_1110011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011110) (cross:=mixed_1110011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011110) (ps:=profiles) box_1110011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt45 pt49 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw113,pw41] (by decide +kernel) (gx:=gap27Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1110011111 : RayRectangle := box_111001111.half false true

private def pw227 := cornerPower qLo qHi (33690469/33554432:ℚ) (10064333996583,10064333996586) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (33418395/33554432:ℚ) (9935818395241,9935818395244) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (8252571/33554432:ℚ) (1082687834552,1082687834571) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw16,pw0,![pw227,pw228,pw229,pw229]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) pw113.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw113 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110011111 : Fin 3 → ℚ := ![(6697/65536:ℚ), (9774539/16777216:ℚ), (-617043/1048576:ℚ)]

private def mixed_1110011111 : ℚ := (58247/65536:ℚ)

private def form_1110011111 : CornerBilinear := cornerBilinearOf 1 shift_1110011111 mixed_1110011111

private theorem check_1110011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011111) (cross:=mixed_1110011111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011111) (ps:=profiles) box_1110011111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw41,pw102] (by decide +kernel) (gx:=gap28Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_111001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001111 :=
  adaptiveCornerCheck_split box_111001111 false check_1110011110 check_1110011111

private theorem check_11100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100111 :=
  adaptiveCornerCheck_split box_11100111 true check_111001110 check_111001111

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_split box_1110011 true check_11100110 check_11100111

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw230 := cornerPower qLo qHi (457817/524288:ℚ) (8066415227459,8066415227474) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (459687/524288:ℚ) (8118699069406,8118699069421) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (197543/524288:ℚ) (2128733447602,2128733447628) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (328615/524288:ℚ) (4769125940864,4769125940891) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw12,pw51,![pw230,pw231,pw232,pw233]⟩

private def shift_111010 : Fin 3 → ℚ := ![(954223/4194304:ℚ), (2730967/8388608:ℚ), (-248387/1048576:ℚ)]

private def mixed_111010 : ℚ := (169113/262144:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt38 pt33 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw67,pw155,pw14] (by decide +kernel) (gx:=gap4Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def box_1110110 : RayRectangle := box_111011.half true false

private def pw234 := cornerPower qLo qHi (31196825/33554432:ℚ) (8909484715050,8909484715060) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (31717735/33554432:ℚ) (9146422780232,9146422780240) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (14940519/33554432:ℚ) (2773762087758,2773762087785) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (19134823/33554432:ℚ) (4105701023843,4105701023870) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw12,pw104,![pw234,pw235,pw236,pw237]⟩

private def shift_1110110 : Fin 3 → ℚ := ![(-2041481/4194304:ℚ), (1415965/2097152:ℚ), (-1474405/2097152:ℚ)]

private def mixed_1110110 : ℚ := (418755/262144:ℚ)

private def form_1110110 : CornerBilinear := cornerBilinearOf 1 shift_1110110 mixed_1110110

private theorem check_1110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110110) (cross:=mixed_1110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110110) (ps:=profiles) box_1110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt38 pt46 pt52 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw43,pw172,pw49] (by decide +kernel) (gx:=gap4Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1110111 : RayRectangle := box_111011.half true true

private def box_11101110 : RayRectangle := box_1110111.half false false

private def pw238 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (7799879/8388608:ℚ) (8910702823164,8910702823174) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (7928761/8388608:ℚ) (9145192876787,9145192876795) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (2685881/8388608:ℚ) (1644646560207,1644646560230) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (3734457/8388608:ℚ) (2772970291704,2772970291731) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw238,pw104,![pw239,pw240,pw241,pw242]⟩

private def pw243 := cornerPower qLo qHi (33708049/33554432:ℚ) (10072658955871,10072658955874) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (33400815/33554432:ℚ) (9927535368035,9927535368039) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (12429295/33554432:ℚ) (2072050287164,2072050287189) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw238,pw0,![pw243,pw244,pw245,pw245]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw41.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw41 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11101110 : Fin 3 → ℚ := ![(-196759/524288:ℚ), (11789995/16777216:ℚ), (-1486359/2097152:ℚ)]

private def mixed_11101110 : ℚ := (179163/131072:ℚ)

private def form_11101110 : CornerBilinear := cornerBilinearOf 1 shift_11101110 mixed_11101110

private theorem check_11101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101110) (cross:=mixed_11101110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101110) (ps:=profiles) box_11101110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt51 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw94,pw172] (by decide +kernel) (gx:=gap29Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101111 : RayRectangle := box_1110111.half false true

private def pw246 := cornerPower qLo qHi (33861973/33554432:ℚ) (10145657656407,10145657656411) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (33246891/33554432:ℚ) (9855121195814,9855121195818) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (16469675/33554432:ℚ) (3237008075339,3237008075366) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw246,pw247,pw248,pw248]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw94.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw94 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw249 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_11101111 : Fin 3 → ℚ := ![(799037/524288:ℚ), (-159557/16777216:ℚ), (1827/65536:ℚ)]

private def mixed_11101111 : ℚ := (-156615/262144:ℚ)

private def form_11101111 : CornerBilinear := cornerBilinearOf 1 shift_11101111 mixed_11101111

private theorem check_11101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101111) (cross:=mixed_11101111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101111) (ps:=profiles) box_11101111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt53 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw40,pw249] (by decide +kernel) (gx:=gap30Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110111 :=
  adaptiveCornerCheck_split box_1110111 false check_11101110 check_11101111

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_split box_111011 true check_1110110 check_1110111

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw250 := cornerPower qLo qHi (2038035/2097152:ℚ) (9556910223337,9556910223342) (by decide +kernel)

private def pw251 := cornerPower qLo qHi (1631981/2097152:ℚ) (6720074833443,6720074833464) (by decide +kernel)

private def pw252 := cornerPower qLo qHi (2156269/2097152:ℚ) (10450457424627,10450457424633) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw0,pw51,![pw250,pw251,pw251,pw252]⟩

private def pw253 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_11110 : Fin 3 → ℚ := ![(327667/524288:ℚ), (531927/4194304:ℚ), (103367/1048576:ℚ)]

private def mixed_11110 : ℚ := (-1691/65536:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 1 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt52 pt34 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw28,pw59,pw253] (by decide +kernel) (gx:=gap20Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw254 := cornerPower qLo qHi (31037323/33554432:ℚ) (8837394399015,8837394399025) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (27682933/33554432:ℚ) (7372176690260,7372176690278) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (19294325/33554432:ℚ) (4160076655843,4160076655871) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw51,pw51,![pw254,pw255,pw256,pw255]⟩

private def pw257 := cornerPower qLo qHi (8231525/8388608:ℚ) (9704833611231,9704833611236) (by decide +kernel)

private def pw258 := cornerPower qLo qHi (7497115/8388608:ℚ) (8368750137880,8368750137893) (by decide +kernel)

private def pw259 := cornerPower qLo qHi (5399963/8388608:ℚ) (4975057155147,4975057155174) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (6448539/8388608:ℚ) (6591010458700,6591010458722) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw51,pw104,![pw257,pw258,pw259,pw260]⟩

private def shift_1111100 : Fin 3 → ℚ := ![(2410709/4194304:ℚ), (605835/4194304:ℚ), (185095/2097152:ℚ)]

private def mixed_1111100 : ℚ := (485/32768:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 1 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt52 pt53 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw68,pw43,pw49,pw171] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def box_11111010 : RayRectangle := box_1111101.half false false

private def pw261 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw262 := cornerPower qLo qHi (8017933/8388608:ℚ) (9308746087169,9308746087177) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (7710707/8388608:ℚ) (8749781106220,8749781106230) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (4564979/8388608:ℚ) (3812166757678,3812166757706) (by decide +kernel)

private def pw265 := cornerPower qLo qHi (5613555/8388608:ℚ) (5290543035989,5290543036015) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw261,pw104,![pw262,pw263,pw264,pw265]⟩

private def pw266 := cornerPower qLo qHi (16962947/16777216:ℚ) (10176029429637,10176029429642) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (16591485/16777216:ℚ) (9825106832730,9825106832735) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (10300029/16777216:ℚ) (4615044038563,4615044038590) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw261,pw0,![pw266,pw267,pw268,pw268]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw40.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw40 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw269 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def shift_11111010 : Fin 3 → ℚ := ![(-4454657/2097152:ℚ), (30443663/16777216:ℚ), (-952985/524288:ℚ)]

private def mixed_11111010 : ℚ := (405493/131072:ℚ)

private def form_11111010 : CornerBilinear := cornerBilinearOf 1 shift_11111010 mixed_11111010

private theorem check_11111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111010) (cross:=mixed_11111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111010) (ps:=profiles) box_11111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt56 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw68,pw13,pw269] (by decide +kernel) (gx:=gap31Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11111011 : RayRectangle := box_1111101.half false true

private def pw270 := cornerPower qLo qHi (17391233/16777216:ℚ) (10586246974074,10586246974081) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (16163199/16777216:ℚ) (9426172308127,9426172308134) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (11968895/16777216:ℚ) (5855178577918,5855178577942) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw51,pw0,![pw270,pw271,pw272,pw272]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw13.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw13 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111011 : Fin 3 → ℚ := ![(314553/524288:ℚ), (939659/8388608:ℚ), (127005/1048576:ℚ)]

private def mixed_11111011 : ℚ := (-551/65536:ℚ)

private def form_11111011 : CornerBilinear := cornerBilinearOf 1 shift_11111011 mixed_11111011

private theorem check_11111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111011) (cross:=mixed_11111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111011) (ps:=profiles) box_11111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt61 pt59 pt62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw68,pw50,pw59] (by decide +kernel) (gx:=gap32Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private theorem check_1111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_split box_1111101 false check_11111010 check_11111011

private theorem check_111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def pw273 := cornerPower qLo qHi (4552241/4194304:ℚ) (11385962060987,11385962061000) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (3836367/4194304:ℚ) (8681583291514,8681583291525) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw273,pw274,pw274,pw274]⟩

private def shift_111111 : Fin 3 → ℚ := ![(1407871/2097152:ℚ), (34719/524288:ℚ), (160459/1048576:ℚ)]

private def mixed_111111 : ℚ := (-64225/1048576:ℚ)

private def form_111111 : CornerBilinear := cornerBilinearOf 1 shift_111111 mixed_111111

private theorem check_111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111111) (cross:=mixed_111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111111) (ps:=profiles) box_111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt62 pt57 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw82,pw43,pw67,pw60] (by decide +kernel) (gx:=gap7Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(23/50:ℚ), (563/1600:ℚ), (157/1600:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (659/1600:ℚ), (157/1600:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)], ![(749/1600:ℚ), (11/32:ℚ), (157/1600:ℚ), (9/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (11/32:ℚ), (73/800:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (11/32:ℚ), (157/1600:ℚ), (133/1600:ℚ)], ![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (127/320:ℚ), (157/1600:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(186933393/1000000000:ℚ), (404384507/1000000000:ℚ), (4086821/10000000:ℚ)], ![(17924573/100000000:ℚ), (41057627/100000000:ℚ), (205089/500000:ℚ)], ![(7973747/62500000:ℚ), (21100783/50000000:ℚ), (112601097/250000000:ℚ)], ![(39682443/500000000:ℚ), (232144329/500000000:ℚ), (57043307/125000000:ℚ)], ![(15879569/200000000:ℚ), (460301077/1000000000:ℚ), (230150539/500000000:ℚ)], ![(187138551/1000000000:ℚ), (402649413/1000000000:ℚ), (102553009/250000000:ℚ)], ![(7483247/125000000:ℚ), (472355551/1000000000:ℚ), (467778473/1000000000:ℚ)], ![(180455577/1000000000:ℚ), (408236619/1000000000:ℚ), (102826951/250000000:ℚ)], ![(179151009/1000000000:ℚ), (51230973/125000000:ℚ), (411001207/1000000000:ℚ)], ![(44803911/250000000:ℚ), (204318977/500000000:ℚ), (206073201/500000000:ℚ)], ![(127718451/1000000000:ℚ), (41569577/100000000:ℚ), (456585779/1000000000:ℚ)], ![(11973501/200000000:ℚ), (472060063/1000000000:ℚ), (29254527/62500000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamLowStrip1010Chart1
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip0001Chart1

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)],![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)]⟩,
  ⟨![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)]⟩,
  ⟨![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)],![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)]⟩,
  ⟨![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)],![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)],![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)],![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)],![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)],![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)]⟩,
  ⟨![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)],![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 1 p.weights p.coefficients)

private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel

private theorem qloPos : 0 < qLo := by norm_num [qLo]

private theorem qhiTwo : qHi < 2 := by norm_num [qHi]

private theorem qBounds : (qLo:ℝ) ≤ criticalQ ∧ criticalQ ≤ (qHi:ℝ) :=
  criticalQ_tight_rational_bounds

private theorem qOne : 1 < criticalQ :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1

private theorem qTwo : criticalQ ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])

private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]

private def box_root : RayRectangle := RayRectangle.root

private def box_0 : RayRectangle := box_root.half true false

private def box_00 : RayRectangle := box_0.half false false

private def box_000 : RayRectangle := box_00.half true false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (5280423/33554432:ℚ) (533514771804,533514771818) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (61828441/33554432:ℚ) (26345710612025,26345710612199) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw2,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (4043/16777216:ℚ) (18432321,18432324) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (8392651/16777216:ℚ) (3335880004020,3335880004048) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (25161781/16777216:ℚ) (19010233378811,19010233378897) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (540935/16777216:ℚ) (43242406349,43242406354) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (16236281/16777216:ℚ) (9493813471327,9493813471334) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (17318151/16777216:ℚ) (10515825251505,10515825251511) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw8,pw8,pw9,pw10]⟩

private def pw11 := cornerPower qLo qHi (5337449/33554432:ℚ) (542675652453,542675652466) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (11439767/33554432:ℚ) (1816750026591,1816750026615) (by decide +kernel)

private def pw13 := cornerPower qLo qHi (22114665/33554432:ℚ) (5164301512725,5164301512751) (by decide +kernel)

private def pw14 := cornerPower qLo qHi (28216983/33554432:ℚ) (7598861116147,7598861116164) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw11,pw12,pw13,pw14]⟩

private def gap0Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap1Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw16.cert.values.hi

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw17 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw19 := cornerPower (2-qHi) (2-qLo) (32/59:ℚ) (7757534086310,7757534086364) (by decide +kernel)

private def pw20 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def shift_000 : Fin 3 → ℚ := ![(10284699/16777216:ℚ), (156889/524288:ℚ), (1969289/8388608:ℚ)]

private def mixed_000 : ℚ := (-573491/4194304:ℚ)

private def form_000 : CornerBilinear := cornerBilinearOf 1 shift_000 mixed_000

private theorem check_000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_000) (cross:=mixed_000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_000) (ps:=profiles) box_000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw18,pw19,pw20] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def pw21 := cornerPower qLo qHi (1331541/8388608:ℚ) (540858219381,540858219395) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (7057067/8388608:ℚ) (7603678478128,7603678478145) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (9720149/8388608:ℚ) (12630213460951,12630213460974) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw21,pw22,pw23,pw21]⟩

private def pw24 := cornerPower qLo qHi (1158545/16777216:ℚ) (144598721258,144598721265) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (7230063/16777216:ℚ) (2633739839335,2633739839361) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (17935761/16777216:ℚ) (11116389962790,11116389962801) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw24,pw25,pw26,pw25]⟩

private def pw27 := cornerPower qLo qHi (1784541/8388608:ℚ) (860292752729,860292752746) (by decide +kernel)

private def pw28 := cornerPower qLo qHi (6604067/8388608:ℚ) (6844734144350,6844734144370) (by decide +kernel)

private def pw29 := cornerPower qLo qHi (5978845/8388608:ℚ) (5846493014554,5846493014578) (by decide +kernel)

private def pw30 := cornerPower qLo qHi (2409763/8388608:ℚ) (1384844906452,1384844906474) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw27,pw28,pw29,pw30]⟩

private def gap2Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw31 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw32 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw33 := cornerPower (2-qHi) (2-qLo) (2/3:ℚ) (8451144436543,8451144436583) (by decide +kernel)

private def pw34 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def shift_0010 : Fin 3 → ℚ := ![(205519/262144:ℚ), (1956763/4194304:ℚ), (2040355/4194304:ℚ)]

private def mixed_0010 : ℚ := (64147/524288:ℚ)

private def form_0010 : CornerBilinear := cornerBilinearOf 1 shift_0010 mixed_0010

private theorem check_0010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0010) (cross:=mixed_0010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0010) (ps:=profiles) box_0010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw31,pw32,pw33,pw34] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_0011 : RayRectangle := box_001.half false true

private def pw35 := cornerPower qLo qHi (13880531/33554432:ℚ) (2468393728568,2468393728595) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (19673901/33554432:ℚ) (4290535797693,4290535797721) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw7,pw7,![pw35,pw36,pw35,pw36]⟩

private def pw37 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_0011 : Fin 3 → ℚ := ![(1646241/8388608:ℚ), (2896685/16777216:ℚ), (-77237/4194304:ℚ)]

private def mixed_0011 : ℚ := (-465251/524288:ℚ)

private def form_0011 : CornerBilinear := cornerBilinearOf 1 shift_0011 mixed_0011

private theorem check_0011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011) (cross:=mixed_0011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011) (ps:=profiles) box_0011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw34,pw37,pw38,pw32] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half false true

private def pw39 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw40 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw39,pw39,pw39,pw40]⟩

private def pw41 := cornerPower qLo qHi (22650043/33554432:ℚ) (5363857556054,5363857556080) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (10904389/33554432:ℚ) (1683847841702,1683847841726) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (44458821/33554432:ℚ) (15620508818425,15620508818474) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw0,pw7,![pw41,pw42,pw42,pw43]⟩

private def gap3Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw44 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw45 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def pw46 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw47 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_01 : Fin 3 → ℚ := ![(1000963/2097152:ℚ), (2896685/16777216:ℚ), (1814815/16777216:ℚ)]

private def mixed_01 : ℚ := (-1606581/4194304:ℚ)

private def form_01 : CornerBilinear := cornerBilinearOf 1 shift_01 mixed_01

private theorem check_01 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01) (cross:=mixed_01)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01) (ps:=profiles) box_01 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt7 pt8 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw44,pw45,pw46,pw47] (by decide +kernel) (gx:=gap3Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_0 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 false check_00 check_01

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def box_1000 : RayRectangle := box_100.half false false

private def box_10000 : RayRectangle := box_1000.half true false

private def pw48 := cornerPower qLo qHi (8876259/33554432:ℚ) (1215213469181,1215213469201) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (33066781/33554432:ℚ) (9770636400436,9770636400441) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (34042083/33554432:ℚ) (10231321857798,10231321857803) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw0,pw15,![pw48,pw49,pw50,pw48]⟩

private def pw51 := cornerPower qLo qHi (1594719/4194304:ℚ) (2159504966501,2159504966526) (by decide +kernel)

private def pw52 := cornerPower qLo qHi (3648161/4194304:ℚ) (8016293456283,8016293456298) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (2643295/4194304:ℚ) (4810524168877,4810524168904) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (502433/4194304:ℚ) (346200338028,346200338039) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw51,pw52,pw53,pw54]⟩

private def pw55 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def pw57 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw58 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_10000 : Fin 3 → ℚ := ![(205519/262144:ℚ), (1956763/4194304:ℚ), (-3494777/4194304:ℚ)]

private def mixed_10000 : ℚ := (-2069493/2097152:ℚ)

private def form_10000 : CornerBilinear := cornerBilinearOf 1 shift_10000 mixed_10000

private theorem check_10000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10000) (cross:=mixed_10000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10000) (ps:=profiles) box_10000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt10 pt6 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw57,pw58,pw59] (by decide +kernel) (gx:=gap1Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10001 : RayRectangle := box_1000.half true true

private def pw60 := cornerPower qLo qHi (2038309/4194304:ℚ) (3186315587081,3186315587108) (by decide +kernel)

private def pw61 := cornerPower qLo qHi (4253147/4194304:ℚ) (10223269221767,10223269221772) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (4135461/4194304:ℚ) (9778555602315,9778555602320) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw60,pw61,pw62,pw60]⟩

private def pw63 := cornerPower qLo qHi (16836731/33554432:ℚ) (3352094265886,3352094265914) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (33494917/33554432:ℚ) (9971902341791,9971902341794) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (59515/33554432:ℚ) (436086347,436086350) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw63,pw64,pw63,pw65]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw66.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw67 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_10001 : Fin 3 → ℚ := ![(1155881/8388608:ℚ), (216429/4194304:ℚ), (3466559/4194304:ℚ)]

private def mixed_10001 : ℚ := (1675617/1048576:ℚ)

private def form_10001 : CornerBilinear := cornerBilinearOf 1 shift_10001 mixed_10001

private theorem check_10001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10001) (cross:=mixed_10001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10001) (ps:=profiles) box_10001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt11 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw67,pw67,pw16] (by decide +kernel) (gx:=gap1Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_split box_1000 true check_10000 check_10001

private def box_1001 : RayRectangle := box_100.half false true

private def box_10010 : RayRectangle := box_1001.half true false

private def box_100100 : RayRectangle := box_10010.half false false

private def pw68 := cornerPower qLo qHi (11131261/33554432:ℚ) (1739711409728,1739711409751) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (22423171/33554432:ℚ) (5278952776099,5278952776125) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (19519869/33554432:ℚ) (4237416261350,4237416261378) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (14034563/33554432:ℚ) (2511949272397,2511949272423) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw15,pw7,![pw68,pw69,pw70,pw71]⟩

private def pw72 := cornerPower qLo qHi (3236363/8388608:ℚ) (2210078625939,2210078625964) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (7249397/8388608:ℚ) (7934733973485,7934733973500) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (3055093/8388608:ℚ) (2017119776560,2017119776585) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw72,pw73,pw72,pw74]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw66.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw66 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw75 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_100100 : Fin 3 → ℚ := ![(201207/4194304:ℚ), (826429/8388608:ℚ), (3092755/2097152:ℚ)]

private def mixed_100100 : ℚ := (3805397/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 1 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt11 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw56,pw75,pw76,pw34] (by decide +kernel) (gx:=gap6Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half false true

private def pw77 := cornerPower qLo qHi (18422361/33554432:ℚ) (3866058923076,3866058923104) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (23520679/33554432:ℚ) (5694298479824,5694298479848) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (10033753/33554432:ℚ) (1475793456590,1475793456612) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (15132071/33554432:ℚ) (2830338037575,2830338037602) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw7,pw15,![pw77,pw78,pw79,pw80]⟩

private def gap7Cap : ℚ := 4*(pw55.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw55 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw81 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def shift_100101 : Fin 3 → ℚ := ![(722517/2097152:ℚ), (2896685/16777216:ℚ), (-173763/2097152:ℚ)]

private def mixed_100101 : ℚ := (-2727639/1048576:ℚ)

private def form_100101 : CornerBilinear := cornerBilinearOf 1 shift_100101 mixed_100101

private theorem check_100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101) (cross:=mixed_100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101) (ps:=profiles) box_100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt7 pt16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw81,pw75,pw45,pw45] (by decide +kernel) (gx:=gap7Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_10010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 false check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half true true

private def box_100110 : RayRectangle := box_10011.half false false

private def pw82 := cornerPower qLo qHi (19374833/33554432:ℚ) (4187622695233,4187622695260) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (30956815/33554432:ℚ) (8801089245184,8801089245194) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (10986225/33554432:ℚ) (1703921020586,1703921020610) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (5790991/33554432:ℚ) (617558870567,617558870581) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw82,pw83,pw84,pw85]⟩

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw87 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def shift_100110 : Fin 3 → ℚ := ![(3178503/2097152:ℚ), (12423847/16777216:ℚ), (-4585479/4194304:ℚ)]

private def mixed_100110 : ℚ := (-1175201/524288:ℚ)

private def form_100110 : CornerBilinear := cornerBilinearOf 1 shift_100110 mixed_100110

private theorem check_100110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100110) (cross:=mixed_100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100110) (ps:=profiles) box_100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt13 pt15 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw57,pw86,pw87] (by decide +kernel) (gx:=gap6Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_100111 : RayRectangle := box_10011.half false true

private def box_1001110 : RayRectangle := box_100111.half false false

private def pw88 := cornerPower qLo qHi (7968399/16777216:ℚ) (3072587361837,3072587361864) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (13003121/16777216:ℚ) (6677110557685,6677110557706) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (5871247/16777216:ℚ) (1893536456231,1893536456255) (by decide +kernel)

private def pw91 := cornerPower qLo qHi (6711665/16777216:ℚ) (2340776052128,2340776052154) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw55,pw15,![pw88,pw89,pw90,pw91]⟩

private def pw92 := cornerPower qLo qHi (1237101/2097152:ℚ) (4331989202255,4331989202283) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (1908627/2097152:ℚ) (8613130225328,8613130225340) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (450669/2097152:ℚ) (874190468028,874190468046) (by decide +kernel)

private def pw95 := cornerPower qLo qHi (597907/2097152:ℚ) (1368363078552,1368363078573) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw92,pw93,pw94,pw95]⟩

private def pw96 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw97 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw97.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw98 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_1001110 : Fin 3 → ℚ := ![(-3466757/2097152:ℚ), (-866673/16777216:ℚ), (2910049/4194304:ℚ)]

private def mixed_1001110 : ℚ := (2572563/524288:ℚ)

private def form_1001110 : CornerBilinear := cornerBilinearOf 1 shift_1001110 mixed_1001110

private theorem check_1001110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001110) (cross:=mixed_1001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001110) (ps:=profiles) box_1001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt17 pt18 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw45,pw98,pw56,pw56] (by decide +kernel) (gx:=gap8Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_1001111 : RayRectangle := box_100111.half false true

private def pw99 := cornerPower qLo qHi (2660133/4194304:ℚ) (4859183254857,4859183254883) (by decide +kernel)

private def pw100 := cornerPower qLo qHi (3631323/4194304:ℚ) (7957730625063,7957730625079) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (562981/4194304:ℚ) (414619125911,414619125923) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (1534171/4194304:ℚ) (2031002015813,2031002015837) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw7,pw3,![pw99,pw100,pw101,pw102]⟩

private def gap9Cap : ℚ := 4*(pw96.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw96 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw103 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def shift_1001111 : Fin 3 → ℚ := ![(-693263/1048576:ℚ), (606779/8388608:ℚ), (1335601/4194304:ℚ)]

private def mixed_1001111 : ℚ := (998115/524288:ℚ)

private def form_1001111 : CornerBilinear := cornerBilinearOf 1 shift_1001111 mixed_1001111

private theorem check_1001111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001111) (cross:=mixed_1001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001111) (ps:=profiles) box_1001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt19 pt16 pt20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw98,pw87,pw103] (by decide +kernel) (gx:=gap9Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_100111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100111 :=
  adaptiveCornerCheck_split box_100111 false check_1001110 check_1001111

private theorem check_10011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_split box_10011 false check_100110 check_100111

private theorem check_1001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 true check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 false check_1000 check_1001

private def box_101 : RayRectangle := box_10.half true true

private def box_1010 : RayRectangle := box_101.half false false

private def box_10100 : RayRectangle := box_1010.half true false

private def pw104 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (5656475/8388608:ℚ) (5354798499008,5354798499033) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (9023589/8388608:ℚ) (11226038310863,11226038310875) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (7753627/8388608:ℚ) (8827100354212,8827100354222) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw0,pw104,![pw105,pw106,pw107,pw105]⟩

private def pw108 := cornerPower qLo qHi (12449005/16777216:ℚ) (6231781690221,6231781690244) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (16911123/16777216:ℚ) (10126798440476,10126798440480) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (8254701/16777216:ℚ) (3249392325079,3249392325107) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (4060397/16777216:ℚ) (1055414702557,1055414702576) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw3,pw104,![pw108,pw109,pw110,pw111]⟩

private def gap10Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw16.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw112 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def shift_10100 : Fin 3 → ℚ := ![(11342051/8388608:ℚ), (9508243/8388608:ℚ), (-2804413/2097152:ℚ)]

private def mixed_10100 : ℚ := (-1741851/2097152:ℚ)

private def form_10100 : CornerBilinear := cornerBilinearOf 1 shift_10100 mixed_10100

private theorem check_10100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10100) (cross:=mixed_10100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10100) (ps:=profiles) box_10100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt21 pt13 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw38,pw57,pw44] (by decide +kernel) (gx:=gap1Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10101 : RayRectangle := box_1010.half true true

private def pw113 := cornerPower qLo qHi (1670877/2097152:ℚ) (6975692006128,6975692006147) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (2523427/2097152:ℚ) (13408151628179,13408151628208) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw113,pw114,pw113,pw113]⟩

private def pw115 := cornerPower qLo qHi (29189709/33554432:ℚ) (8018218179882,8018218179897) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (37919155/33554432:ℚ) (12138789822127,12138789822146) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (12412493/33554432:ℚ) (2067612545767,2067612545792) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw115,pw116,pw117,pw117]⟩

private def gap11Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw112.cert.values.hi

private theorem gap11 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw118 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_10101 : Fin 3 → ℚ := ![(6667199/8388608:ℚ), (1516447/8388608:ℚ), (-140481/2097152:ℚ)]

private def mixed_10101 : ℚ := (-183567/2097152:ℚ)

private def form_10101 : CornerBilinear := cornerBilinearOf 1 shift_10101 mixed_10101

private theorem check_10101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10101) (cross:=mixed_10101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10101) (ps:=profiles) box_10101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt23 pt22 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw118,pw98,pw37] (by decide +kernel) (gx:=gap1Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_1010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1010 :=
  adaptiveCornerCheck_split box_1010 true check_10100 check_10101

private def box_1011 : RayRectangle := box_101.half false true

private def box_10110 : RayRectangle := box_1011.half false false

private def box_101100 : RayRectangle := box_10110.half true false

private def pw119 := cornerPower qLo qHi (25607179/33554432:ℚ) (6515446415690,6515446415712) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (33113077/33554432:ℚ) (9792326980421,9792326980425) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (8829963/33554432:ℚ) (1205182992591,1205182992611) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (441355/33554432:ℚ) (10441094278,10441094281) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw15,pw104,![pw119,pw120,pw121,pw122]⟩

private def pw123 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_101100 : Fin 3 → ℚ := ![(-7819/16384:ℚ), (3671107/16777216:ℚ), (-209109/4194304:ℚ)]

private def mixed_101100 : ℚ := (1828933/1048576:ℚ)

private def form_101100 : CornerBilinear := cornerBilinearOf 1 shift_101100 mixed_101100

private theorem check_101100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101100) (cross:=mixed_101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101100) (ps:=profiles) box_101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt22 pt17 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw67,pw18,pw66] (by decide +kernel) (gx:=gap6Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_101101 : RayRectangle := box_10110.half true true

private def pw124 := cornerPower qLo qHi (15400733/16777216:ℚ) (8731190518998,8731190519009) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (18153699/16777216:ℚ) (11331239324440,11331239324453) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (2817821/16777216:ℚ) (591508188140,591508188155) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw124,pw125,pw126,pw126]⟩

private def pw127 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_101101 : Fin 3 → ℚ := ![(6192899/4194304:ℚ), (8751493/16777216:ℚ), (-1902571/4194304:ℚ)]

private def mixed_101101 : ℚ := (-225647/262144:ℚ)

private def form_101101 : CornerBilinear := cornerBilinearOf 1 shift_101101 mixed_101101

private theorem check_101101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101101) (cross:=mixed_101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101101) (ps:=profiles) box_101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt25 pt26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw127,pw16,pw87] (by decide +kernel) (gx:=gap6Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_10110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10110 :=
  adaptiveCornerCheck_split box_10110 true check_101100 check_101101

private def box_10111 : RayRectangle := box_1011.half false true

private def box_101110 : RayRectangle := box_10111.half true false

private def box_1011100 : RayRectangle := box_101110.half false false

private def pw128 := cornerPower qLo qHi (25888945/33554432:ℚ) (6629440770815,6629440770836) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (32831311/33554432:ℚ) (9660589165877,9660589165882) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (4917425/33554432:ℚ) (476564866788,476564866800) (by decide +kernel)

private def pw131 := cornerPower qLo qHi (3471183/33554432:ℚ) (274397545621,274397545631) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw55,pw104,![pw128,pw129,pw130,pw131]⟩

private def pw132 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def shift_1011100 : Fin 3 → ℚ := ![(1404335/2097152:ℚ), (8481441/16777216:ℚ), (-220501/524288:ℚ)]

private def mixed_1011100 : ℚ := (137017/524288:ℚ)

private def form_1011100 : CornerBilinear := cornerBilinearOf 1 shift_1011100 mixed_1011100

private theorem check_1011100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011100) (cross:=mixed_1011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011100) (ps:=profiles) box_1011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt25 pt19 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw123,pw57,pw132,pw59] (by decide +kernel) (gx:=gap8Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_1011101 : RayRectangle := box_101110.half false true

private def box_10111010 : RayRectangle := box_1011101.half false false

private def pw133 := cornerPower qLo qHi (632505/1048576:ℚ) (4487905992424,4487905992451) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (940359/1048576:ℚ) (8414366082319,8414366082332) (by decide +kernel)

private def pw135 := cornerPower qLo qHi (173753/1048576:ℚ) (578990084313,578990084327) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (350535/1048576:ℚ) (1761027879794,1761027879817) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw96,pw3,![pw133,pw134,pw135,pw136]⟩

private def pw137 := cornerPower qLo qHi (13257525/16777216:ℚ) (6885346335235,6885346335255) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (16102603/16777216:ℚ) (9370223056297,9370223056304) (by decide +kernel)

private def pw139 := cornerPower qLo qHi (1723189/16777216:ℚ) (271296191342,271296191351) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (2471115/16777216:ℚ) (480380637984,480380637996) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw96,pw104,![pw137,pw138,pw139,pw140]⟩

private def pw141 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw142 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap12Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw142.cert.values.hi

private theorem gap12 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_10111010 : Fin 3 → ℚ := ![(480577/524288:ℚ), (4499707/8388608:ℚ), (-2260147/4194304:ℚ)]

private def mixed_10111010 : ℚ := (-179561/262144:ℚ)

private def form_10111010 : CornerBilinear := cornerBilinearOf 1 shift_10111010 mixed_10111010

private theorem check_10111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10111010) (cross:=mixed_10111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10111010) (ps:=profiles) box_10111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt27 pt28 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw57,pw31,pw132] (by decide +kernel) (gx:=gap12Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_10111011 : RayRectangle := box_1011101.half false true

private def box_101110110 : RayRectangle := box_10111011.half true false

private def pw143 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (5809855/8388608:ℚ) (5586753123193,5586753123218) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (7821633/8388608:ℚ) (8950124600324,8950124600334) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (1091263/8388608:ℚ) (394550747616,394550747628) (by decide +kernel)

private def pw147 := cornerPower qLo qHi (2054465/8388608:ℚ) (1075478997735,1075478997755) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw96,pw143,![pw144,pw145,pw146,pw147]⟩

private def pw148 := cornerPower qLo qHi (12065057/16777216:ℚ) (5929914050555,5929914050579) (by decide +kernel)

private def pw149 := cornerPower qLo qHi (15197919/16777216:ℚ) (8549651530444,8549651530456) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1579297/16777216:ℚ) (236277620367,236277620376) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (4712159/16777216:ℚ) (1336267004086,1336267004107) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw7,pw143,![pw148,pw149,pw150,pw151]⟩

private def gap13Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap14Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw16.cert.values.hi

private theorem gap14 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_101110110 : Fin 3 → ℚ := ![(-37073/65536:ℚ), (107693/262144:ℚ), (-375949/1048576:ℚ)]

private def mixed_101110110 : ℚ := (75105/65536:ℚ)

private def form_101110110 : CornerBilinear := cornerBilinearOf 1 shift_101110110 mixed_101110110

private theorem check_101110110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101110110) (cross:=mixed_101110110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101110110) (ps:=profiles) box_101110110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt30 pt20 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw98,pw17,pw87] (by decide +kernel) (gx:=gap13Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_101110111 : RayRectangle := box_10111011.half true true

private def pw152 := cornerPower qLo qHi (13572339/16777216:ℚ) (7146281418611,7146281418630) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (15787789/16777216:ℚ) (9081534493097,9081534493106) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (989427/16777216:ℚ) (112602574381,112602574387) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (3204877/16777216:ℚ) (725365572634,725365572650) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw7,pw104,![pw152,pw153,pw154,pw155]⟩

private def pw156 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def gap15Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw156.cert.values.hi

private theorem gap15 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_separated pw156 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw157 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def pw158 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_101110111 : Fin 3 → ℚ := ![(-143431/131072:ℚ), (3859961/8388608:ℚ), (-229353/524288:ℚ)]

private def mixed_101110111 : ℚ := (130533/65536:ℚ)

private def form_101110111 : CornerBilinear := cornerBilinearOf 1 shift_101110111 mixed_101110111

private theorem check_101110111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101110111) (cross:=mixed_101110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101110111) (ps:=profiles) box_101110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt29 pt31 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw37,pw46,pw157,pw158] (by decide +kernel) (gx:=gap13Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_10111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111011 :=
  adaptiveCornerCheck_split box_10111011 true check_101110110 check_101110111

private theorem check_1011101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011101 :=
  adaptiveCornerCheck_split box_1011101 false check_10111010 check_10111011

private theorem check_101110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101110 :=
  adaptiveCornerCheck_split box_101110 false check_1011100 check_1011101

private def box_101111 : RayRectangle := box_10111.half true true

private def box_1011110 : RayRectangle := box_101111.half false false

private def pw159 := cornerPower qLo qHi (31847553/33554432:ℚ) (9205827684618,9205827684627) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (35261311/33554432:ℚ) (10818166596393,10818166596402) (by decide +kernel)

private def pw161 := cornerPower qLo qHi (2487425/33554432:ℚ) (161805223595,161805223603) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw159,pw160,pw161,pw161]⟩

private def shift_1011110 : Fin 3 → ℚ := ![(4108349/2097152:ℚ), (2693823/4194304:ℚ), (-2528625/4194304:ℚ)]

private def mixed_1011110 : ℚ := (-764321/524288:ℚ)

private def form_1011110 : CornerBilinear := cornerBilinearOf 1 shift_1011110 mixed_1011110

private theorem check_1011110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1011110) (cross:=mixed_1011110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1011110) (ps:=profiles) box_1011110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt25 pt26 pt27 pt33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw38,pw158,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_1011111 : RayRectangle := box_101111.half false true

private def box_10111110 : RayRectangle := box_1011111.half true false

private def box_101111100 : RayRectangle := box_10111110.half false false

private def pw162 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (7400651/8388608:ℚ) (8198726114607,8198726114621) (by decide +kernel)

private def pw164 := cornerPower qLo qHi (8327989/8388608:ℚ) (9885707415562,9885707415566) (by decide +kernel)

private def pw165 := cornerPower qLo qHi (1109195/8388608:ℚ) (404875954240,404875954252) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (60619/8388608:ℚ) (4040793843,4040793847) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw55,pw162,![pw163,pw164,pw165,pw166]⟩

private def pw167 := cornerPower qLo qHi (15157823/16777216:ℚ) (8513928445339,8513928445351) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (16299457/16777216:ℚ) (9552429846362,9552429846368) (by decide +kernel)

private def pw169 := cornerPower qLo qHi (1526335/16777216:ℚ) (223842752347,223842752356) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (570817/16777216:ℚ) (47089231929,47089231933) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw96,pw162,![pw167,pw168,pw169,pw170]⟩

private def gap16Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw112.cert.values.hi

private theorem gap16 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_separated pw112 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw171 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_101111100 : Fin 3 → ℚ := ![(944093/1048576:ℚ), (12961259/16777216:ℚ), (-1790381/2097152:ℚ)]

private def mixed_101111100 : ℚ := (-86937/131072:ℚ)

private def form_101111100 : CornerBilinear := cornerBilinearOf 1 shift_101111100 mixed_101111100

private theorem check_101111100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111100) (cross:=mixed_101111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111100) (ps:=profiles) box_101111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt34 pt29 pt35 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw57,pw157,pw157] (by decide +kernel) (gx:=gap12Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_101111101 : RayRectangle := box_10111110.half false true

private def pw172 := cornerPower qLo qHi (15325473/16777216:ℚ) (8663660996281,8663660996292) (by decide +kernel)

private def pw173 := cornerPower qLo qHi (16131807/16777216:ℚ) (9397172228369,9397172228376) (by decide +kernel)

private def pw174 := cornerPower qLo qHi (645409/16777216:ℚ) (57208495202,57208495207) (by decide +kernel)

private def pw175 := cornerPower qLo qHi (1451743/16777216:ℚ) (206754066056,206754066064) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw7,pw162,![pw172,pw173,pw174,pw175]⟩

private def shift_101111101 : Fin 3 → ℚ := ![(-336755/262144:ℚ), (5335073/8388608:ℚ), (-352279/524288:ℚ)]

private def mixed_101111101 : ℚ := (36791/16384:ℚ)

private def form_101111101 : CornerBilinear := cornerBilinearOf 1 shift_101111101 mixed_101111101

private theorem check_101111101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111101) (cross:=mixed_101111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111101) (ps:=profiles) box_101111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt29 pt35 pt32 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw57,pw97,pw31] (by decide +kernel) (gx:=gap13Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_10111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111110 :=
  adaptiveCornerCheck_split box_10111110 false check_101111100 check_101111101

private def box_10111111 : RayRectangle := box_1011111.half true true

private def box_101111110 : RayRectangle := box_10111111.half false false

private def pw176 := cornerPower qLo qHi (8129421/8388608:ℚ) (9514730881220,9514730881226) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (8647795/8388608:ℚ) (10494120559043,10494120559050) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (265101/8388608:ℚ) (41890426537,41890426542) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw96,pw0,![pw176,pw177,pw178,pw178]⟩

private def gap17Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw75.cert.values.hi

private theorem gap17 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_separated pw75 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw179 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def shift_101111110 : Fin 3 → ℚ := ![(35157/1048576:ℚ), (862417/16777216:ℚ), (-61975/2097152:ℚ)]

private def mixed_101111110 : ℚ := (42911/131072:ℚ)

private def form_101111110 : CornerBilinear := cornerBilinearOf 1 shift_101111110 mixed_101111110

private theorem check_101111110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111110) (cross:=mixed_101111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111110) (ps:=profiles) box_101111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt34 pt33 pt35 pt37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw20,pw157,pw179] (by decide +kernel) (gx:=gap12Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_101111111 : RayRectangle := box_10111111.half false true

private def pt38 : CornerPoint qLo qHi := ⟨pw7,pw0,![pw0,pw0,pw7,pw7]⟩

private def shift_101111111 : Fin 3 → ℚ := ![(1405853/262144:ℚ), (403167/1048576:ℚ), (-403167/1048576:ℚ)]

private def mixed_101111111 : ℚ := (-87681/16384:ℚ)

private def form_101111111 : CornerBilinear := cornerBilinearOf 1 shift_101111111 mixed_101111111

private theorem check_101111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101111111) (cross:=mixed_101111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101111111) (ps:=profiles) box_101111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt37 pt36 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw67,pw179,pw179] (by decide +kernel) (gx:=gap13Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_10111111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111111 :=
  adaptiveCornerCheck_split box_10111111 false check_101111110 check_101111111

private theorem check_1011111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011111 :=
  adaptiveCornerCheck_split box_1011111 true check_10111110 check_10111111

private theorem check_101111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101111 :=
  adaptiveCornerCheck_split box_101111 false check_1011110 check_1011111

private theorem check_10111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10111 :=
  adaptiveCornerCheck_split box_10111 true check_101110 check_101111

private theorem check_1011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1011 :=
  adaptiveCornerCheck_split box_1011 false check_10110 check_10111

private theorem check_101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_split box_101 false check_1010 check_1011

private theorem check_10 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw180 := cornerPower qLo qHi (17839927/33554432:ℚ) (3674131792853,3674131792881) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (15714505/33554432:ℚ) (3004937158301,3004937158329) (by decide +kernel)

private def pw182 := cornerPower qLo qHi (1062711/33554432:ℚ) (42034965918,42034965922) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (32491721/33554432:ℚ) (9502693020175,9502693020182) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw3,pw7,![pw180,pw181,pw182,pw183]⟩

private def pw184 := cornerPower qLo qHi (23258809/33554432:ℚ) (5594142614623,5594142614647) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (18684231/33554432:ℚ) (3953522304559,3953522304586) (by decide +kernel)

private def pw186 := cornerPower qLo qHi (1907015/33554432:ℚ) (106192632286,106192632292) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (27072839/33554432:ℚ) (7116328560618,7116328560638) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw3,pw15,![pw184,pw185,pw186,pw187]⟩

private def gap18Cap : ℚ := 4*(pw15.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw15 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11000 : Fin 3 → ℚ := ![(1107303/2097152:ℚ), (2896685/16777216:ℚ), (-173763/2097152:ℚ)]

private def mixed_11000 : ℚ := (-219263/524288:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 1 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt16 pt39 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw76,pw76,pw34,pw46] (by decide +kernel) (gx:=gap18Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def pw188 := cornerPower qLo qHi (1242499/2097152:ℚ) (4361986880861,4361986880888) (by decide +kernel)

private def pw189 := cornerPower qLo qHi (1378941/2097152:ℚ) (5145212695035,5145212695061) (by decide +kernel)

private def pw190 := cornerPower qLo qHi (193923/2097152:ℚ) (229693043616,229693043625) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw15,pw15,![pw188,pw189,pw190,pw189]⟩

private def pw191 := cornerPower qLo qHi (3123569/4194304:ℚ) (6267738248311,6267738248334) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (3167887/4194304:ℚ) (6409270003410,6409270003432) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (22159/4194304:ℚ) (2459611079,2459611082) (by decide +kernel)

private def pw194 := cornerPower qLo qHi (2119311/4194304:ℚ) (3389329219472,3389329219500) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw15,pw3,![pw191,pw192,pw193,pw194]⟩

private def shift_110010 : Fin 3 → ℚ := ![(2493273/2097152:ℚ), (606779/8388608:ℚ), (1335601/4194304:ℚ)]

private def mixed_110010 : ℚ := (-2249865/1048576:ℚ)

private def form_110010 : CornerBilinear := cornerBilinearOf 1 shift_110010 mixed_110010

private theorem check_110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110010) (cross:=mixed_110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110010) (ps:=profiles) box_110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt20 pt41 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw112,pw75,pw59,pw44] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_110011 : RayRectangle := box_11001.half false true

private def pw195 := cornerPower qLo qHi (27855147/33554432:ℚ) (7444998234997,7444998235015) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (22476501/33554432:ℚ) (5298866075490,5298866075516) (by decide +kernel)

private def pw197 := cornerPower qLo qHi (5699285/33554432:ℚ) (602130446826,602130446840) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw195,pw196,pw197,pw196]⟩

private def shift_110011 : Fin 3 → ℚ := ![(303249/4194304:ℚ), (5896855/16777216:ℚ), (-713247/2097152:ℚ)]

private def mixed_110011 : ℚ := (256115/524288:ℚ)

private def form_110011 : CornerBilinear := cornerBilinearOf 1 shift_110011 mixed_110011

private theorem check_110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110011) (cross:=mixed_110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110011) (ps:=profiles) box_110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt42 pt40 pt43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw123,pw17,pw37] (by decide +kernel) (gx:=gap5Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_11001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw198 := cornerPower qLo qHi (15860579/16777216:ℚ) (9147987327557,9147987327566) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (9305245/16777216:ℚ) (3928820135234,3928820135262) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (17693853/16777216:ℚ) (10879692634325,10879692634335) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw198,pw199,pw199,pw200]⟩

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw16.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw16 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw201 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(894623/2097152:ℚ), (3747405/16777216:ℚ), (-2570717/8388608:ℚ)]

private def mixed_1101 : ℚ := (944105/4194304:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 1 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt43 pt9 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw46,pw44,pw81,pw201] (by decide +kernel) (gx:=gap19Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def box_111000 : RayRectangle := box_11100.half true false

private def box_1110000 : RayRectangle := box_111000.half false false

private def box_11100000 : RayRectangle := box_1110000.half false false

private def pw202 := cornerPower qLo qHi (1402499/2097152:ℚ) (5285227724727,5285227724753) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (1743229/2097152:ℚ) (7460473556755,7460473556773) (by decide +kernel)

private def pw204 := cornerPower qLo qHi (222851/2097152:ℚ) (286322992855,286322992865) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (825725/2097152:ℚ) (2282527066757,2282527066782) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw96,pw3,![pw202,pw203,pw204,pw205]⟩

private def pw206 := cornerPower qLo qHi (28119417/33554432:ℚ) (7557258965589,7557258965606) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (30600839/33554432:ℚ) (8641223871083,8641223871094) (by decide +kernel)

private def pw208 := cornerPower qLo qHi (856441/33554432:ℚ) (29858749700,29858749704) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (7532167/33554432:ℚ) (936761121944,936761121962) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw96,pw104,![pw206,pw207,pw208,pw209]⟩

private def gap20Cap : ℚ := 4*(pw141.cert.values.hi)

private theorem gap20 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_uniform pw141 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11100000 : Fin 3 → ℚ := ![(-239353/524288:ℚ), (1805845/4194304:ℚ), (-834655/2097152:ℚ)]

private def mixed_11100000 : ℚ := (184181/262144:ℚ)

private def form_11100000 : CornerBilinear := cornerBilinearOf 1 shift_11100000 mixed_11100000

private theorem check_11100000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100000) (cross:=mixed_11100000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100000) (ps:=profiles) box_11100000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt32 pt45 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw32,pw46,pw157,pw56] (by decide +kernel) (gx:=gap20Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_11100001 : RayRectangle := box_1110000.half false true

private def pw210 := cornerPower qLo qHi (23309135/33554432:ℚ) (5613339560565,5613339560590) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (27022513/33554432:ℚ) (7095373093506,7095373093525) (by decide +kernel)

private def pw212 := cornerPower qLo qHi (2337615/33554432:ℚ) (146634103880,146634103887) (by decide +kernel)

private def pw213 := cornerPower qLo qHi (14439601/33554432:ℚ) (2627817100519,2627817100545) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw55,pw3,![pw210,pw211,pw212,pw213]⟩

private def pw214 := cornerPower qLo qHi (903185/1048576:ℚ) (7893282810729,7893282810744) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (931823/1048576:ℚ) (8293627773354,8293627773368) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (14319/1048576:ℚ) (11080023309,11080023313) (by decide +kernel)

private def pw217 := cornerPower qLo qHi (276463/1048576:ℚ) (1208830806116,1208830806137) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw55,pw104,![pw214,pw215,pw216,pw217]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw142.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw142 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11100001 : Fin 3 → ℚ := ![(6129/1048576:ℚ), (6738545/16777216:ℚ), (-1571777/4194304:ℚ)]

private def mixed_11100001 : ℚ := (10831/32768:ℚ)

private def form_11100001 : CornerBilinear := cornerBilinearOf 1 shift_11100001 mixed_11100001

private theorem check_11100001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100001) (cross:=mixed_11100001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100001) (ps:=profiles) box_11100001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt46 pt47 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw75,pw98,pw97,pw34] (by decide +kernel) (gx:=gap21Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_1110000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110000 :=
  adaptiveCornerCheck_split box_1110000 false check_11100000 check_11100001

private def box_1110001 : RayRectangle := box_111000.half false true

private def pw218 := cornerPower qLo qHi (30380993/33554432:ℚ) (8543034373413,8543034373425) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (28339263/33554432:ℚ) (7651120241434,7651120241451) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (3173439/33554432:ℚ) (238040100260,238040100269) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (11562047/33554432:ℚ) (1847624962034,1847624962058) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw15,pw104,![pw218,pw219,pw220,pw221]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw97.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw97 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1110001 : Fin 3 → ℚ := ![(17047/2097152:ℚ), (1683439/4194304:ℚ), (-1598825/4194304:ℚ)]

private def mixed_1110001 : ℚ := (25043/65536:ℚ)

private def form_1110001 : CornerBilinear := cornerBilinearOf 1 shift_1110001 mixed_1110001

private theorem check_1110001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110001) (cross:=mixed_1110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110001) (ps:=profiles) box_1110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt48 pt42 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw171,pw171,pw97,pw18] (by decide +kernel) (gx:=gap22Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private theorem check_111000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111000 :=
  adaptiveCornerCheck_split box_111000 false check_1110000 check_1110001

private def box_111001 : RayRectangle := box_11100.half true true

private def box_1110010 : RayRectangle := box_111001.half false false

private def box_11100100 : RayRectangle := box_1110010.half true false

private def box_111001000 : RayRectangle := box_11100100.half false false

private def pw222 := cornerPower qLo qHi (7813065/8388608:ℚ) (8934590328192,8934590328201) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (7915575/8388608:ℚ) (9121098912705,9121098912714) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (51255/8388608:ℚ) (3097180145,3097180148) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (1099831/8388608:ℚ) (399471901929,399471901941) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw96,pw162,![pw222,pw223,pw224,pw225]⟩

private def shift_111001000 : Fin 3 → ℚ := ![(-2166713/1048576:ℚ), (5335073/8388608:ℚ), (-352279/524288:ℚ)]

private def mixed_111001000 : ℚ := (373425/131072:ℚ)

private def form_111001000 : CornerBilinear := cornerBilinearOf 1 shift_111001000 mixed_111001000

private theorem check_111001000 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001000) (cross:=mixed_111001000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001000) (ps:=profiles) box_111001000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt36 pt46 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw46,pw142,pw66] (by decide +kernel) (gx:=gap20Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_111001001 : RayRectangle := box_11100100.half false true

private def pw226 := cornerPower qLo qHi (31350199/33554432:ℚ) (8979009001696,8979009001706) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (31564361/33554432:ℚ) (9076421696559,9076421696568) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (2204233/33554432:ℚ) (133596137449,133596137456) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (6398537/33554432:ℚ) (723354679974,723354679990) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw55,pw162,![pw226,pw227,pw228,pw229]⟩

private def shift_111001001 : Fin 3 → ℚ := ![(-3841311/1048576:ℚ), (1543093/2097152:ℚ), (-1720255/2097152:ℚ)]

private def mixed_111001001 : ℚ := (171141/32768:ℚ)

private def form_111001001 : CornerBilinear := cornerBilinearOf 1 shift_111001001 mixed_111001001

private theorem check_111001001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111001001) (cross:=mixed_111001001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111001001) (ps:=profiles) box_111001001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt46 pt50 pt48 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw98,pw46,pw179,pw158] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11100100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100100 :=
  adaptiveCornerCheck_split box_11100100 false check_111001000 check_111001001

private def box_11100101 : RayRectangle := box_1110010.half true true

private def pw230 := cornerPower qLo qHi (34398743/33554432:ℚ) (10401740025111,10401740025117) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (32710121/33554432:ℚ) (9604130346427,9604130346433) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (3349993/33554432:ℚ) (259369275169,259369275178) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw55,pw0,![pw230,pw231,pw232,pw232]⟩

private def gap23Cap : ℚ := 4*(pw96.cert.values.hi)

private theorem gap23 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_uniform pw96 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_11100101 : Fin 3 → ℚ := ![(2413305/2097152:ℚ), (403167/1048576:ℚ), (-403167/1048576:ℚ)]

private def mixed_11100101 : ℚ := (-72529/131072:ℚ)

private def form_11100101 : CornerBilinear := cornerBilinearOf 1 shift_11100101 mixed_11100101

private theorem check_11100101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100101) (cross:=mixed_11100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100101) (ps:=profiles) box_11100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt36 pt38 pt51 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw57,pw97,pw31] (by decide +kernel) (gx:=gap23Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private theorem check_1110010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110010 :=
  adaptiveCornerCheck_split box_1110010 true check_11100100 check_11100101

private def box_1110011 : RayRectangle := box_111001.half false true

private def pw233 := cornerPower qLo qHi (17276843/16777216:ℚ) (10476097698862,10476097698869) (by decide +kernel)

private def pw234 := cornerPower qLo qHi (16277589/16777216:ℚ) (9532125066150,9532125066156) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (3694677/16777216:ℚ) (908766529812,908766529830) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw15,pw0,![pw233,pw234,pw235,pw235]⟩

private def shift_1110011 : Fin 3 → ℚ := ![(-3354311/2097152:ℚ), (2454307/4194304:ℚ), (-2626649/4194304:ℚ)]

private def mixed_1110011 : ℚ := (662065/262144:ℚ)

private def form_1110011 : CornerBilinear := cornerBilinearOf 1 shift_1110011 mixed_1110011

private theorem check_1110011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1110011) (cross:=mixed_1110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1110011) (ps:=profiles) box_1110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt48 pt52 pt49 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw57,pw66,pw87] (by decide +kernel) (gx:=gap22Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_111001 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111001 :=
  adaptiveCornerCheck_split box_111001 false check_1110010 check_1110011

private theorem check_11100 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_split box_11100 true check_111000 check_111001

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw236 := cornerPower qLo qHi (16303887/16777216:ℚ) (9556545112804,9556545112810) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (13056241/16777216:ℚ) (6720395448851,6720395448872) (by decide +kernel)

private def pw238 := cornerPower qLo qHi (4667633/16777216:ℚ) (1316309672202,1316309672223) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (8861937/16777216:ℚ) (3636321575681,3636321575709) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw3,pw104,![pw236,pw237,pw238,pw239]⟩

private def shift_111010 : Fin 3 → ℚ := ![(48081/4194304:ℚ), (6719769/16777216:ℚ), (-1837951/4194304:ℚ)]

private def mixed_111010 : ℚ := (319907/524288:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 1 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt49 pt43 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw57,pw75,pw158,pw44] (by decide +kernel) (gx:=gap5Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw240 := cornerPower qLo qHi (9192691/8388608:ℚ) (11561299099389,11561299099403) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (7584525/8388608:ℚ) (8523925451076,8523925451089) (by decide +kernel)

private def pw242 := cornerPower qLo qHi (3390221/8388608:ℚ) (2378908061176,2378908061202) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw240,pw241,pw242,pw242]⟩

private def pw243 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_111011 : Fin 3 → ℚ := ![(969207/2097152:ℚ), (73137/1048576:ℚ), (2977/1048576:ℚ)]

private def mixed_111011 : ℚ := (9703/1048576:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 1 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt53 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw243,pw57,pw56,pw18] (by decide +kernel) (gx:=gap5Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw114,pw113,pw113,pw113]⟩

private def shift_1111 : Fin 3 → ℚ := ![(2130327/4194304:ℚ), (245705/2097152:ℚ), (-98619/1048576:ℚ)]

private def mixed_1111 : ℚ := (261943/4194304:ℚ)

private def form_1111 : CornerBilinear := cornerBilinearOf 1 shift_1111 mixed_1111

private theorem check_1111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111) (cross:=mixed_1111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111) (ps:=profiles) box_1111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt55 pt44 pt56 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw118,pw171,pw37,pw20] (by decide +kernel) (gx:=gap19Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_111 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 1 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 1 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 9 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)]]

def coeffs : Fin 9 → Fin 3 → ℚ := ![![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)], ![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)], ![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)], ![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)], ![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)], ![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)], ![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)], ![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)], ![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 9, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 1 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamLowStrip0001Chart1
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(23/50:ℚ), (563/1600:ℚ), (157/1600:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (9/25:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(23/50:ℚ), (659/1600:ℚ), (157/1600:ℚ), (3/100:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/25:ℚ), (1/25:ℚ)], ![(23/50:ℚ), (23/50:ℚ), (1/20:ℚ), (3/100:ℚ)], ![(749/1600:ℚ), (11/32:ℚ), (157/1600:ℚ), (9/100:ℚ)], ![(47/100:ℚ), (47/100:ℚ), (3/100:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (11/32:ℚ), (73/800:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (11/32:ℚ), (157/1600:ℚ), (133/1600:ℚ)], ![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (127/320:ℚ), (157/1600:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/200:ℚ), (3/100:ℚ), (3/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(186933393/1000000000:ℚ), (404384507/1000000000:ℚ), (4086821/10000000:ℚ)], ![(17924573/100000000:ℚ), (41057627/100000000:ℚ), (205089/500000:ℚ)], ![(7973747/62500000:ℚ), (21100783/50000000:ℚ), (112601097/250000000:ℚ)], ![(39682443/500000000:ℚ), (232144329/500000000:ℚ), (57043307/125000000:ℚ)], ![(15879569/200000000:ℚ), (460301077/1000000000:ℚ), (230150539/500000000:ℚ)], ![(187138551/1000000000:ℚ), (402649413/1000000000:ℚ), (102553009/250000000:ℚ)], ![(7483247/125000000:ℚ), (472355551/1000000000:ℚ), (467778473/1000000000:ℚ)], ![(180455577/1000000000:ℚ), (408236619/1000000000:ℚ), (102826951/250000000:ℚ)], ![(179151009/1000000000:ℚ), (51230973/125000000:ℚ), (411001207/1000000000:ℚ)], ![(44803911/250000000:ℚ), (204318977/500000000:ℚ), (206073201/500000000:ℚ)], ![(127718451/1000000000:ℚ), (41569577/100000000:ℚ), (456585779/1000000000:ℚ)], ![(11973501/200000000:ℚ), (472060063/1000000000:ℚ), (29254527/62500000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, 1, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 9 → Fin 4 → ℚ := ![![(431/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (9/100:ℚ)], ![(467/1200:ℚ), (467/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(41/100:ℚ), (41/100:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(503/1200:ℚ), (431/1200:ℚ), (23/120:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (133/1200:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (431/1200:ℚ), (41/240:ℚ), (3/100:ℚ)], ![(11/25:ℚ), (19/50:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (3/50:ℚ), (3/50:ℚ)], ![(11/25:ℚ), (11/25:ℚ), (9/100:ℚ), (3/100:ℚ)]]
      let A : Fin 9 → Fin 3 → ℚ := ![![(33377373/125000000:ℚ), (368382639/1000000000:ℚ), (364598377/1000000000:ℚ)], ![(108955331/500000000:ℚ), (48567537/125000000:ℚ), (196774521/500000000:ℚ)], ![(3537009/20000000:ℚ), (415305303/1000000000:ℚ), (407844247/1000000000:ℚ)], ![(54446403/250000000:ℚ), (73843917/200000000:ℚ), (412994803/1000000000:ℚ)], ![(38697819/200000000:ℚ), (49289537/125000000:ℚ), (412194609/1000000000:ℚ)], ![(19636093/100000000:ℚ), (75214553/200000000:ℚ), (85513261/200000000:ℚ)], ![(88675259/500000000:ℚ), (20482277/50000000:ℚ), (206501971/500000000:ℚ)], ![(118549897/1000000000:ℚ), (443621807/1000000000:ℚ), (54728537/125000000:ℚ)], ![(119125469/1000000000:ℚ), (440450597/1000000000:ℚ), (220211967/500000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 9,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip1010Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip0001Chart1.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

