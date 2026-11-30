-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_budget_low_weight_interior_strip_ray95_group_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:04:00.181345+00:00
-- url     : https://prove2.me/submissions/85a425fb-6938-4851-b647-14ecb43f6185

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

namespace HlawkaSeamLowStrip11100Chart0

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)],![(185897277/1000000000:ℚ), (20453703/50000000:ℚ), (405028663/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)],![(185585407/1000000000:ℚ), (401624173/1000000000:ℚ), (20639521/50000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)],![(35675931/200000000:ℚ), (204122297/500000000:ℚ), (413375751/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (249/640:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(26782007/200000000:ℚ), (81506607/200000000:ℚ), (45855693/100000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)],![(121566099/1000000000:ℚ), (109951207/250000000:ℚ), (438629073/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)],![(6095813/50000000:ℚ), (209719753/500000000:ℚ), (229322117/500000000:ℚ)]⟩,
  ⟨![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)],![(22316037/125000000:ℚ), (408312751/1000000000:ℚ), (413158953/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)],![(85107043/500000000:ℚ), (207677881/500000000:ℚ), (51803769/125000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)],![(170184099/1000000000:ℚ), (198606813/500000000:ℚ), (17304091/40000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (1197/3200:ℚ), (339/3200:ℚ), (3/100:ℚ)],![(134200747/1000000000:ℚ), (397139053/1000000000:ℚ), (2343301/5000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)],![(21465637/200000000:ℚ), (111829717/250000000:ℚ), (445352947/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)],![(10738561/100000000:ℚ), (423072577/1000000000:ℚ), (469541813/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)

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

private def box_0 : RayRectangle := box_root.half false false

private def box_00 : RayRectangle := box_0.half true false

private def box_000 : RayRectangle := box_00.half true false

private def box_0000 : RayRectangle := box_000.half false false

private def pw0 := cornerPower qLo qHi (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw1 := cornerPower qLo qHi (11251265/16777216:ℚ) (5308595289695,5308595289721) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (22303167/16777216:ℚ) (15702734519069,15702734519120) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw2,pw1,pw1]⟩

private def pw3 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (479907/1048576:ℚ) (2897315871653,2897315871680) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (1092957/1048576:ℚ) (10679092239026,10679092239034) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (1004195/1048576:ℚ) (9337518136517,9337518136525) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw6,pw4]⟩

private def pw7 := cornerPower qLo qHi (16001961/33554432:ℚ) (3092523544629,3092523544656) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (34329687/33554432:ℚ) (10368662829163,10368662829168) (by decide +kernel)

private def pw9 := cornerPower qLo qHi (32779177/33554432:ℚ) (9636286515902,9636286515908) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw7,pw8,pw7,pw9]⟩

private def pw10 := cornerPower qLo qHi (9572649/33554432:ℚ) (1369754646167,1369754646188) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (23981783/33554432:ℚ) (5872243015700,5872243015724) (by decide +kernel)

private def pw12 := cornerPower qLo qHi (26349865/33554432:ℚ) (6817483781704,6817483781724) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw10,pw11,pw12,pw12]⟩

private def pw13 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap0Cap : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) pw14.cert.values.hi

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw15 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def pw17 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw18 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def shift_0000 : Fin 3 → ℚ := ![(3713093/4194304:ℚ), (3320427/8388608:ℚ), (1337745/4194304:ℚ)]

private def mixed_0000 : ℚ := (358097/2097152:ℚ)

private def form_0000 : CornerBilinear := cornerBilinearOf 0 shift_0000 mixed_0000

private theorem check_0000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0000) (cross:=mixed_0000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0000) (ps:=profiles) box_0000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw16,pw17,pw18] (by decide +kernel) (gx:=gap0Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_0001 : RayRectangle := box_000.half false true

private def pw19 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw20 := cornerPower qLo qHi (299455/1048576:ℚ) (1372003072116,1372003072138) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (749121/1048576:ℚ) (5868397040163,5868397040187) (by decide +kernel)

private def pw22 := cornerPower qLo qHi (1348031/1048576:ℚ) (14890845423492,14890845423534) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw20,pw21,pw20,pw22]⟩

private def pw23 := cornerPower qLo qHi (1816973/16777216:ℚ) (295068260647,295068260657) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6571635/16777216:ℚ) (2263844652232,2263844652257) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (10205581/16777216:ℚ) (4548150934701,4548150934728) (by decide +kernel)

private def pw26 := cornerPower qLo qHi (18594189/16777216:ℚ) (11770101752519,11770101752535) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw23,pw24,pw25,pw26]⟩

private def gap1Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (16/13:ℚ) (10900004648503,10900004648531) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/21:ℚ) (8932733077260,8932733077289) (by decide +kernel)

private def shift_0001 : Fin 3 → ℚ := ![(3615637/4194304:ℚ), (2930603/8388608:ℚ), (1219997/4194304:ℚ)]

private def mixed_0001 : ℚ := (240349/2097152:ℚ)

private def form_0001 : CornerBilinear := cornerBilinearOf 0 shift_0001 mixed_0001

private theorem check_0001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0001) (cross:=mixed_0001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0001) (ps:=profiles) box_0001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt2 pt3 pt4 pt5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw14,pw27,pw28,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private theorem check_000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_000 :=
  adaptiveCornerCheck_split box_000 false check_0000 check_0001

private def box_001 : RayRectangle := box_00.half true true

private def box_0010 : RayRectangle := box_001.half false false

private def box_00100 : RayRectangle := box_0010.half true false

private def pw30 := cornerPower qLo qHi (10884529/33554432:ℚ) (1678989721242,1678989721265) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (31058511/33554432:ℚ) (8846958312397,8846958312407) (by decide +kernel)

private def pw32 := cornerPower qLo qHi (36050353/33554432:ℚ) (11204354600796,11204354600807) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw30,pw31,pw32,pw30]⟩

private def pw33 := cornerPower qLo qHi (1517197/8388608:ℚ) (665167295023,665167295039) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (4774259/8388608:ℚ) (4092857822421,4092857822449) (by decide +kernel)

private def pw35 := cornerPower qLo qHi (7808653/8388608:ℚ) (8926595006155,8926595006165) (by decide +kernel)

private def pw36 := cornerPower qLo qHi (5711501/8388608:ℚ) (5437595854259,5437595854284) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw33,pw34,pw35,pw36]⟩

private def pw37 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap2Cap : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) pw38.cert.values.hi

private theorem gap2 : MomentBlendGap criticalQ ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/15:ℚ) (13695304979411,13695304979524) (by decide +kernel)

private def pw40 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw41 := cornerPower (2-qHi) (2-qLo) (32/35:ℚ) (9634907358756,9634907358768) (by decide +kernel)

private def shift_00100 : Fin 3 → ℚ := ![(3873759/4194304:ℚ), (4541501/8388608:ℚ), (1659077/4194304:ℚ)]

private def mixed_00100 : ℚ := (484317/1048576:ℚ)

private def form_00100 : CornerBilinear := cornerBilinearOf 0 shift_00100 mixed_00100

private theorem check_00100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00100) (cross:=mixed_00100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00100) (ps:=profiles) box_00100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt6 pt3 pt7 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw40,pw41,pw28] (by decide +kernel) (gx:=gap0Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_00101 : RayRectangle := box_0010.half true true

private def pw42 := cornerPower qLo qHi (874829/4194304:ℚ) (833792155073,833792155090) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (3319475/4194304:ℚ) (6902125683033,6902125683054) (by decide +kernel)

private def pw44 := cornerPower qLo qHi (5069133/4194304:ℚ) (13502085643622,13502085643652) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw42,pw43,pw44,pw42]⟩

private def pw45 := cornerPower qLo qHi (1247949/16777216:ℚ) (162679665587,162679665594) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (7140659/16777216:ℚ) (2582308188702,2582308188728) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (18025165/16777216:ℚ) (11204343270948,11204343270960) (by decide +kernel)

private def pw48 := cornerPower qLo qHi (9636557/16777216:ℚ) (4152830424519,4152830424546) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw45,pw46,pw47,pw48]⟩

private def gap3Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap3 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw49 := cornerPower (2-qHi) (2-qLo) (32/11:ℚ) (15576743454422,15576743454603) (by decide +kernel)

private def pw50 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def pw51 := cornerPower (2-qHi) (2-qLo) (32/39:ℚ) (9211751364371,9211751364394) (by decide +kernel)

private def shift_00101 : Fin 3 → ℚ := ![(3692595/4194304:ℚ), (1942937/4194304:ℚ), (934421/4194304:ℚ)]

private def mixed_00101 : ℚ := (313007/2097152:ℚ)

private def form_00101 : CornerBilinear := cornerBilinearOf 0 shift_00101 mixed_00101

private theorem check_00101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00101) (cross:=mixed_00101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00101) (ps:=profiles) box_00101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt7 pt9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw50,pw51,pw15] (by decide +kernel) (gx:=gap0Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_0010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0010 :=
  adaptiveCornerCheck_split box_0010 true check_00100 check_00101

private def box_0011 : RayRectangle := box_001.half false true

private def box_00110 : RayRectangle := box_0011.half true false

private def box_001100 : RayRectangle := box_00110.half false false

private def pw52 := cornerPower qLo qHi (3261941/16777216:ℚ) (745942337241,745942337257) (by decide +kernel)

private def pw53 := cornerPower qLo qHi (9320971/16777216:ℚ) (3939349111944,3939349111972) (by decide +kernel)

private def pw54 := cornerPower qLo qHi (11650549/16777216:ℚ) (5610272203636,5610272203661) (by decide +kernel)

private def pw55 := cornerPower qLo qHi (15844853/16777216:ℚ) (9133615308018,9133615308026) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw52,pw53,pw54,pw55]⟩

private def pw56 := cornerPower qLo qHi (1801469/16777216:ℚ) (291087644855,291087644865) (by decide +kernel)

private def pw57 := cornerPower qLo qHi (6587139/16777216:ℚ) (2272315666524,2272315666550) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (14384381/16777216:ℚ) (7835721426376,7835721426392) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw56,pw57,pw58,pw58]⟩

private def pw59 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def pw60 := cornerPower (2-qHi) (2-qLo) (32/23:ℚ) (11469000384071,11469000384114) (by decide +kernel)

private def shift_001100 : Fin 3 → ℚ := ![(15576277/16777216:ℚ), (2311371/4194304:ℚ), (1856277/4194304:ℚ)]

private def mixed_001100 : ℚ := (582917/1048576:ℚ)

private def form_001100 : CornerBilinear := cornerBilinearOf 0 shift_001100 mixed_001100

private theorem check_001100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001100) (cross:=mixed_001100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001100) (ps:=profiles) box_001100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt3 pt7 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw50,pw17] (by decide +kernel) (gx:=gap2Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_001101 : RayRectangle := box_00110.half false true

private def pw61 := cornerPower qLo qHi (1009289/33554432:ℚ) (38735406386,38735406390) (by decide +kernel)

private def pw62 := cornerPower qLo qHi (7379319/33554432:ℚ) (906811246694,906811246711) (by decide +kernel)

private def pw63 := cornerPower qLo qHi (26175113/33554432:ℚ) (6745961253776,6745961253797) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (34563721/33554432:ℚ) (10480920267446,10480920267452) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw61,pw62,pw63,pw64]⟩

private def pw65 := cornerPower (2-qHi) (2-qLo) (32/7:ℚ) (18790844812534,18790844812842) (by decide +kernel)

private def pw66 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw67 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw68 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def shift_001101 : Fin 3 → ℚ := ![(1895231/2097152:ℚ), (948471/2097152:ℚ), (1569647/4194304:ℚ)]

private def mixed_001101 : ℚ := (296287/1048576:ℚ)

private def form_001101 : CornerBilinear := cornerBilinearOf 0 shift_001101 mixed_001101

private theorem check_001101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001101) (cross:=mixed_001101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001101) (ps:=profiles) box_001101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt11 pt5 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw66,pw67,pw68] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_00110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00110 :=
  adaptiveCornerCheck_split box_00110 false check_001100 check_001101

private def box_00111 : RayRectangle := box_0011.half true true

private def box_001110 : RayRectangle := box_00111.half false false

private def box_0011100 : RayRectangle := box_001110.half true false

private def pw69 := cornerPower qLo qHi (4086679/33554432:ℚ) (355420926223,355420926234) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (16884841/33554432:ℚ) (3367288382823,3367288382850) (by decide +kernel)

private def pw71 := cornerPower qLo qHi (33446807/33554432:ℚ) (9949210437840,9949210437843) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (20863895/33554432:ℚ) (4709077637364,4709077637391) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw69,pw70,pw71,pw72]⟩

private def pw73 := cornerPower qLo qHi (2197157/33554432:ℚ) (132917035344,132917035351) (by decide +kernel)

private def pw74 := cornerPower qLo qHi (10385755/33554432:ℚ) (1558690422778,1558690422801) (by decide +kernel)

private def pw75 := cornerPower qLo qHi (31557285/33554432:ℚ) (9073196946927,9073196946936) (by decide +kernel)

private def pw76 := cornerPower qLo qHi (27362981/33554432:ℚ) (7237586159900,7237586159919) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw73,pw74,pw75,pw76]⟩

private def pw77 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def pw78 := cornerPower (2-qHi) (2-qLo) (8:ℚ) (23703703703678,23703703704207) (by decide +kernel)

private def gap4Cap : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) pw78.cert.values.hi

private theorem gap4 : MomentBlendGap criticalQ ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw79 := cornerPower (2-qHi) (2-qLo) (16/3:ℚ) (20032342368170,20032342368531) (by decide +kernel)

private def pw80 := cornerPower (2-qHi) (2-qLo) (32/19:ℚ) (12415464895829,12415464895901) (by decide +kernel)

private def shift_0011100 : Fin 3 → ℚ := ![(8127699/8388608:ℚ), (1440555/2097152:ℚ), (1267699/2097152:ℚ)]

private def mixed_0011100 : ℚ := (72041/65536:ℚ)

private def form_0011100 : CornerBilinear := cornerBilinearOf 0 shift_0011100 mixed_0011100

private theorem check_0011100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011100) (cross:=mixed_0011100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011100) (ps:=profiles) box_0011100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt7 pt13 pt11 pt14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw80,pw18,pw67] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_0011101 : RayRectangle := box_001110.half true true

private def pw81 := cornerPower qLo qHi (201389/16777216:ℚ) (9032077296,9032077300) (by decide +kernel)

private def pw82 := cornerPower qLo qHi (3992915/16777216:ℚ) (1027749079287,1027749079306) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (16978605/16777216:ℚ) (10190921310386,10190921310391) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (12784301/16777216:ℚ) (6499896127522,6499896127544) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw81,pw82,pw83,pw84]⟩

private def gap5Cap : ℚ := 4*(pw77.cert.values.hi)

private theorem gap5 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_uniform pw77 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw85 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def pw86 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def shift_0011101 : Fin 3 → ℚ := ![(7543437/8388608:ℚ), (32831/65536:ℚ), (99175/2097152:ℚ)]

private def mixed_0011101 : ℚ := (-101799/262144:ℚ)

private def form_0011101 : CornerBilinear := cornerBilinearOf 0 shift_0011101 mixed_0011101

private theorem check_0011101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011101) (cross:=mixed_0011101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011101) (ps:=profiles) box_0011101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt13 pt9 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw85,pw41,pw86] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001110 :=
  adaptiveCornerCheck_split box_001110 true check_0011100 check_0011101

private def box_001111 : RayRectangle := box_00111.half false true

private def box_0011110 : RayRectangle := box_001111.half true false

private def box_00111100 : RayRectangle := box_0011110.half false false

private def pw87 := cornerPower qLo qHi (140281/2097152:ℚ) (137484527143,137484527150) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (646151/2097152:ℚ) (1547444887496,1547444887519) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (1713145/2097152:ℚ) (7257441990341,7257441990360) (by decide +kernel)

private def pw90 := cornerPower qLo qHi (1975289/2097152:ℚ) (9094778825393,9094778825402) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw87,pw88,pw89,pw90]⟩

private def pw91 := cornerPower qLo qHi (1004669/33554432:ℚ) (38454752319,38454752323) (by decide +kernel)

private def pw92 := cornerPower qLo qHi (7383939/33554432:ℚ) (907711243756,907711243773) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (30364797/33554432:ℚ) (8535817165394,8535817165406) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw91,pw92,pw93,pw93]⟩

private def pw94 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_00111100 : Fin 3 → ℚ := ![(3878881/4194304:ℚ), (535309/1048576:ℚ), (1023279/2097152:ℚ)]

private def mixed_00111100 : ℚ := (82977/131072:ℚ)

private def form_00111100 : CornerBilinear := cornerBilinearOf 0 shift_00111100 mixed_00111100

private theorem check_00111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111100) (cross:=mixed_00111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111100) (ps:=profiles) box_00111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt11 pt14 pt16 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw94,pw17,pw17] (by decide +kernel) (gx:=gap4Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_00111101 : RayRectangle := box_0011110.half false true

private def pw95 := cornerPower qLo qHi (33757/16777216:ℚ) (532570084,532570087) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (2063395/16777216:ℚ) (360965883689,360965883700) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (14713821/16777216:ℚ) (8122055812971,8122055812985) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (16810973/16777216:ℚ) (10031909380499,10031909380503) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw95,pw96,pw97,pw98]⟩

private def pw99 := cornerPower (2-qHi) (2-qLo) (32/3:ℚ) (26709789824219,26709789824896) (by decide +kernel)

private def pw100 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_00111101 : Fin 3 → ℚ := ![(15902955/16777216:ℚ), (1458049/2097152:ℚ), (1155377/2097152:ℚ)]

private def mixed_00111101 : ℚ := (74513/65536:ℚ)

private def form_00111101 : CornerBilinear := cornerBilinearOf 0 shift_00111101 mixed_00111101

private theorem check_00111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111101) (cross:=mixed_00111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111101) (ps:=profiles) box_00111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt17 pt12 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw59,pw100,pw27] (by decide +kernel) (gx:=gap5Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private theorem check_0011110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011110 :=
  adaptiveCornerCheck_split box_0011110 false check_00111100 check_00111101

private def box_0011111 : RayRectangle := box_001111.half true true

private def box_00111110 : RayRectangle := box_0011111.half false false

private def pw101 := cornerPower qLo qHi (106797/33554432:ℚ) (1101656404,1101656407) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (4301101/33554432:ℚ) (385428307945,385428307956) (by decide +kernel)

private def pw103 := cornerPower qLo qHi (33447635/33554432:ℚ) (9949600816820,9949600816823) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (29253331/33554432:ℚ) (8045935491283,8045935491297) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw101,pw102,pw103,pw104]⟩

private def shift_00111110 : Fin 3 → ℚ := ![(4040211/4194304:ℚ), (1587577/2097152:ℚ), (1668599/2097152:ℚ)]

private def mixed_00111110 : ℚ := (682913/262144:ℚ)

private def form_00111110 : CornerBilinear := cornerBilinearOf 0 shift_00111110 mixed_00111110

private theorem check_00111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111110) (cross:=mixed_00111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111110) (ps:=profiles) box_00111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt15 pt17 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw59,pw27,pw100] (by decide +kernel) (gx:=gap4Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private def box_00111111 : RayRectangle := box_0011111.half false true

private def box_001111110 : RayRectangle := box_00111111.half true false

private def pw105 := cornerPower qLo qHi (457581/33554432:ℚ) (11056002333,11056002336) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (5833875/33554432:ℚ) (624822913789,624822913804) (by decide +kernel)

private def pw107 := cornerPower qLo qHi (31914861/33554432:ℚ) (9236683764104,9236683764112) (by decide +kernel)

private def pw108 := cornerPower qLo qHi (29817709/33554432:ℚ) (8293351368926,8293351368939) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw37,pw77,![pw105,pw106,pw107,pw108]⟩

private def pw109 := cornerPower qLo qHi (91029/16777216:ℚ) (2565688096,2565688099) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (1139605/16777216:ℚ) (140869963237,140869963244) (by decide +kernel)

private def pw111 := cornerPower qLo qHi (15637611/16777216:ℚ) (8944997080727,8944997080737) (by decide +kernel)

private def pw112 := cornerPower qLo qHi (16686187/16777216:ℚ) (9914140450454,9914140450457) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw19,pw77,![pw109,pw110,pw111,pw112]⟩

private def pw113 := cornerPower qLo qHi (1/32:ℚ) (41152263373,41152263377) (by decide +kernel)

private def pw114 := cornerPower (2-qHi) (2-qLo) (16:ℚ) (31604938271561,31604938272498) (by decide +kernel)

private def gap6Cap : ℚ := cornerBlendUpper qHi (-1/8:ℚ) (-1/16:ℚ) pw114.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((-1/8:ℚ):ℝ) ((-1/16:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw115 := cornerPower (2-qHi) (2-qLo) (32:ℚ) (42139917695400,42139917696960) (by decide +kernel)

private def shift_001111110 : Fin 3 → ℚ := ![(8172793/8388608:ℚ), (1755029/2097152:ℚ), (199751/262144:ℚ)]

private def mixed_001111110 : ℚ := (74379/32768:ℚ)

private def form_001111110 : CornerBilinear := cornerBilinearOf 0 shift_001111110 mixed_001111110

private theorem check_001111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111110) (cross:=mixed_001111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111110) (ps:=profiles) box_001111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt18 pt21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw38,pw17,pw27] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_001111111 : RayRectangle := box_00111111.half true true

private def box_0011111110 : RayRectangle := box_001111111.half false false

private def pw116 := cornerPower qLo qHi (16771/8388608:ℚ) (527203970,527203973) (by decide +kernel)

private def pw117 := cornerPower qLo qHi (1031805/8388608:ℚ) (361025498541,361025498552) (by decide +kernel)

private def pw118 := cornerPower qLo qHi (7881091/8388608:ℚ) (9058199402238,9058199402247) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw116,pw117,pw118,pw118]⟩

private def pw119 := cornerPower qLo qHi (378663/33554432:ℚ) (8190119764,8190119768) (by decide +kernel)

private def pw120 := cornerPower qLo qHi (2475815/33554432:ℚ) (160609859826,160609859834) (by decide +kernel)

private def pw121 := cornerPower qLo qHi (33175769/33554432:ℚ) (9821727692129,9821727692133) (by decide +kernel)

private def pw122 := cornerPower qLo qHi (31078617/33554432:ℚ) (8856037358759,8856037358769) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw77,pw19,![pw119,pw120,pw121,pw122]⟩

private def gap7Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap7 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((0:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111110 : Fin 3 → ℚ := ![(16126687/16777216:ℚ), (388355/524288:ℚ), (180365/262144:ℚ)]

private def mixed_0011111110 : ℚ := (118631/65536:ℚ)

private def form_0011111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111110 mixed_0011111110

private theorem check_0011111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111110) (cross:=mixed_0011111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111110) (ps:=profiles) box_0011111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt19 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw79,pw18,pw17] (by decide +kernel) (gx:=gap6Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_0011111111 : RayRectangle := box_001111111.half false true

private def box_00111111110 : RayRectangle := box_0011111111.half true false

private def pw123 := cornerPower qLo qHi (15113/33554432:ℚ) (49668693,49668696) (by decide +kernel)

private def pw124 := cornerPower qLo qHi (3160841/33554432:ℚ) (236544085992,236544086001) (by decide +kernel)

private def pw125 := cornerPower qLo qHi (32490743/33554432:ℚ) (9502239676034,9502239676041) (by decide +kernel)

private def pw126 := cornerPower qLo qHi (31442167/33554432:ℚ) (9020793593010,9020793593020) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw77,pw113,![pw123,pw124,pw125,pw126]⟩

private def pw127 := cornerPower qLo qHi (142525/8388608:ℚ) (15665172730,15665172734) (by decide +kernel)

private def pw128 := cornerPower qLo qHi (404669/8388608:ℚ) (81894413706,81894413712) (by decide +kernel)

private def pw129 := cornerPower qLo qHi (7983939/8388608:ℚ) (9246270430893,9246270430901) (by decide +kernel)

private def pw130 := cornerPower qLo qHi (8246083/8388608:ℚ) (9732051412235,9732051412240) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw19,pw113,![pw127,pw128,pw129,pw130]⟩

private def pw131 := cornerPower qLo qHi (1/64:ℚ) (13717421123,13717421127) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (-1/16:ℚ) (-1/32:ℚ) pw115.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((-1/16:ℚ):ℝ) ((-1/32:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111110 : Fin 3 → ℚ := ![(7909537/8388608:ℚ), (5867/32768:ℚ), (68123/262144:ℚ)]

private def mixed_00111111110 : ℚ := (-305845/32768:ℚ)

private def form_00111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111110 mixed_00111111110

private theorem check_00111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111110) (cross:=mixed_00111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111110) (ps:=profiles) box_00111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt24 pt21 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw78,pw17,pw18] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_00111111111 : RayRectangle := box_0011111111.half true true

private def box_001111111110 : RayRectangle := box_00111111111.half false false

private def pw132 := cornerPower qLo qHi (182197/33554432:ℚ) (2568793548,2568793551) (by decide +kernel)

private def pw133 := cornerPower qLo qHi (2279349/33554432:ℚ) (140883580054,140883580061) (by decide +kernel)

private def pw134 := cornerPower qLo qHi (32323659/33554432:ℚ) (9424906469571,9424906469578) (by decide +kernel)

private def pt26 : CornerPoint qLo qHi := ⟨pw113,pw113,![pw132,pw133,pw134,pw134]⟩

private def pw135 := cornerPower qLo qHi (646683/33554432:ℚ) (19129194130,19129194134) (by decide +kernel)

private def pw136 := cornerPower qLo qHi (1695259/33554432:ℚ) (88119940080,88119940086) (by decide +kernel)

private def pw137 := cornerPower qLo qHi (32907749/33554432:ℚ) (9696262133096,9696262133101) (by decide +kernel)

private def pw138 := cornerPower qLo qHi (31859173/33554432:ℚ) (9211151932089,9211151932097) (by decide +kernel)

private def pt27 : CornerPoint qLo qHi := ⟨pw113,pw19,![pw135,pw136,pw137,pw138]⟩

private def gap9Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap9 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((0:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_001111111110 : Fin 3 → ℚ := ![(15862513/16777216:ℚ), (64067/131072:ℚ), (-20567/262144:ℚ)]

private def mixed_001111111110 : ℚ := (-12617/2048:ℚ)

private def form_001111111110 : CornerBilinear := cornerBilinearOf 0 shift_001111111110 mixed_001111111110

private theorem check_001111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_001111111110) (cross:=mixed_001111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_001111111110) (ps:=profiles) box_001111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt24 pt23 pt26 pt27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw78,pw18,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private def box_001111111111 : RayRectangle := box_00111111111.half false true

private def box_0011111111110 : RayRectangle := box_001111111111.half true false

private def pw139 := cornerPower qLo qHi (319865/33554432:ℚ) (6268078885,6268078888) (by decide +kernel)

private def pw140 := cornerPower qLo qHi (1892729/33554432:ℚ) (104934528951,104934528957) (by decide +kernel)

private def pw141 := cornerPower qLo qHi (32710279/33554432:ℚ) (9604203874399,9604203874404) (by decide +kernel)

private def pw142 := cornerPower qLo qHi (32185991/33554432:ℚ) (9361363592701,9361363592708) (by decide +kernel)

private def pt28 : CornerPoint qLo qHi := ⟨pw113,pw131,![pw139,pw140,pw141,pw142]⟩

private def pw143 := cornerPower qLo qHi (781889/33554432:ℚ) (25845362749,25845362753) (by decide +kernel)

private def pw144 := cornerPower qLo qHi (1306177/33554432:ℚ) (58291134416,58291134421) (by decide +kernel)

private def pw145 := cornerPower qLo qHi (32248255/33554432:ℚ) (9390082891261,9390082891268) (by decide +kernel)

private def pw146 := cornerPower qLo qHi (32772543/33554432:ℚ) (9633195648255,9633195648260) (by decide +kernel)

private def pt29 : CornerPoint qLo qHi := ⟨pw19,pw131,![pw143,pw144,pw145,pw146]⟩

private def pw147 := cornerPower qLo qHi (1/128:ℚ) (4572473707,4572473710) (by decide +kernel)

private def pw148 := cornerPower (2-qHi) (2-qLo) (64:ℚ) (56186556927182,56186556929676) (by decide +kernel)

private def gap10Cap : ℚ := cornerBlendUpper qHi (-1/32:ℚ) (-1/64:ℚ) pw148.cert.values.hi

private theorem gap10 : MomentBlendGap criticalQ ((-1/32:ℚ):ℝ) ((-1/64:ℚ):ℝ) (gap10Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0011111111110 : Fin 3 → ℚ := ![(7891769/8388608:ℚ), (-11857/524288:ℚ), (50355/262144:ℚ)]

private def mixed_0011111111110 : ℚ := (-74121/8192:ℚ)

private def form_0011111111110 : CornerBilinear := cornerBilinearOf 0 shift_0011111111110 mixed_0011111111110

private theorem check_0011111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0011111111110) (cross:=mixed_0011111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0011111111110) (ps:=profiles) box_0011111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt26 pt28 pt25 pt29 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw99,pw18,pw18] (by decide +kernel) (gx:=gap9Cap) (gy:=gap10Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) hp (by decide +kernel) hx hy)

private def box_0011111111111 : RayRectangle := box_001111111111.half true true

private def box_00111111111110 : RayRectangle := box_0011111111111.half false false

private def pw149 := cornerPower qLo qHi (557123/33554432:ℚ) (15103779526,15103779529) (by decide +kernel)

private def pw150 := cornerPower qLo qHi (1605699/33554432:ℚ) (80856247313,80856247318) (by decide +kernel)

private def pw151 := cornerPower qLo qHi (32473021/33554432:ℚ) (9494026166490,9494026166496) (by decide +kernel)

private def pt30 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw149,pw150,pw151,pw151]⟩

private def pw152 := cornerPower qLo qHi (169297/8388608:ℚ) (20578994525,20578994529) (by decide +kernel)

private def pw153 := cornerPower qLo qHi (300369/8388608:ℚ) (51060972326,51060972330) (by decide +kernel)

private def pw154 := cornerPower qLo qHi (8219311/8388608:ℚ) (9682019889384,9682019889389) (by decide +kernel)

private def pw155 := cornerPower qLo qHi (8088239/8388608:ℚ) (9438449435147,9438449435153) (by decide +kernel)

private def pt31 : CornerPoint qLo qHi := ⟨pw131,pw19,![pw152,pw153,pw154,pw155]⟩

private def gap11Cap : ℚ := 4*(pw147.cert.values.hi)

private theorem gap11 : MomentBlendGap criticalQ ((-1/64:ℚ):ℝ) ((0:ℚ):ℝ) (gap11Cap:ℝ) :=
  momentBlendGap_rational_uniform pw147 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_00111111111110 : Fin 3 → ℚ := ![(16069523/16777216:ℚ), (231639/262144:ℚ), (10901/8192:ℚ)]

private def mixed_00111111111110 : ℚ := (206753/4096:ℚ)

private def form_00111111111110 : CornerBilinear := cornerBilinearOf 0 shift_00111111111110 mixed_00111111111110

private theorem check_00111111111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111110) (cross:=mixed_00111111111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111110) (ps:=profiles) box_00111111111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt28 pt27 pt30 pt31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw114,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private def box_00111111111111 : RayRectangle := box_0011111111111.half false true

private def pw156 := cornerPower qLo qHi (250793/8388608:ℚ) (38363974769,38363974773) (by decide +kernel)

private def pw157 := cornerPower qLo qHi (8137815/8388608:ℚ) (9530306882311,9530306882317) (by decide +kernel)

private def pt32 : CornerPoint qLo qHi := ⟨pw19,pw19,![pw156,pw156,pw157,pw157]⟩

private def shift_00111111111111 : Fin 3 → ℚ := ![(3943511/4194304:ℚ), (-1995/8192:ℚ), (40861/262144:ℚ)]

private def mixed_00111111111111 : ℚ := (-50609/2048:ℚ)

private def form_00111111111111 : CornerBilinear := cornerBilinearOf 0 shift_00111111111111 mixed_00111111111111

private theorem check_00111111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_00111111111111) (cross:=mixed_00111111111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_00111111111111) (ps:=profiles) box_00111111111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt30 pt31 pt29 pt32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw114,pw18,pw18] (by decide +kernel) (gx:=gap11Cap) (gy:=gap11Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) hp (by decide +kernel) hx hy)

private theorem check_0011111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111111 :=
  adaptiveCornerCheck_split box_0011111111111 false check_00111111111110 check_00111111111111

private theorem check_001111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111111 :=
  adaptiveCornerCheck_split box_001111111111 true check_0011111111110 check_0011111111111

private theorem check_00111111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111111 :=
  adaptiveCornerCheck_split box_00111111111 false check_001111111110 check_001111111111

private theorem check_0011111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111111 :=
  adaptiveCornerCheck_split box_0011111111 true check_00111111110 check_00111111111

private theorem check_001111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111111 :=
  adaptiveCornerCheck_split box_001111111 false check_0011111110 check_0011111111

private theorem check_00111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111111 :=
  adaptiveCornerCheck_split box_00111111 true check_001111110 check_001111111

private theorem check_0011111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011111 :=
  adaptiveCornerCheck_split box_0011111 false check_00111110 check_00111111

private theorem check_001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001111 :=
  adaptiveCornerCheck_split box_001111 true check_0011110 check_0011111

private theorem check_00111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00111 :=
  adaptiveCornerCheck_split box_00111 false check_001110 check_001111

private theorem check_0011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0011 :=
  adaptiveCornerCheck_split box_0011 true check_00110 check_00111

private theorem check_001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_001 :=
  adaptiveCornerCheck_split box_001 false check_0010 check_0011

private theorem check_00 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_00 :=
  adaptiveCornerCheck_split box_00 true check_000 check_001

private def box_01 : RayRectangle := box_0.half true true

private def box_010 : RayRectangle := box_01.half true false

private def box_0100 : RayRectangle := box_010.half false false

private def pw158 := cornerPower qLo qHi (1857099/33554432:ℚ) (101820944011,101820944018) (by decide +kernel)

private def pw159 := cornerPower qLo qHi (14920117/33554432:ℚ) (2767761113899,2767761113926) (by decide +kernel)

private def pw160 := cornerPower qLo qHi (52188747/33554432:ℚ) (20139030859823,20139030859921) (by decide +kernel)

private def pt33 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw158,pw159,pw160,pw158]⟩

private def pw161 := cornerPower qLo qHi (1689999/33554432:ℚ) (87686979458,87686979464) (by decide +kernel)

private def pw162 := cornerPower qLo qHi (48641649/33554432:ℚ) (18013102224040,18013102224115) (by decide +kernel)

private def pw163 := cornerPower qLo qHi (15087217/33554432:ℚ) (2817052373341,2817052373368) (by decide +kernel)

private def pt34 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw161,pw161,pw162,pw163]⟩

private def gap12Cap : ℚ := 4*(pw13.cert.values.hi)

private theorem gap12 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap12Cap:ℝ) :=
  momentBlendGap_rational_uniform pw13 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw164 := cornerPower (2-qHi) (2-qLo) (16/25:ℚ) (8309165726911,8309165726954) (by decide +kernel)

private def shift_0100 : Fin 3 → ℚ := ![(3692595/4194304:ℚ), (1942937/4194304:ℚ), (5158347/8388608:ℚ)]

private def mixed_0100 : ℚ := (238909/1048576:ℚ)

private def form_0100 : CornerBilinear := cornerBilinearOf 0 shift_0100 mixed_0100

private theorem check_0100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0100) (cross:=mixed_0100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0100) (ps:=profiles) box_0100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt8 pt33 pt9 pt34 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw28,pw164,pw80] (by decide +kernel) (gx:=gap0Cap) (gy:=gap12Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) hp (by decide +kernel) hx hy)

private def box_0101 : RayRectangle := box_010.half false true

private def box_01010 : RayRectangle := box_0101.half true false

private def box_010100 : RayRectangle := box_01010.half false false

private def pw165 := cornerPower qLo qHi (5625/1048576:ℚ) (2519872015,2519872018) (by decide +kernel)

private def pw166 := cornerPower qLo qHi (256519/1048576:ℚ) (1073560528861,1073560528880) (by decide +kernel)

private def pw167 := cornerPower qLo qHi (1316345/1048576:ℚ) (14339910896501,14339910896539) (by decide +kernel)

private def pw168 := cornerPower qLo qHi (529913/1048576:ℚ) (3390193615717,3390193615744) (by decide +kernel)

private def pt35 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw165,pw166,pw167,pw168]⟩

private def pw169 := cornerPower qLo qHi (770509/16777216:ℚ) (75755089653,75755089659) (by decide +kernel)

private def pw170 := cornerPower qLo qHi (20201011/16777216:ℚ) (13422465987322,13422465987352) (by decide +kernel)

private def pw171 := cornerPower qLo qHi (11812403/16777216:ℚ) (5734305329049,5734305329074) (by decide +kernel)

private def pt36 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw169,pw169,pw170,pw171]⟩

private def gap13Cap : ℚ := 4*(pw37.cert.values.hi)

private theorem gap13 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap13Cap:ℝ) :=
  momentBlendGap_rational_uniform pw37 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw172 := cornerPower (2-qHi) (2-qLo) (16/7:ℚ) (14093133609405,14093133609532) (by decide +kernel)

private def pw173 := cornerPower (2-qHi) (2-qLo) (32/41:ℚ) (9022521056363,9022521056390) (by decide +kernel)

private def pw174 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def shift_010100 : Fin 3 → ℚ := ![(7543437/8388608:ℚ), (32831/65536:ℚ), (1311305/2097152:ℚ)]

private def mixed_010100 : ℚ := (186051/524288:ℚ)

private def form_010100 : CornerBilinear := cornerBilinearOf 0 shift_010100 mixed_010100

private theorem check_010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010100) (cross:=mixed_010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010100) (ps:=profiles) box_010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt35 pt15 pt36 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw172,pw173,pw174] (by decide +kernel) (gx:=gap2Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_010101 : RayRectangle := box_01010.half false true

private def box_0101010 : RayRectangle := box_010101.half true false

private def box_01010100 : RayRectangle := box_0101010.half false false

private def pw175 := cornerPower qLo qHi (9877/2097152:ℚ) (2050144938,2050144941) (by decide +kernel)

private def pw176 := cornerPower qLo qHi (272021/2097152:ℚ) (392730574830,392730574841) (by decide +kernel)

private def pw177 := cornerPower qLo qHi (2349419/2097152:ℚ) (11972562142856,11972562142873) (by decide +kernel)

private def pw178 := cornerPower qLo qHi (1562987/2097152:ℚ) (6275388779673,6275388779696) (by decide +kernel)

private def pt37 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw175,pw176,pw177,pw178]⟩

private def pw179 := cornerPower qLo qHi (1455495/33554432:ℚ) (69200544447,69200544452) (by decide +kernel)

private def pw180 := cornerPower qLo qHi (36293241/33554432:ℚ) (11324237310428,11324237310440) (by decide +kernel)

private def pw181 := cornerPower qLo qHi (27904633/33554432:ℚ) (7465972465434,7465972465452) (by decide +kernel)

private def pt38 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw179,pw179,pw180,pw181]⟩

private def gap14Cap : ℚ := 4*(pw77.cert.values.hi)

private theorem gap14 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap14Cap:ℝ) :=
  momentBlendGap_rational_uniform pw77 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010100 : Fin 3 → ℚ := ![(4040211/4194304:ℚ), (1587577/2097152:ℚ), (-19717/1048576:ℚ)]

private def mixed_01010100 : ℚ := (-49243/16384:ℚ)

private def form_01010100 : CornerBilinear := cornerBilinearOf 0 shift_01010100 mixed_01010100

private theorem check_01010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010100) (cross:=mixed_01010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010100) (ps:=profiles) box_01010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt15 pt37 pt19 pt38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw38,pw68,pw67] (by decide +kernel) (gx:=gap4Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_01010101 : RayRectangle := box_0101010.half false true

private def box_010101010 : RayRectangle := box_01010101.half true false

private def box_0101010100 : RayRectangle := box_010101010.half false false

private def pw182 := cornerPower qLo qHi (629563/33554432:ℚ) (18332778793,18332778797) (by decide +kernel)

private def pw183 := cornerPower qLo qHi (2726715/33554432:ℚ) (187161406217,187161406225) (by decide +kernel)

private def pw184 := cornerPower qLo qHi (35022021/33554432:ℚ) (10702039095632,10702039095640) (by decide +kernel)

private def pw185 := cornerPower qLo qHi (28730565/33554432:ℚ) (7819238385139,7819238385155) (by decide +kernel)

private def pt39 : CornerPoint qLo qHi := ⟨pw37,pw77,![pw182,pw183,pw184,pw185]⟩

private def pw186 := cornerPower qLo qHi (1410277/33554432:ℚ) (65824193723,65824193729) (by decide +kernel)

private def pw187 := cornerPower qLo qHi (34241307/33554432:ℚ) (10326386366387,10326386366392) (by decide +kernel)

private def pw188 := cornerPower qLo qHi (30047003/33554432:ℚ) (8394658993897,8394658993910) (by decide +kernel)

private def pt40 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw186,pw186,pw187,pw188]⟩

private def gap15Cap : ℚ := 4*(pw113.cert.values.hi)

private theorem gap15 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap15Cap:ℝ) :=
  momentBlendGap_rational_uniform pw113 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw189 := cornerPower (2-qHi) (2-qLo) (32/5:ℚ) (21607022310692,21607022311122) (by decide +kernel)

private def shift_0101010100 : Fin 3 → ℚ := ![(16126687/16777216:ℚ), (388355/524288:ℚ), (-245943/524288:ℚ)]

private def mixed_0101010100 : ℚ := (-31803/4096:ℚ)

private def form_0101010100 : CornerBilinear := cornerBilinearOf 0 shift_0101010100 mixed_0101010100

private theorem check_0101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010100) (cross:=mixed_0101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010100) (ps:=profiles) box_0101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt19 pt39 pt23 pt40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw189,pw40,pw50] (by decide +kernel) (gx:=gap6Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private def box_0101010101 : RayRectangle := box_010101010.half false true

private def box_01010101010 : RayRectangle := box_0101010101.half true false

private def box_010101010100 : RayRectangle := box_01010101010.half false false

private def pw190 := cornerPower qLo qHi (962157/33554432:ℚ) (35907823811,35907823815) (by decide +kernel)

private def pw191 := cornerPower qLo qHi (2010733/33554432:ℚ) (115491226528,115491226535) (by decide +kernel)

private def pw192 := cornerPower qLo qHi (33640851/33554432:ℚ) (10040851239937,10040851239940) (by decide +kernel)

private def pw193 := cornerPower qLo qHi (30495123/33554432:ℚ) (8593956398479,8593956398491) (by decide +kernel)

private def pt41 : CornerPoint qLo qHi := ⟨pw77,pw113,![pw190,pw191,pw192,pw193]⟩

private def pw194 := cornerPower qLo qHi (1342667/33554432:ℚ) (60893174702,60893174707) (by decide +kernel)

private def pw195 := cornerPower qLo qHi (33260341/33554432:ℚ) (9861440999486,9861440999490) (by decide +kernel)

private def pw196 := cornerPower qLo qHi (31163189/33554432:ℚ) (8894264228727,8894264228737) (by decide +kernel)

private def pt42 : CornerPoint qLo qHi := ⟨pw113,pw113,![pw194,pw194,pw195,pw196]⟩

private def gap16Cap : ℚ := 4*(pw131.cert.values.hi)

private theorem gap16 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap16Cap:ℝ) :=
  momentBlendGap_rational_uniform pw131 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010100 : Fin 3 → ℚ := ![(15862513/16777216:ℚ), (64067/131072:ℚ), (-142093/262144:ℚ)]

private def mixed_010101010100 : ℚ := (-56245/8192:ℚ)

private def form_010101010100 : CornerBilinear := cornerBilinearOf 0 shift_010101010100 mixed_010101010100

private theorem check_010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010100) (cross:=mixed_010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010100) (ps:=profiles) box_010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt23 pt41 pt27 pt42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw99,pw27,pw17] (by decide +kernel) (gx:=gap8Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private def box_010101010101 : RayRectangle := box_01010101010.half false true

private def box_0101010101010 : RayRectangle := box_010101010101.half true false

private def box_01010101010100 : RayRectangle := box_0101010101010.half false false

private def pw197 := cornerPower qLo qHi (115757/4194304:ℚ) (33795970980,33795970984) (by decide +kernel)

private def pw198 := cornerPower qLo qHi (181293/4194304:ℚ) (68812787715,68812787720) (by decide +kernel)

private def pw199 := cornerPower qLo qHi (4144083/4194304:ℚ) (9810888338794,9810888338798) (by decide +kernel)

private def pw200 := cornerPower qLo qHi (3947475/4194304:ℚ) (9083459189044,9083459189053) (by decide +kernel)

private def pt43 : CornerPoint qLo qHi := ⟨pw113,pw131,![pw197,pw198,pw199,pw200]⟩

private def pw201 := cornerPower qLo qHi (560547/16777216:ℚ) (45753507136,45753507141) (by decide +kernel)

private def pw202 := cornerPower qLo qHi (16478813/16777216:ℚ) (9719565460011,9719565460016) (by decide +kernel)

private def pw203 := cornerPower qLo qHi (15954525/16777216:ℚ) (9234018318307,9234018318315) (by decide +kernel)

private def pt44 : CornerPoint qLo qHi := ⟨pw131,pw131,![pw201,pw201,pw202,pw203]⟩

private def gap17Cap : ℚ := 4*(pw147.cert.values.hi)

private theorem gap17 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap17Cap:ℝ) :=
  momentBlendGap_rational_uniform pw147 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010100 : Fin 3 → ℚ := ![(16069523/16777216:ℚ), (231639/262144:ℚ), (-346295/262144:ℚ)]

private def mixed_01010101010100 : ℚ := (-164533/4096:ℚ)

private def form_01010101010100 : CornerBilinear := cornerBilinearOf 0 shift_01010101010100 mixed_01010101010100

private theorem check_01010101010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010100) (cross:=mixed_01010101010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010100) (ps:=profiles) box_01010101010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt27 pt43 pt31 pt44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_01010101010101 : RayRectangle := box_0101010101010.half false true

private def box_010101010101010 : RayRectangle := box_01010101010101.half true false

private def pw204 := cornerPower qLo qHi (219093/8388608:ℚ) (30967564267,30967564271) (by decide +kernel)

private def pw205 := cornerPower qLo qHi (284629/8388608:ℚ) (46885554631,46885554636) (by decide +kernel)

private def pw206 := cornerPower qLo qHi (8235051/8388608:ℚ) (9711423278644,9711423278649) (by decide +kernel)

private def pw207 := cornerPower qLo qHi (8038443/8388608:ℚ) (9346515314814,9346515314821) (by decide +kernel)

private def pt45 : CornerPoint qLo qHi := ⟨pw131,pw147,![pw204,pw205,pw206,pw207]⟩

private def pw208 := cornerPower qLo qHi (1019675/33554432:ℚ) (39369076454,39369076459) (by decide +kernel)

private def pw209 := cornerPower qLo qHi (757531/33554432:ℚ) (24580901608,24580901612) (by decide +kernel)

private def pw210 := cornerPower qLo qHi (32796901/33554432:ℚ) (9644546154857,9644546154862) (by decide +kernel)

private def pw211 := cornerPower qLo qHi (32534757/33554432:ℚ) (9522649919027,9522649919033) (by decide +kernel)

private def pt46 : CornerPoint qLo qHi := ⟨pw19,pw147,![pw208,pw209,pw210,pw211]⟩

private def pw212 := cornerPower qLo qHi (1/256:ℚ) (1524157901,1524157904) (by decide +kernel)

private def gap18Cap : ℚ := 4*(pw212.cert.values.hi)

private theorem gap18 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/128:ℚ):ℝ) (gap18Cap:ℝ) :=
  momentBlendGap_rational_uniform pw212 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101010 : Fin 3 → ℚ := ![(3943511/4194304:ℚ), (-1995/8192:ℚ), (114569/131072:ℚ)]

private def mixed_010101010101010 : ℚ := (182681/2048:ℚ)

private def form_010101010101010 : CornerBilinear := cornerBilinearOf 0 shift_010101010101010 mixed_010101010101010

private theorem check_010101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101010) (cross:=mixed_010101010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101010) (ps:=profiles) box_010101010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt31 pt45 pt32 pt46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw115,pw114,pw18,pw18] (by decide +kernel) (gx:=gap11Cap) (gy:=gap18Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap18) hp (by decide +kernel) hx hy)

private def box_010101010101011 : RayRectangle := box_01010101010101.half true true

private def pw213 := cornerPower qLo qHi (575743/16777216:ℚ) (47734933137,47734933142) (by decide +kernel)

private def pw214 := cornerPower qLo qHi (313599/16777216:ℚ) (18223744890,18223744894) (by decide +kernel)

private def pw215 := cornerPower qLo qHi (16463617/16777216:ℚ) (9705363377401,9705363377406) (by decide +kernel)

private def pw216 := cornerPower qLo qHi (16201473/16777216:ℚ) (9461574608517,9461574608523) (by decide +kernel)

private def pt47 : CornerPoint qLo qHi := ⟨pw19,pw131,![pw213,pw214,pw215,pw216]⟩

private def pw217 := cornerPower (2-qHi) (2-qLo) (128:ℚ) (74915409236218,74915409240096) (by decide +kernel)

private def gap19Cap : ℚ := cornerBlendUpper qHi (1/128:ℚ) (1/64:ℚ) pw217.cert.values.hi

private theorem gap19 : MomentBlendGap criticalQ ((1/128:ℚ):ℝ) ((1/64:ℚ):ℝ) (gap19Cap:ℝ) :=
  momentBlendGap_rational_separated pw217 (B:=(1/128:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010101011 : Fin 3 → ℚ := ![(1986169/2097152:ℚ), (2965/131072:ℚ), (-739/131072:ℚ)]

private def mixed_010101010101011 : ℚ := (112911/2048:ℚ)

private def form_010101010101011 : CornerBilinear := cornerBilinearOf 0 shift_010101010101011 mixed_010101010101011

private theorem check_010101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010101011) (cross:=mixed_010101010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010101011) (ps:=profiles) box_010101010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt45 pt44 pt46 pt47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw18,pw18] (by decide +kernel) (gx:=gap11Cap) (gy:=gap19Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap19) hp (by decide +kernel) hx hy)

private theorem check_01010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010101 :=
  adaptiveCornerCheck_split box_01010101010101 true check_010101010101010 check_010101010101011

private theorem check_0101010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101010 :=
  adaptiveCornerCheck_split box_0101010101010 false check_01010101010100 check_01010101010101

private def box_0101010101011 : RayRectangle := box_010101010101.half true true

private def box_01010101010110 : RayRectangle := box_0101010101011.half false false

private def pw218 := cornerPower qLo qHi (1408133/33554432:ℚ) (65665656333,65665656338) (by decide +kernel)

private def pw219 := cornerPower qLo qHi (883845/33554432:ℚ) (31387142606,31387142610) (by decide +kernel)

private def pw220 := cornerPower qLo qHi (33194875/33554432:ℚ) (9830694312779,9830694312783) (by decide +kernel)

private def pw221 := cornerPower qLo qHi (31622011/33554432:ℚ) (9102710319929,9102710319937) (by decide +kernel)

private def pt48 : CornerPoint qLo qHi := ⟨pw131,pw113,![pw218,pw219,pw220,pw221]⟩

private def gap20Cap : ℚ := cornerBlendUpper qHi (1/64:ℚ) (1/32:ℚ) pw148.cert.values.hi

private theorem gap20 : MomentBlendGap criticalQ ((1/64:ℚ):ℝ) ((1/32:ℚ):ℝ) (gap20Cap:ℝ) :=
  momentBlendGap_rational_separated pw148 (B:=(1/64:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_01010101010110 : Fin 3 → ℚ := ![(15618551/16777216:ℚ), (-31233/131072:ℚ), (104677/262144:ℚ)]

private def mixed_01010101010110 : ℚ := (32393/1024:ℚ)

private def form_01010101010110 : CornerBilinear := cornerBilinearOf 0 shift_01010101010110 mixed_01010101010110

private theorem check_01010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010110) (cross:=mixed_01010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010110) (ps:=profiles) box_01010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt43 pt42 pt44 pt48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw18,pw17] (by decide +kernel) (gx:=gap10Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap10) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private def box_01010101010111 : RayRectangle := box_0101010101011.half false true

private def pw222 := cornerPower qLo qHi (401453/8388608:ℚ) (80865266259,80865266265) (by decide +kernel)

private def pw223 := cornerPower qLo qHi (139309/8388608:ℚ) (15108635292,15108635295) (by decide +kernel)

private def pw224 := cornerPower qLo qHi (8249299/8388608:ℚ) (9738067875345,9738067875350) (by decide +kernel)

private def pw225 := cornerPower qLo qHi (7987155/8388608:ℚ) (9252174284402,9252174284410) (by decide +kernel)

private def pt49 : CornerPoint qLo qHi := ⟨pw19,pw113,![pw222,pw223,pw224,pw225]⟩

private def shift_01010101010111 : Fin 3 → ℚ := ![(2010007/2097152:ℚ), (399039/262144:ℚ), (-96091/131072:ℚ)]

private def mixed_01010101010111 : ℚ := (-167287/4096:ℚ)

private def form_01010101010111 : CornerBilinear := cornerBilinearOf 0 shift_01010101010111 mixed_01010101010111

private theorem check_01010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01010101010111) (cross:=mixed_01010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01010101010111) (ps:=profiles) box_01010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt44 pt48 pt47 pt49 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw18,pw17] (by decide +kernel) (gx:=gap11Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap11) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_0101010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101011 :=
  adaptiveCornerCheck_split box_0101010101011 false check_01010101010110 check_01010101010111

private theorem check_010101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010101 :=
  adaptiveCornerCheck_split box_010101010101 true check_0101010101010 check_0101010101011

private theorem check_01010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101010 :=
  adaptiveCornerCheck_split box_01010101010 false check_010101010100 check_010101010101

private def box_01010101011 : RayRectangle := box_0101010101.half true true

private def box_010101010110 : RayRectangle := box_01010101011.half false false

private def pw226 := cornerPower qLo qHi (956675/16777216:ℚ) (106752296390,106752296396) (by decide +kernel)

private def pw227 := cornerPower qLo qHi (432387/16777216:ℚ) (30320521111,30320521115) (by decide +kernel)

private def pw228 := cornerPower qLo qHi (16869117/16777216:ℚ) (10086958902047,10086958902051) (by decide +kernel)

private def pw229 := cornerPower qLo qHi (15296253/16777216:ℚ) (8637494567800,8637494567812) (by decide +kernel)

private def pt50 : CornerPoint qLo qHi := ⟨pw113,pw77,![pw226,pw227,pw228,pw229]⟩

private def gap21Cap : ℚ := cornerBlendUpper qHi (1/32:ℚ) (1/16:ℚ) pw115.cert.values.hi

private theorem gap21 : MomentBlendGap criticalQ ((1/32:ℚ):ℝ) ((1/16:ℚ):ℝ) (gap21Cap:ℝ) :=
  momentBlendGap_rational_separated pw115 (B:=(1/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_010101010110 : Fin 3 → ℚ := ![(15747285/16777216:ℚ), (266341/524288:ℚ), (-84479/262144:ℚ)]

private def mixed_010101010110 : ℚ := (-122563/16384:ℚ)

private def form_010101010110 : CornerBilinear := cornerBilinearOf 0 shift_010101010110 mixed_010101010110

private theorem check_010101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010110) (cross:=mixed_010101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010110) (ps:=profiles) box_010101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt41 pt40 pt42 pt50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw114,pw27,pw50] (by decide +kernel) (gx:=gap8Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_010101010111 : RayRectangle := box_01010101011.half false true

private def pw230 := cornerPower qLo qHi (1211405/16777216:ℚ) (155194171326,155194171333) (by decide +kernel)

private def pw231 := cornerPower qLo qHi (162829/16777216:ℚ) (6448954061,6448954064) (by decide +kernel)

private def pw232 := cornerPower qLo qHi (16614387/16777216:ℚ) (9846610854517,9846610854521) (by decide +kernel)

private def pw233 := cornerPower qLo qHi (15565811/16777216:ℚ) (8879988715547,8879988715557) (by decide +kernel)

private def pt51 : CornerPoint qLo qHi := ⟨pw19,pw77,![pw230,pw231,pw232,pw233]⟩

private def shift_010101010111 : Fin 3 → ℚ := ![(7994201/8388608:ℚ), (253729/262144:ℚ), (-146355/262144:ℚ)]

private def mixed_010101010111 : ℚ := (-246315/16384:ℚ)

private def form_010101010111 : CornerBilinear := cornerBilinearOf 0 shift_010101010111 mixed_010101010111

private theorem check_010101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_010101010111) (cross:=mixed_010101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_010101010111) (ps:=profiles) box_010101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt42 pt50 pt49 pt51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw114,pw27,pw17] (by decide +kernel) (gx:=gap9Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_01010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101011 :=
  adaptiveCornerCheck_split box_01010101011 false check_010101010110 check_010101010111

private theorem check_0101010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010101 :=
  adaptiveCornerCheck_split box_0101010101 true check_01010101010 check_01010101011

private theorem check_010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101010 :=
  adaptiveCornerCheck_split box_010101010 false check_0101010100 check_0101010101

private def box_010101011 : RayRectangle := box_01010101.half true true

private def box_0101010110 : RayRectangle := box_010101011.half false false

private def pw234 := cornerPower qLo qHi (2548383/33554432:ℚ) (168134931028,168134931036) (by decide +kernel)

private def pw235 := cornerPower qLo qHi (451231/33554432:ℚ) (10813814057,10813814061) (by decide +kernel)

private def pw236 := cornerPower qLo qHi (35200353/33554432:ℚ) (10788539764586,10788539764594) (by decide +kernel)

private def pw237 := cornerPower qLo qHi (28908897/33554432:ℚ) (7896303105599,7896303105615) (by decide +kernel)

private def pt52 : CornerPoint qLo qHi := ⟨pw77,pw37,![pw234,pw235,pw236,pw237]⟩

private def gap22Cap : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) pw114.cert.values.hi

private theorem gap22 : MomentBlendGap criticalQ ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (gap22Cap:ℝ) :=
  momentBlendGap_rational_separated pw114 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101010110 : Fin 3 → ℚ := ![(16036505/16777216:ℚ), (145009/262144:ℚ), (-50213/131072:ℚ)]

private def mixed_0101010110 : ℚ := (-156087/32768:ℚ)

private def form_0101010110 : CornerBilinear := cornerBilinearOf 0 shift_0101010110 mixed_0101010110

private theorem check_0101010110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010110) (cross:=mixed_0101010110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010110) (ps:=profiles) box_0101010110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt39 pt38 pt40 pt52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw99,pw41,pw100] (by decide +kernel) (gx:=gap6Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_0101010111 : RayRectangle := box_010101011.half false true

private def pw238 := cornerPower qLo qHi (130137/1048576:ℚ) (366191595727,366191595739) (by decide +kernel)

private def pw239 := cornerPower qLo qHi (935/1048576:ℚ) (146622257,146622260) (by decide +kernel)

private def pw240 := cornerPower qLo qHi (1049511/1048576:ℚ) (10014136565992,10014136565995) (by decide +kernel)

private def pw241 := cornerPower qLo qHi (918439/1048576:ℚ) (8105616422825,8105616422840) (by decide +kernel)

private def pt53 : CornerPoint qLo qHi := ⟨pw19,pw37,![pw238,pw239,pw240,pw241]⟩

private def shift_0101010111 : Fin 3 → ℚ := ![(4023995/4194304:ℚ), (639511/1048576:ℚ), (-346499/524288:ℚ)]

private def mixed_0101010111 : ℚ := (-150867/16384:ℚ)

private def form_0101010111 : CornerBilinear := cornerBilinearOf 0 shift_0101010111 mixed_0101010111

private theorem check_0101010111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101010111) (cross:=mixed_0101010111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101010111) (ps:=profiles) box_0101010111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt40 pt52 pt51 pt53 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw114,pw40,pw50] (by decide +kernel) (gx:=gap7Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101011 :=
  adaptiveCornerCheck_split box_010101011 false check_0101010110 check_0101010111

private theorem check_01010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010101 :=
  adaptiveCornerCheck_split box_01010101 true check_010101010 check_010101011

private theorem check_0101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101010 :=
  adaptiveCornerCheck_split box_0101010 false check_01010100 check_01010101

private def box_0101011 : RayRectangle := box_010101.half true true

private def pw242 := cornerPower qLo qHi (1779025/8388608:ℚ) (856081900411,856081900428) (by decide +kernel)

private def pw243 := cornerPower qLo qHi (318127/8388608:ℚ) (55927658586,55927658591) (by decide +kernel)

private def pw244 := cornerPower qLo qHi (8706735/8388608:ℚ) (10607708924748,10607708924756) (by decide +kernel)

private def pw245 := cornerPower qLo qHi (6609583/8388608:ℚ) (6853797612911,6853797612931) (by decide +kernel)

private def pt54 : CornerPoint qLo qHi := ⟨pw19,pw13,![pw242,pw243,pw244,pw245]⟩

private def gap23Cap : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) pw78.cert.values.hi

private theorem gap23 : MomentBlendGap criticalQ ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap23Cap:ℝ) :=
  momentBlendGap_rational_separated pw78 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_0101011 : Fin 3 → ℚ := ![(3891137/4194304:ℚ), (878341/2097152:ℚ), (-213641/524288:ℚ)]

private def mixed_0101011 : ℚ := (-784365/262144:ℚ)

private def form_0101011 : CornerBilinear := cornerBilinearOf 0 shift_0101011 mixed_0101011

private theorem check_0101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0101011) (cross:=mixed_0101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0101011) (ps:=profiles) box_0101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt37 pt36 pt53 pt54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw65,pw189,pw51,pw100] (by decide +kernel) (gx:=gap3Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010101 :=
  adaptiveCornerCheck_split box_010101 true check_0101010 check_0101011

private theorem check_01010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01010 :=
  adaptiveCornerCheck_split box_01010 false check_010100 check_010101

private def box_01011 : RayRectangle := box_0101.half true true

private def pw246 := cornerPower qLo qHi (12058441/33554432:ℚ) (1974920335546,1974920335570) (by decide +kernel)

private def pw247 := cornerPower qLo qHi (4718775/33554432:ℚ) (446413953637,446413953649) (by decide +kernel)

private def pw248 := cornerPower qLo qHi (38273207/33554432:ℚ) (12318919661501,12318919661522) (by decide +kernel)

private def pw249 := cornerPower qLo qHi (21495991/33554432:ℚ) (4937194839313,4937194839340) (by decide +kernel)

private def pt55 : CornerPoint qLo qHi := ⟨pw19,pw3,![pw246,pw247,pw248,pw249]⟩

private def gap24Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw38.cert.values.hi

private theorem gap24 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap24Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw250 := cornerPower (2-qHi) (2-qLo) (8/3:ℚ) (15024256776133,15024256776293) (by decide +kernel)

private def pw251 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def shift_01011 : Fin 3 → ℚ := ![(14603457/16777216:ℚ), (2082425/4194304:ℚ), (-748037/4194304:ℚ)]

private def mixed_01011 : ℚ := (-1536171/1048576:ℚ)

private def form_01011 : CornerBilinear := cornerBilinearOf 0 shift_01011 mixed_01011

private theorem check_01011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_01011) (cross:=mixed_01011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_01011) (ps:=profiles) box_01011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt35 pt34 pt54 pt55 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw38,pw251,pw28] (by decide +kernel) (gx:=gap1Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_0101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0101 :=
  adaptiveCornerCheck_split box_0101 true check_01010 check_01011

private theorem check_010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_010 :=
  adaptiveCornerCheck_split box_010 false check_0100 check_0101

private def box_011 : RayRectangle := box_01.half true true

private def pw252 := cornerPower qLo qHi (853127/16777216:ℚ) (89027498689,89027498694) (by decide +kernel)

private def pw253 := cornerPower qLo qHi (32701305/16777216:ℚ) (28800084002691,28800084002899) (by decide +kernel)

private def pt56 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw252,pw252,pw253,pw252]⟩

private def pw254 := cornerPower qLo qHi (21100019/33554432:ℚ) (4793826238914,4793826238941) (by decide +kernel)

private def pw255 := cornerPower qLo qHi (12454413/33554432:ℚ) (2078690995292,2078690995317) (by decide +kernel)

private def pw256 := cornerPower qLo qHi (46008845/33554432:ℚ) (16492435356711,16492435356769) (by decide +kernel)

private def pt57 : CornerPoint qLo qHi := ⟨pw19,pw0,![pw254,pw255,pw256,pw255]⟩

private def gap25Cap : ℚ := 4*(pw3.cert.values.hi)

private theorem gap25 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap25Cap:ℝ) :=
  momentBlendGap_rational_uniform pw3 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def gap26Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw14.cert.values.hi

private theorem gap26 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap26Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw257 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw258 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_011 : Fin 3 → ℚ := ![(13760353/16777216:ℚ), (8339901/16777216:ℚ), (-326485/4194304:ℚ)]

private def mixed_011 : ℚ := (-5478225/8388608:ℚ)

private def form_011 : CornerBilinear := cornerBilinearOf 0 shift_011 mixed_011

private theorem check_011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_011) (cross:=mixed_011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_011) (ps:=profiles) box_011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt33 pt56 pt55 pt57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw257,pw39,pw258,pw257] (by decide +kernel) (gx:=gap25Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private theorem check_01 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_01 :=
  adaptiveCornerCheck_split box_01 true check_010 check_011

private theorem check_0 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_split box_0 true check_00 check_01

private def box_1 : RayRectangle := box_root.half false true

private def box_10 : RayRectangle := box_1.half true false

private def box_100 : RayRectangle := box_10.half false false

private def box_1000 : RayRectangle := box_100.half true false

private def pw259 := cornerPower qLo qHi (1723653/33554432:ℚ) (90470661415,90470661421) (by decide +kernel)

private def pw260 := cornerPower qLo qHi (15053563/33554432:ℚ) (2807099283025,2807099283052) (by decide +kernel)

private def pw261 := cornerPower qLo qHi (52055301/33554432:ℚ) (20057473864658,20057473864755) (by decide +kernel)

private def pt58 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw259,pw260,pw259,pw261]⟩

private def pw262 := cornerPower qLo qHi (2196543/33554432:ℚ) (132858168410,132858168416) (by decide +kernel)

private def pw263 := cornerPower qLo qHi (14580673/33554432:ℚ) (2668624348695,2668624348722) (by decide +kernel)

private def pw264 := cornerPower qLo qHi (48135105/33554432:ℚ) (17716694400193,17716694400265) (by decide +kernel)

private def pt59 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw262,pw262,pw263,pw264]⟩

private def pw265 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def shift_1000 : Fin 3 → ℚ := ![(3615637/4194304:ℚ), (4586537/8388608:ℚ), (1219997/4194304:ℚ)]

private def mixed_1000 : ℚ := (1014209/2097152:ℚ)

private def form_1000 : CornerBilinear := cornerBilinearOf 0 shift_1000 mixed_1000

private theorem check_1000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1000) (cross:=mixed_1000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1000) (ps:=profiles) box_1000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt5 pt58 pt59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw59,pw60,pw265,pw164] (by decide +kernel) (gx:=gap12Cap) (gy:=gap0Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap12) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) hp (by decide +kernel) hx hy)

private def box_1001 : RayRectangle := box_100.half true true

private def box_10010 : RayRectangle := box_1001.half false false

private def box_100100 : RayRectangle := box_10010.half true false

private def pw266 := cornerPower qLo qHi (477463/33554432:ℚ) (11827014682,11827014685) (by decide +kernel)

private def pw267 := cornerPower qLo qHi (7911145/33554432:ℚ) (1012556612513,1012556612532) (by decide +kernel)

private def pw268 := cornerPower qLo qHi (17254679/33554432:ℚ) (3484934860098,3484934860126) (by decide +kernel)

private def pw269 := cornerPower qLo qHi (42420503/33554432:ℚ) (14500743429004,14500743429043) (by decide +kernel)

private def pt60 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw266,pw267,pw268,pw269]⟩

private def pw270 := cornerPower qLo qHi (2121581/33554432:ℚ) (125743886777,125743886783) (by decide +kernel)

private def pw271 := cornerPower qLo qHi (23044243/33554432:ℚ) (5512568745124,5512568745149) (by decide +kernel)

private def pw272 := cornerPower qLo qHi (39821459/33554432:ℚ) (13118051882134,13118051882161) (by decide +kernel)

private def pt61 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw270,pw270,pw271,pw272]⟩

private def shift_100100 : Fin 3 → ℚ := ![(1895231/2097152:ℚ), (1089047/4194304:ℚ), (1569647/4194304:ℚ)]

private def mixed_100100 : ℚ := (25613/1048576:ℚ)

private def form_100100 : CornerBilinear := cornerBilinearOf 0 shift_100100 mixed_100100

private theorem check_100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100100) (cross:=mixed_100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100100) (ps:=profiles) box_100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt12 pt60 pt61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw94,pw174,pw173] (by decide +kernel) (gx:=gap13Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_100101 : RayRectangle := box_10010.half true true

private def box_1001010 : RayRectangle := box_100101.half false false

private def box_10010100 : RayRectangle := box_1001010.half true false

private def pw273 := cornerPower qLo qHi (59/16777216:ℚ) (22688,22691) (by decide +kernel)

private def pw274 := cornerPower qLo qHi (2097093/16777216:ℚ) (370353855552,370353855563) (by decide +kernel)

private def pw275 := cornerPower qLo qHi (12582971/16777216:ℚ) (6338405432456,6338405432478) (by decide +kernel)

private def pw276 := cornerPower qLo qHi (18874427/16777216:ℚ) (12052495599748,12052495599767) (by decide +kernel)

private def pt62 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw273,pw274,pw275,pw276]⟩

private def pw277 := cornerPower qLo qHi (568847/16777216:ℚ) (46831913368,46831913372) (by decide +kernel)

private def pw278 := cornerPower qLo qHi (14111217/16777216:ℚ) (7601187908572,7601187908589) (by decide +kernel)

private def pw279 := cornerPower qLo qHi (18305521/16777216:ℚ) (11481804929493,11481804929507) (by decide +kernel)

private def pt63 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw277,pw277,pw278,pw279]⟩

private def pw280 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def shift_10010100 : Fin 3 → ℚ := ![(15902955/16777216:ℚ), (695907/2097152:ℚ), (1155377/2097152:ℚ)]

private def mixed_10010100 : ℚ := (-196037/262144:ℚ)

private def form_10010100 : CornerBilinear := cornerBilinearOf 0 shift_10010100 mixed_10010100

private theorem check_10010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010100) (cross:=mixed_10010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010100) (ps:=profiles) box_10010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt18 pt62 pt63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw38,pw100,pw280] (by decide +kernel) (gx:=gap14Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_10010101 : RayRectangle := box_1001010.half true true

private def box_100101010 : RayRectangle := box_10010101.half false false

private def box_1001010100 : RayRectangle := box_100101010.half true false

private def pw281 := cornerPower qLo qHi (45193/4194304:ℚ) (7611068686,7611068690) (by decide +kernel)

private def pw282 := cornerPower qLo qHi (307337/4194304:ℚ) (158853265951,158853265959) (by decide +kernel)

private def pw283 := cornerPower qLo qHi (3624823/4194304:ℚ) (7935165943089,7935165943104) (by decide +kernel)

private def pw284 := cornerPower qLo qHi (4411255/4194304:ℚ) (10832139870494,10832139870503) (by decide +kernel)

private def pt64 : CornerPoint qLo qHi := ⟨pw77,pw37,![pw281,pw282,pw283,pw284]⟩

private def pw285 := cornerPower qLo qHi (570291/16777216:ℚ) (47020475650,47020475655) (by decide +kernel)

private def pw286 := cornerPower qLo qHi (15158349/16777216:ℚ) (8514396721779,8514396721791) (by decide +kernel)

private def pw287 := cornerPower qLo qHi (17255501/16777216:ℚ) (10455593996246,10455593996252) (by decide +kernel)

private def pt65 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw285,pw285,pw286,pw287]⟩

private def shift_1001010100 : Fin 3 → ℚ := ![(8172793/8388608:ℚ), (-219707/524288:ℚ), (199751/262144:ℚ)]

private def mixed_1001010100 : ℚ := (-264733/32768:ℚ)

private def form_1001010100 : CornerBilinear := cornerBilinearOf 0 shift_1001010100 mixed_1001010100

private theorem check_1001010100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001010100) (cross:=mixed_1001010100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001010100) (ps:=profiles) box_1001010100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt18 pt21 pt64 pt65 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw78,pw50,pw40] (by decide +kernel) (gx:=gap15Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_1001010101 : RayRectangle := box_100101010.half true true

private def box_10010101010 : RayRectangle := box_1001010101.half false false

private def pw288 := cornerPower qLo qHi (701121/33554432:ℚ) (21743591726,21743591730) (by decide +kernel)

private def pw289 := cornerPower qLo qHi (1749697/33554432:ℚ) (92646845804,92646845810) (by decide +kernel)

private def pw290 := cornerPower qLo qHi (30756159/33554432:ℚ) (8710843562601,8710843562612) (by decide +kernel)

private def pw291 := cornerPower qLo qHi (33901887/33554432:ℚ) (10164618683747,10164618683751) (by decide +kernel)

private def pt66 : CornerPoint qLo qHi := ⟨pw113,pw77,![pw288,pw289,pw290,pw291]⟩

private def pw292 := cornerPower qLo qHi (1500529/33554432:ℚ) (72624706550,72624706555) (by decide +kernel)

private def pw293 := cornerPower qLo qHi (451953/33554432:ℚ) (10841251227,10841251231) (by decide +kernel)

private def pw294 := cornerPower qLo qHi (32053903/33554432:ℚ) (9300545515621,9300545515629) (by decide +kernel)

private def pw295 := cornerPower qLo qHi (33102479/33554432:ℚ) (9787360043822,9787360043826) (by decide +kernel)

private def pt67 : CornerPoint qLo qHi := ⟨pw113,pw19,![pw292,pw293,pw294,pw295]⟩

private def shift_10010101010 : Fin 3 → ℚ := ![(3943511/4194304:ℚ), (26931/524288:ℚ), (113731/524288:ℚ)]

private def mixed_10010101010 : ℚ := (10853/16384:ℚ)

private def form_10010101010 : CornerBilinear := cornerBilinearOf 0 shift_10010101010 mixed_10010101010

private theorem check_10010101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101010) (cross:=mixed_10010101010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101010) (ps:=profiles) box_10010101010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt32 pt66 pt67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw99,pw18,pw27] (by decide +kernel) (gx:=gap16Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private def box_10010101011 : RayRectangle := box_1001010101.half false true

private def pw296 := cornerPower qLo qHi (1072073/16777216:ℚ) (127870206313,127870206320) (by decide +kernel)

private def pw297 := cornerPower qLo qHi (23497/16777216:ℚ) (299902893,299902896) (by decide +kernel)

private def pw298 := cornerPower qLo qHi (15705143/16777216:ℚ) (9006300723916,9006300723926) (by decide +kernel)

private def pw299 := cornerPower qLo qHi (16753719/16777216:ℚ) (9977811213981,9977811213984) (by decide +kernel)

private def pt68 : CornerPoint qLo qHi := ⟨pw77,pw19,![pw296,pw297,pw298,pw299]⟩

private def shift_10010101011 : Fin 3 → ℚ := ![(995019/1048576:ℚ), (-119329/524288:ℚ), (113331/262144:ℚ)]

private def mixed_10010101011 : ℚ := (-51039/8192:ℚ)

private def form_10010101011 : CornerBilinear := cornerBilinearOf 0 shift_10010101011 mixed_10010101011

private theorem check_10010101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10010101011) (cross:=mixed_10010101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10010101011) (ps:=profiles) box_10010101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt66 pt67 pt65 pt68 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw114,pw17,pw27] (by decide +kernel) (gx:=gap21Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_1001010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010101 :=
  adaptiveCornerCheck_split box_1001010101 false check_10010101010 check_10010101011

private theorem check_100101010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101010 :=
  adaptiveCornerCheck_split box_100101010 true check_1001010100 check_1001010101

private def box_100101011 : RayRectangle := box_10010101.half false true

private def pw300 := cornerPower qLo qHi (1886593/16777216:ℚ) (313187579236,313187579246) (by decide +kernel)

private def pw301 := cornerPower qLo qHi (210559/16777216:ℚ) (9692543344,9692543348) (by decide +kernel)

private def pw302 := cornerPower qLo qHi (14890623/16777216:ℚ) (8277282999914,8277282999927) (by decide +kernel)

private def pw303 := cornerPower qLo qHi (16987775/16777216:ℚ) (10199646369220,10199646369224) (by decide +kernel)

private def pt69 : CornerPoint qLo qHi := ⟨pw37,pw19,![pw300,pw301,pw302,pw303]⟩

private def shift_100101011 : Fin 3 → ℚ := ![(8131055/8388608:ℚ), (-36279/65536:ℚ), (72965/131072:ℚ)]

private def mixed_100101011 : ℚ := (-426445/65536:ℚ)

private def form_100101011 : CornerBilinear := cornerBilinearOf 0 shift_100101011 mixed_100101011

private theorem check_100101011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100101011) (cross:=mixed_100101011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100101011) (ps:=profiles) box_100101011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt64 pt68 pt63 pt69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw99,pw50,pw41] (by decide +kernel) (gx:=gap22Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_10010101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010101 :=
  adaptiveCornerCheck_split box_10010101 false check_100101010 check_100101011

private theorem check_1001010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001010 :=
  adaptiveCornerCheck_split box_1001010 true check_10010100 check_10010101

private def box_1001011 : RayRectangle := box_100101.half false true

private def pw304 := cornerPower qLo qHi (785539/4194304:ℚ) (702994970285,702994970301) (by decide +kernel)

private def pw305 := cornerPower qLo qHi (263037/4194304:ℚ) (124124023552,124124023559) (by decide +kernel)

private def pw306 := cornerPower qLo qHi (3408765/4194304:ℚ) (7198694973276,7198694973295) (by decide +kernel)

private def pw307 := cornerPower qLo qHi (4457341/4194304:ℚ) (11012053154059,11012053154069) (by decide +kernel)

private def pt70 : CornerPoint qLo qHi := ⟨pw13,pw19,![pw304,pw305,pw306,pw307]⟩

private def pw308 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_1001011 : Fin 3 → ℚ := ![(3878789/4194304:ℚ), (-206987/1048576:ℚ), (810427/4194304:ℚ)]

private def mixed_1001011 : ℚ := (-389427/524288:ℚ)

private def form_1001011 : CornerBilinear := cornerBilinearOf 0 shift_1001011 mixed_1001011

private theorem check_1001011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1001011) (cross:=mixed_1001011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1001011) (ps:=profiles) box_1001011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt62 pt69 pt61 pt70 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw78,pw100,pw308] (by decide +kernel) (gx:=gap23Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100101 :=
  adaptiveCornerCheck_split box_100101 false check_1001010 check_1001011

private theorem check_10010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10010 :=
  adaptiveCornerCheck_split box_10010 true check_100100 check_100101

private def box_10011 : RayRectangle := box_1001.half false true

private def pw309 := cornerPower qLo qHi (2993259/8388608:ℚ) (1952796560346,1952796560371) (by decide +kernel)

private def pw310 := cornerPower qLo qHi (1201045/8388608:ℚ) (459287494397,459287494410) (by decide +kernel)

private def pw311 := cornerPower qLo qHi (5395349/8388608:ℚ) (4968321260114,4968321260141) (by decide +kernel)

private def pw312 := cornerPower qLo qHi (9589653/8388608:ℚ) (12362517335907,12362517335928) (by decide +kernel)

private def pt71 : CornerPoint qLo qHi := ⟨pw3,pw19,![pw309,pw310,pw311,pw312]⟩

private def pw313 := cornerPower (2-qHi) (2-qLo) (16/23:ℚ) (8601750288023,8601750288059) (by decide +kernel)

private def shift_10011 : Fin 3 → ℚ := ![(4045407/4194304:ℚ), (-373605/1048576:ℚ), (4641551/8388608:ℚ)]

private def mixed_10011 : ℚ := (-1507359/1048576:ℚ)

private def form_10011 : CornerBilinear := cornerBilinearOf 0 shift_10011 mixed_10011

private theorem check_10011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_10011) (cross:=mixed_10011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_10011) (ps:=profiles) box_10011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt60 pt70 pt59 pt71 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw250,pw38,pw86,pw313] (by decide +kernel) (gx:=gap24Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private theorem check_1001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1001 :=
  adaptiveCornerCheck_split box_1001 false check_10010 check_10011

private theorem check_100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_split box_100 true check_1000 check_1001

private def box_101 : RayRectangle := box_10.half false true

private def pw314 := cornerPower qLo qHi (630659/16777216:ℚ) (55150167547,55150167552) (by decide +kernel)

private def pw315 := cornerPower qLo qHi (32923773/16777216:ℚ) (29111239648368,29111239648580) (by decide +kernel)

private def pt72 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw314,pw314,pw314,pw315]⟩

private def pw316 := cornerPower qLo qHi (1263345/2097152:ℚ) (4478547287115,4478547287142) (by decide +kernel)

private def pw317 := cornerPower qLo qHi (833807/2097152:ℚ) (2318037679148,2318037679174) (by decide +kernel)

private def pw318 := cornerPower qLo qHi (2930959/2097152:ℚ) (16998930012510,16998930012574) (by decide +kernel)

private def pt73 : CornerPoint qLo qHi := ⟨pw0,pw19,![pw316,pw317,pw317,pw318]⟩

private def shift_101 : Fin 3 → ℚ := ![(1630583/2097152:ℚ), (37031/2097152:ℚ), (1042005/2097152:ℚ)]

private def mixed_101 : ℚ := (-5255513/8388608:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 0 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt58 pt71 pt72 pt73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw265,pw39,pw257,pw258] (by decide +kernel) (gx:=gap26Cap) (gy:=gap25Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap25) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 false check_100 check_101

private def box_11 : RayRectangle := box_1.half true true

private def box_110 : RayRectangle := box_11.half false false

private def box_1100 : RayRectangle := box_110.half true false

private def box_11000 : RayRectangle := box_1100.half true false

private def box_110000 : RayRectangle := box_11000.half false false

private def box_1100000 : RayRectangle := box_110000.half true false

private def box_11000000 : RayRectangle := box_1100000.half false false

private def box_110000000 : RayRectangle := box_11000000.half true false

private def box_1100000000 : RayRectangle := box_110000000.half false false

private def box_11000000000 : RayRectangle := box_1100000000.half true false

private def box_110000000000 : RayRectangle := box_11000000000.half false false

private def box_1100000000000 : RayRectangle := box_110000000000.half true false

private def pw319 := cornerPower qLo qHi (881383/16777216:ℚ) (93746043734,93746043740) (by decide +kernel)

private def pw320 := cornerPower qLo qHi (94951/16777216:ℚ) (2743089700,2743089703) (by decide +kernel)

private def pw321 := cornerPower qLo qHi (16157977/16777216:ℚ) (9421345913031,9421345913038) (by decide +kernel)

private def pw322 := cornerPower qLo qHi (16420121/16777216:ℚ) (9664754683922,9664754683927) (by decide +kernel)

private def pt74 : CornerPoint qLo qHi := ⟨pw113,pw131,![pw319,pw320,pw321,pw322]⟩

private def shift_1100000000000 : Fin 3 → ℚ := ![(3943511/4194304:ℚ), (26931/524288:ℚ), (56915/131072:ℚ)]

private def mixed_1100000000000 : ℚ := (-113923/8192:ℚ)

private def form_1100000000000 : CornerBilinear := cornerBilinearOf 0 shift_1100000000000 mixed_1100000000000

private theorem check_1100000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000000) (cross:=mixed_1100000000000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000000) (ps:=profiles) box_1100000000000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt32 pt47 pt67 pt74 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw114,pw115,pw18,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap17Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap17) hp (by decide +kernel) hx hy)

private def box_1100000000001 : RayRectangle := box_110000000000.half true true

private def pw323 := cornerPower qLo qHi (2144245/33554432:ℚ) (127879564141,127879564148) (by decide +kernel)

private def pw324 := cornerPower qLo qHi (47093/33554432:ℚ) (300904875,300904878) (by decide +kernel)

private def pw325 := cornerPower qLo qHi (32458763/33554432:ℚ) (9487419999407,9487419999414) (by decide +kernel)

private def pt75 : CornerPoint qLo qHi := ⟨pw113,pw113,![pw323,pw324,pw325,pw325]⟩

private def shift_1100000000001 : Fin 3 → ℚ := ![(2010007/2097152:ℚ), (-159839/524288:ℚ), (-96091/131072:ℚ)]

private def mixed_1100000000001 : ℚ := (72847/8192:ℚ)

private def form_1100000000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000000001 mixed_1100000000001

private theorem check_1100000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000000001) (cross:=mixed_1100000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000000001) (ps:=profiles) box_1100000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt47 pt49 pt74 pt75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw115,pw18,pw18] (by decide +kernel) (gx:=gap16Cap) (gy:=gap20Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap20) hp (by decide +kernel) hx hy)

private theorem check_110000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000000 :=
  adaptiveCornerCheck_split box_110000000000 true check_1100000000000 check_1100000000001

private def box_110000000001 : RayRectangle := box_11000000000.half false true

private def pw326 := cornerPower qLo qHi (758703/8388608:ℚ) (221770843384,221770843393) (by decide +kernel)

private def pw327 := cornerPower qLo qHi (27729/8388608:ℚ) (1169755924,1169755927) (by decide +kernel)

private def pw328 := cornerPower qLo qHi (7892049/8388608:ℚ) (9078169600075,9078169600084) (by decide +kernel)

private def pw329 := cornerPower qLo qHi (8154193/8388608:ℚ) (9560725146581,9560725146587) (by decide +kernel)

private def pt76 : CornerPoint qLo qHi := ⟨pw77,pw113,![pw326,pw327,pw328,pw329]⟩

private def shift_110000000001 : Fin 3 → ℚ := ![(995019/1048576:ℚ), (-119329/524288:ℚ), (63761/262144:ℚ)]

private def mixed_110000000001 : ℚ := (-123475/8192:ℚ)

private def form_110000000001 : CornerBilinear := cornerBilinearOf 0 shift_110000000001 mixed_110000000001

private theorem check_110000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000001) (cross:=mixed_110000000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000001) (ps:=profiles) box_110000000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt67 pt75 pt68 pt76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw115,pw17,pw18] (by decide +kernel) (gx:=gap21Cap) (gy:=gap16Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) hp (by decide +kernel) hx hy)

private theorem check_11000000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000000 :=
  adaptiveCornerCheck_split box_11000000000 false check_110000000000 check_110000000001

private def box_11000000001 : RayRectangle := box_1100000000.half true true

private def box_110000000010 : RayRectangle := box_11000000001.half false false

private def pw330 := cornerPower qLo qHi (759831/8388608:ℚ) (222293660154,222293660163) (by decide +kernel)

private def pw331 := cornerPower qLo qHi (26601/8388608:ℚ) (1095237946,1095237949) (by decide +kernel)

private def pw332 := cornerPower qLo qHi (8153065/8388608:ℚ) (9558629006195,9558629006200) (by decide +kernel)

private def pw333 := cornerPower qLo qHi (7890921/8388608:ℚ) (9076113148656,9076113148665) (by decide +kernel)

private def pt77 : CornerPoint qLo qHi := ⟨pw113,pw77,![pw330,pw331,pw332,pw333]⟩

private def shift_110000000010 : Fin 3 → ℚ := ![(7994201/8388608:ℚ), (999/8192:ℚ), (-146355/262144:ℚ)]

private def mixed_110000000010 : ℚ := (-78081/16384:ℚ)

private def form_110000000010 : CornerBilinear := cornerBilinearOf 0 shift_110000000010 mixed_110000000010

private theorem check_110000000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000010) (cross:=mixed_110000000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000010) (ps:=profiles) box_110000000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt49 pt51 pt75 pt77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw99,pw115,pw18,pw17] (by decide +kernel) (gx:=gap16Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap16) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private def box_110000000011 : RayRectangle := box_11000000001.half false true

private def pw334 := cornerPower qLo qHi (3774025/33554432:ℚ) (313297963079,313297963089) (by decide +kernel)

private def pw335 := cornerPower qLo qHi (420279/33554432:ℚ) (9661954597,9661954601) (by decide +kernel)

private def pw336 := cornerPower qLo qHi (31877559/33554432:ℚ) (9219578660326,9219578660334) (by decide +kernel)

private def pt78 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw334,pw335,pw336,pw336]⟩

private def shift_110000000011 : Fin 3 → ℚ := ![(16574483/16777216:ℚ), (-522145/524288:ℚ), (-526657/524288:ℚ)]

private def mixed_110000000011 : ℚ := (77933/8192:ℚ)

private def form_110000000011 : CornerBilinear := cornerBilinearOf 0 shift_110000000011 mixed_110000000011

private theorem check_110000000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000000011) (cross:=mixed_110000000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000000011) (ps:=profiles) box_110000000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt75 pt77 pt76 pt78 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw78,pw115,pw18,pw18] (by decide +kernel) (gx:=gap21Cap) (gy:=gap21Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap21) hp (by decide +kernel) hx hy)

private theorem check_11000000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000001 :=
  adaptiveCornerCheck_split box_11000000001 false check_110000000010 check_110000000011

private theorem check_1100000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000000 :=
  adaptiveCornerCheck_split box_1100000000 true check_11000000000 check_11000000001

private def box_1100000001 : RayRectangle := box_110000000.half false true

private def pw337 := cornerPower qLo qHi (635303/4194304:ℚ) (502157004315,502157004329) (by decide +kernel)

private def pw338 := cornerPower qLo qHi (151129/4194304:ℚ) (51570869182,51570869187) (by decide +kernel)

private def pw339 := cornerPower qLo qHi (3821145/4194304:ℚ) (8627049596519,8627049596531) (by decide +kernel)

private def pw340 := cornerPower qLo qHi (4083289/4194304:ℚ) (9583751103871,9583751103877) (by decide +kernel)

private def pt79 : CornerPoint qLo qHi := ⟨pw37,pw77,![pw337,pw338,pw339,pw340]⟩

private def shift_1100000001 : Fin 3 → ℚ := ![(8131055/8388608:ℚ), (-36279/65536:ℚ), (-112743/131072:ℚ)]

private def mixed_1100000001 : ℚ := (320641/65536:ℚ)

private def form_1100000001 : CornerBilinear := cornerBilinearOf 0 shift_1100000001 mixed_1100000001

private theorem check_1100000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000001) (cross:=mixed_1100000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000001) (ps:=profiles) box_1100000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt68 pt78 pt69 pt79 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw114,pw17,pw27] (by decide +kernel) (gx:=gap22Cap) (gy:=gap15Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) hp (by decide +kernel) hx hy)

private theorem check_110000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000000 :=
  adaptiveCornerCheck_split box_110000000 false check_1100000000 check_1100000001

private def box_110000001 : RayRectangle := box_11000000.half true true

private def box_1100000010 : RayRectangle := box_110000001.half false false

private def pw341 := cornerPower qLo qHi (5101263/33554432:ℚ) (505110360374,505110360388) (by decide +kernel)

private def pw342 := cornerPower qLo qHi (1190193/33554432:ℚ) (50303055596,50303055601) (by decide +kernel)

private def pw343 := cornerPower qLo qHi (32647473/33554432:ℚ) (9574992417194,9574992417200) (by decide +kernel)

private def pw344 := cornerPower qLo qHi (30550321/33554432:ℚ) (8618624452516,8618624452528) (by decide +kernel)

private def pt80 : CornerPoint qLo qHi := ⟨pw77,pw37,![pw341,pw342,pw343,pw344]⟩

private def shift_1100000010 : Fin 3 → ℚ := ![(4023995/4194304:ℚ), (-716975/1048576:ℚ), (-346499/524288:ℚ)]

private def mixed_1100000010 : ℚ := (3237/512:ℚ)

private def form_1100000010 : CornerBilinear := cornerBilinearOf 0 shift_1100000010 mixed_1100000010

private theorem check_1100000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000010) (cross:=mixed_1100000010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000010) (ps:=profiles) box_1100000010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt51 pt53 pt78 pt80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw189,pw114,pw27,pw17] (by decide +kernel) (gx:=gap15Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private def box_1100000011 : RayRectangle := box_110000001.half false true

private def pw345 := cornerPower qLo qHi (3144915/16777216:ℚ) (703973573579,703973573594) (by decide +kernel)

private def pw346 := cornerPower qLo qHi (1049389/16777216:ℚ) (123608538154,123608538161) (by decide +kernel)

private def pw347 := cornerPower qLo qHi (15729453/16777216:ℚ) (9028406462597,9028406462606) (by decide +kernel)

private def pt81 : CornerPoint qLo qHi := ⟨pw37,pw37,![pw345,pw346,pw347,pw347]⟩

private def shift_1100000011 : Fin 3 → ℚ := ![(3939665/4194304:ℚ), (-379655/1048576:ℚ), (-199247/524288:ℚ)]

private def mixed_1100000011 : ℚ := (14979/8192:ℚ)

private def form_1100000011 : CornerBilinear := cornerBilinearOf 0 shift_1100000011 mixed_1100000011

private theorem check_1100000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100000011) (cross:=mixed_1100000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100000011) (ps:=profiles) box_1100000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt78 pt80 pt79 pt81 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw79,pw99,pw18,pw18] (by decide +kernel) (gx:=gap22Cap) (gy:=gap22Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) hp (by decide +kernel) hx hy)

private theorem check_110000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000001 :=
  adaptiveCornerCheck_split box_110000001 false check_1100000010 check_1100000011

private theorem check_11000000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000000 :=
  adaptiveCornerCheck_split box_11000000 true check_110000000 check_110000001

private def box_11000001 : RayRectangle := box_1100000.half false true

private def pw348 := cornerPower qLo qHi (8559487/33554432:ℚ) (1147197872291,1147197872311) (by decide +kernel)

private def pw349 := cornerPower qLo qHi (4023425/33554432:ℚ) (346741227239,346741227250) (by decide +kernel)

private def pw350 := cornerPower qLo qHi (29189249/33554432:ℚ) (8018017906641,8018017906656) (by decide +kernel)

private def pw351 := cornerPower qLo qHi (33383553/33554432:ℚ) (9919404651396,9919404651400) (by decide +kernel)

private def pt82 : CornerPoint qLo qHi := ⟨pw13,pw37,![pw348,pw349,pw350,pw351]⟩

private def pw352 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11000001 : Fin 3 → ℚ := ![(3878789/4194304:ℚ), (-206987/1048576:ℚ), (-660961/2097152:ℚ)]

private def mixed_11000001 : ℚ := (241469/262144:ℚ)

private def form_11000001 : CornerBilinear := cornerBilinearOf 0 shift_11000001 mixed_11000001

private theorem check_11000001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000001) (cross:=mixed_11000001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000001) (ps:=profiles) box_11000001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt69 pt81 pt70 pt82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw352,pw78,pw17,pw41] (by decide +kernel) (gx:=gap23Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private theorem check_1100000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100000 :=
  adaptiveCornerCheck_split box_1100000 false check_11000000 check_11000001

private def box_1100001 : RayRectangle := box_110000.half true true

private def box_11000010 : RayRectangle := box_1100001.half false false

private def box_110000100 : RayRectangle := box_11000010.half false false

private def pw353 := cornerPower qLo qHi (4043529/16777216:ℚ) (1048473912435,1048473912454) (by decide +kernel)

private def pw354 := cornerPower qLo qHi (1199351/16777216:ℚ) (152753728173,152753728180) (by decide +kernel)

private def pw355 := cornerPower qLo qHi (16927991/16777216:ℚ) (10142812777525,10142812777529) (by decide +kernel)

private def pw356 := cornerPower qLo qHi (13782263/16777216:ℚ) (7322261120721,7322261120739) (by decide +kernel)

private def pt83 : CornerPoint qLo qHi := ⟨pw77,pw13,![pw353,pw354,pw355,pw356]⟩

private def shift_110000100 : Fin 3 → ℚ := ![(3891137/4194304:ℚ), (9111/65536:ℚ), (-213641/524288:ℚ)]

private def mixed_110000100 : ℚ := (-34079/131072:ℚ)

private def form_110000100 : CornerBilinear := cornerBilinearOf 0 shift_110000100 mixed_110000100

private theorem check_110000100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000100) (cross:=mixed_110000100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000100) (ps:=profiles) box_110000100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt53 pt54 pt80 pt83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw38,pw99,pw40,pw50] (by decide +kernel) (gx:=gap15Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap15) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private def box_110000101 : RayRectangle := box_11000010.half false true

private def pw357 := cornerPower qLo qHi (4426939/16777216:ℚ) (1210360577747,1210360577767) (by decide +kernel)

private def pw358 := cornerPower qLo qHi (1864517/16777216:ℚ) (307398968408,307398968419) (by decide +kernel)

private def pw359 := cornerPower qLo qHi (16544581/16777216:ℚ) (9781120119383,9781120119388) (by decide +kernel)

private def pw360 := cornerPower qLo qHi (14447429/16777216:ℚ) (7890226154244,7890226154260) (by decide +kernel)

private def pt84 : CornerPoint qLo qHi := ⟨pw37,pw13,![pw357,pw358,pw359,pw360]⟩

private def shift_110000101 : Fin 3 → ℚ := ![(8136031/8388608:ℚ), (-280869/524288:ℚ), (-655195/1048576:ℚ)]

private def mixed_110000101 : ℚ := (421747/131072:ℚ)

private def form_110000101 : CornerBilinear := cornerBilinearOf 0 shift_110000101 mixed_110000101

private theorem check_110000101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110000101) (cross:=mixed_110000101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110000101) (ps:=profiles) box_110000101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt80 pt83 pt81 pt84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw352,pw78,pw27,pw17] (by decide +kernel) (gx:=gap22Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap22) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_11000010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000010 :=
  adaptiveCornerCheck_split box_11000010 false check_110000100 check_110000101

private def box_11000011 : RayRectangle := box_1100001.half false true

private def pw361 := cornerPower qLo qHi (10729935/33554432:ℚ) (1641350678702,1641350678725) (by decide +kernel)

private def pw362 := cornerPower qLo qHi (6047281/33554432:ℚ) (661434989909,661434989924) (by decide +kernel)

private def pw363 := cornerPower qLo qHi (31213105/33554432:ℚ) (8916854958938,8916854958948) (by decide +kernel)

private def pt85 : CornerPoint qLo qHi := ⟨pw13,pw13,![pw361,pw362,pw363,pw363]⟩

private def shift_11000011 : Fin 3 → ℚ := ![(15714691/16777216:ℚ), (-566105/2097152:ℚ), (-53781/131072:ℚ)]

private def mixed_11000011 : ℚ := (3075/2048:ℚ)

private def form_11000011 : CornerBilinear := cornerBilinearOf 0 shift_11000011 mixed_11000011

private theorem check_11000011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000011) (cross:=mixed_11000011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000011) (ps:=profiles) box_11000011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt81 pt84 pt82 pt85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw49,pw79,pw18,pw18] (by decide +kernel) (gx:=gap23Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_1100001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100001 :=
  adaptiveCornerCheck_split box_1100001 false check_11000010 check_11000011

private theorem check_110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110000 :=
  adaptiveCornerCheck_split box_110000 true check_1100000 check_1100001

private def box_110001 : RayRectangle := box_11000.half false true

private def box_1100010 : RayRectangle := box_110001.half true false

private def pw364 := cornerPower qLo qHi (6436703/16777216:ℚ) (2190615556995,2190615557020) (by decide +kernel)

private def pw365 := cornerPower qLo qHi (4049057/16777216:ℚ) (1050746693912,1050746693930) (by decide +kernel)

private def pw366 := cornerPower qLo qHi (12437665/16777216:ℚ) (6222786840782,6222786840805) (by decide +kernel)

private def pw367 := cornerPower qLo qHi (18729121/16777216:ℚ) (11905763307981,11905763307998) (by decide +kernel)

private def pt86 : CornerPoint qLo qHi := ⟨pw3,pw37,![pw364,pw365,pw366,pw367]⟩

private def shift_1100010 : Fin 3 → ℚ := ![(4045407/4194304:ℚ), (-373605/1048576:ℚ), (-388207/524288:ℚ)]

private def mixed_1100010 : ℚ := (1374805/524288:ℚ)

private def form_1100010 : CornerBilinear := cornerBilinearOf 0 shift_1100010 mixed_1100010

private theorem check_1100010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100010) (cross:=mixed_1100010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100010) (ps:=profiles) box_1100010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt70 pt82 pt71 pt86 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw94,pw38,pw67,pw280] (by decide +kernel) (gx:=gap24Cap) (gy:=gap14Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) hp (by decide +kernel) hx hy)

private def box_1100011 : RayRectangle := box_110001.half true true

private def pw368 := cornerPower qLo qHi (14899851/33554432:ℚ) (2761804892915,2761804892942) (by decide +kernel)

private def pw369 := cornerPower qLo qHi (10265973/33554432:ℚ) (1530294072819,1530294072841) (by decide +kernel)

private def pw370 := cornerPower qLo qHi (27043189/33554432:ℚ) (7103979704749,7103979704768) (by decide +kernel)

private def pw371 := cornerPower qLo qHi (35431797/33554432:ℚ) (10901185353447,10901185353457) (by decide +kernel)

private def pt87 : CornerPoint qLo qHi := ⟨pw3,pw13,![pw368,pw369,pw370,pw371]⟩

private def shift_1100011 : Fin 3 → ℚ := ![(14846099/16777216:ℚ), (-131809/2097152:ℚ), (-217299/2097152:ℚ)]

private def mixed_1100011 : ℚ := (144003/524288:ℚ)

private def form_1100011 : CornerBilinear := cornerBilinearOf 0 shift_1100011 mixed_1100011

private theorem check_1100011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100011) (cross:=mixed_1100011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100011) (ps:=profiles) box_1100011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt82 pt85 pt86 pt87 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw59,pw50,pw68] (by decide +kernel) (gx:=gap24Cap) (gy:=gap23Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) hp (by decide +kernel) hx hy)

private theorem check_110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110001 :=
  adaptiveCornerCheck_split box_110001 true check_1100010 check_1100011

private theorem check_11000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_split box_11000 false check_110000 check_110001

private def box_11001 : RayRectangle := box_1100.half true true

private def box_110010 : RayRectangle := box_11001.half false false

private def box_1100100 : RayRectangle := box_110010.half false false

private def pw372 := cornerPower qLo qHi (14212287/33554432:ℚ) (2562552685007,2562552685034) (by decide +kernel)

private def pw373 := cornerPower qLo qHi (6759233/33554432:ℚ) (789041639300,789041639316) (by decide +kernel)

private def pw374 := cornerPower qLo qHi (36119361/33554432:ℚ) (11238367117834,11238367117846) (by decide +kernel)

private def pw375 := cornerPower qLo qHi (23536449/33554432:ℚ) (5700350860099,5700350860124) (by decide +kernel)

private def pt88 : CornerPoint qLo qHi := ⟨pw37,pw3,![pw372,pw373,pw374,pw375]⟩

private def shift_1100100 : Fin 3 → ℚ := ![(14603457/16777216:ℚ), (387721/1048576:ℚ), (-748037/4194304:ℚ)]

private def mixed_1100100 : ℚ := (-104017/131072:ℚ)

private def form_1100100 : CornerBilinear := cornerBilinearOf 0 shift_1100100 mixed_1100100

private theorem check_1100100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100100) (cross:=mixed_1100100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100100) (ps:=profiles) box_1100100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt54 pt55 pt84 pt88 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw172,pw65,pw280,pw67] (by decide +kernel) (gx:=gap14Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap14) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private def box_1100101 : RayRectangle := box_110010.half false true

private def pw376 := cornerPower qLo qHi (15726731/33554432:ℚ) (3008643426768,3008643426795) (by decide +kernel)

private def pw377 := cornerPower qLo qHi (9439093/33554432:ℚ) (1339588921610,1339588921631) (by decide +kernel)

private def pw378 := cornerPower qLo qHi (34604917/33554432:ℚ) (10500726611225,10500726611232) (by decide +kernel)

private def pw379 := cornerPower qLo qHi (26216309/33554432:ℚ) (6762796874965,6762796874985) (by decide +kernel)

private def pt89 : CornerPoint qLo qHi := ⟨pw13,pw3,![pw376,pw377,pw378,pw379]⟩

private def shift_1100101 : Fin 3 → ℚ := ![(15519417/16777216:ℚ), (-70259/1048576:ℚ), (-762859/2097152:ℚ)]

private def mixed_1100101 : ℚ := (361613/524288:ℚ)

private def form_1100101 : CornerBilinear := cornerBilinearOf 0 shift_1100101 mixed_1100101

private theorem check_1100101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100101) (cross:=mixed_1100101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100101) (ps:=profiles) box_1100101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt84 pt88 pt85 pt89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw59,pw41,pw50] (by decide +kernel) (gx:=gap23Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap23) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110010 :=
  adaptiveCornerCheck_split box_110010 false check_1100100 check_1100101

private def box_110011 : RayRectangle := box_11001.half false true

private def box_1100110 : RayRectangle := box_110011.half true false

private def pw380 := cornerPower qLo qHi (3/8:ℚ) (2112786109142,2112786109167) (by decide +kernel)

private def pw381 := cornerPower qLo qHi (13166379/33554432:ℚ) (2270156645997,2270156646023) (by decide +kernel)

private def pw382 := cornerPower qLo qHi (7805141/33554432:ℚ) (991136947936,991136947954) (by decide +kernel)

private def pw383 := cornerPower qLo qHi (32970965/33554432:ℚ) (9725801151156,9725801151161) (by decide +kernel)

private def pw384 := cornerPower qLo qHi (28776661/33554432:ℚ) (7839131657341,7839131657356) (by decide +kernel)

private def pt90 : CornerPoint qLo qHi := ⟨pw13,pw380,![pw381,pw382,pw383,pw384]⟩

private def pw385 := cornerPower qLo qHi (16947639/33554432:ℚ) (3387159398435,3387159398463) (by decide +kernel)

private def pw386 := cornerPower qLo qHi (12412489/33554432:ℚ) (2067611489706,2067611489731) (by decide +kernel)

private def pw387 := cornerPower qLo qHi (29189705/33554432:ℚ) (8018216438367,8018216438382) (by decide +kernel)

private def pw388 := cornerPower qLo qHi (33384009/33554432:ℚ) (9919619404090,9919619404093) (by decide +kernel)

private def pt91 : CornerPoint qLo qHi := ⟨pw3,pw380,![pw385,pw386,pw387,pw388]⟩

private def gap27Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) pw38.cert.values.hi

private theorem gap27 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (gap27Cap:ℝ) :=
  momentBlendGap_rational_separated pw38 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1100110 : Fin 3 → ℚ := ![(15867397/16777216:ℚ), (-188231/1048576:ℚ), (-181987/524288:ℚ)]

private def mixed_1100110 : ℚ := (24291/32768:ℚ)

private def form_1100110 : CornerBilinear := cornerBilinearOf 0 shift_1100110 mixed_1100110

private theorem check_1100110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1100110) (cross:=mixed_1100110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1100110) (ps:=profiles) box_1100110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt85 pt90 pt87 pt91 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw250,pw18,pw40] (by decide +kernel) (gx:=gap24Cap) (gy:=gap27Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) hp (by decide +kernel) hx hy)

private def box_1100111 : RayRectangle := box_110011.half true true

private def box_11001110 : RayRectangle := box_1100111.half false false

private def pw389 := cornerPower qLo qHi (3727225/8388608:ℚ) (2764463828274,2764463828301) (by decide +kernel)

private def pw390 := cornerPower qLo qHi (2564231/8388608:ℚ) (1528156689749,1528156689772) (by decide +kernel)

private def pw391 := cornerPower qLo qHi (7807111/8388608:ℚ) (8923801253279,8923801253289) (by decide +kernel)

private def pt92 : CornerPoint qLo qHi := ⟨pw380,pw380,![pw389,pw390,pw391,pw391]⟩

private def pw392 := cornerPower qLo qHi (17487795/33554432:ℚ) (3559853246088,3559853246116) (by decide +kernel)

private def pw393 := cornerPower qLo qHi (11872333/33554432:ℚ) (1926828280654,1926828280679) (by decide +kernel)

private def pw394 := cornerPower qLo qHi (32843853/33554432:ℚ) (9666439082759,9666439082764) (by decide +kernel)

private def pw395 := cornerPower qLo qHi (28649549/33554432:ℚ) (7784320204978,7784320204994) (by decide +kernel)

private def pt93 : CornerPoint qLo qHi := ⟨pw380,pw3,![pw392,pw393,pw394,pw395]⟩

private def gap28Cap : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) pw250.cert.values.hi

private theorem gap28 : MomentBlendGap criticalQ ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap28Cap:ℝ) :=
  momentBlendGap_rational_separated pw250 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11001110 : Fin 3 → ℚ := ![(14665677/16777216:ℚ), (102565/524288:ℚ), (-213057/1048576:ℚ)]

private def mixed_11001110 : ℚ := (-18543/262144:ℚ)

private def form_11001110 : CornerBilinear := cornerBilinearOf 0 shift_11001110 mixed_11001110

private theorem check_11001110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001110) (cross:=mixed_11001110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001110) (ps:=profiles) box_11001110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt90 pt89 pt92 pt93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw85,pw250,pw40,pw50] (by decide +kernel) (gx:=gap27Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private def box_11001111 : RayRectangle := box_1100111.half false true

private def pw396 := cornerPower qLo qHi (9484733/16777216:ℚ) (4049608620730,4049608620758) (by decide +kernel)

private def pw397 := cornerPower qLo qHi (7292483/16777216:ℚ) (2669869801143,2669869801170) (by decide +kernel)

private def pw398 := cornerPower qLo qHi (15681091/16777216:ℚ) (8984449281072,8984449281081) (by decide +kernel)

private def pt94 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw396,pw397,pw398,pw398]⟩

private def shift_11001111 : Fin 3 → ℚ := ![(10367415/8388608:ℚ), (-1612791/2097152:ℚ), (-2152947/2097152:ℚ)]

private def mixed_11001111 : ℚ := (139267/65536:ℚ)

private def form_11001111 : CornerBilinear := cornerBilinearOf 0 shift_11001111 mixed_11001111

private theorem check_11001111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001111) (cross:=mixed_11001111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001111) (ps:=profiles) box_11001111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt92 pt93 pt91 pt94 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw80,pw172,pw18,pw18] (by decide +kernel) (gx:=gap28Cap) (gy:=gap28Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) hp (by decide +kernel) hx hy)

private theorem check_1100111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100111 :=
  adaptiveCornerCheck_split box_1100111 false check_11001110 check_11001111

private theorem check_110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110011 :=
  adaptiveCornerCheck_split box_110011 true check_1100110 check_1100111

private theorem check_11001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_split box_11001 false check_110010 check_110011

private theorem check_1100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half true true

private def box_11010 : RayRectangle := box_1101.half false false

private def pw399 := cornerPower qLo qHi (25100977/33554432:ℚ) (6312491273909,6312491273931) (by decide +kernel)

private def pw400 := cornerPower qLo qHi (16842063/33554432:ℚ) (3353776970189,3353776970217) (by decide +kernel)

private def pw401 := cornerPower qLo qHi (42007887/33554432:ℚ) (14277827784604,14277827784642) (by decide +kernel)

private def pt95 : CornerPoint qLo qHi := ⟨pw13,pw0,![pw399,pw400,pw401,pw400]⟩

private def pw402 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw403 := cornerPower (2-qHi) (2-qLo) (8/11:ℚ) (8761918193088,8761918193121) (by decide +kernel)

private def shift_11010 : Fin 3 → ℚ := ![(13760353/16777216:ℚ), (429341/2097152:ℚ), (-326485/4194304:ℚ)]

private def mixed_11010 : ℚ := (-83167/524288:ℚ)

private def form_11010 : CornerBilinear := cornerBilinearOf 0 shift_11010 mixed_11010

private theorem check_11010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11010) (cross:=mixed_11010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11010) (ps:=profiles) box_11010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt55 pt57 pt89 pt95 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw402,pw85,pw403,pw28] (by decide +kernel) (gx:=gap13Cap) (gy:=gap26Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) hp (by decide +kernel) hx hy)

private def box_11011 : RayRectangle := box_1101.half false true

private def box_110110 : RayRectangle := box_11011.half true false

private def box_1101100 : RayRectangle := box_110110.half false false

private def pw404 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw405 := cornerPower qLo qHi (10367853/16777216:ℚ) (4663302631512,4663302631539) (by decide +kernel)

private def pw406 := cornerPower qLo qHi (6409363/16777216:ℚ) (2175886328032,2175886328058) (by decide +kernel)

private def pw407 := cornerPower qLo qHi (18992275/16777216:ℚ) (12171986852196,12171986852215) (by decide +kernel)

private def pw408 := cornerPower qLo qHi (10603667/16777216:ℚ) (4832527397885,4832527397911) (by decide +kernel)

private def pt96 : CornerPoint qLo qHi := ⟨pw13,pw404,![pw405,pw406,pw407,pw408]⟩

private def pw409 := cornerPower qLo qHi (22709539/33554432:ℚ) (5386206055774,5386206055799) (by decide +kernel)

private def pw410 := cornerPower qLo qHi (15039197/33554432:ℚ) (2802854533501,2802854533528) (by decide +kernel)

private def pw411 := cornerPower qLo qHi (36010717/33554432:ℚ) (11184836101018,11184836101029) (by decide +kernel)

private def pw412 := cornerPower qLo qHi (23427805/33554432:ℚ) (5658702464394,5658702464419) (by decide +kernel)

private def pt97 : CornerPoint qLo qHi := ⟨pw380,pw404,![pw409,pw410,pw411,pw412]⟩

private def gap29Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw14.cert.values.hi

private theorem gap29 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap29Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1101100 : Fin 3 → ℚ := ![(13739487/16777216:ℚ), (380813/1048576:ℚ), (-389133/4194304:ℚ)]

private def mixed_1101100 : ℚ := (-212769/524288:ℚ)

private def form_1101100 : CornerBilinear := cornerBilinearOf 0 shift_1101100 mixed_1101100

private theorem check_1101100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101100) (cross:=mixed_1101100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101100) (ps:=profiles) box_1101100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt89 pt96 pt93 pt97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw39,pw280,pw67] (by decide +kernel) (gx:=gap27Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap27) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_1101101 : RayRectangle := box_110110.half false true

private def pw413 := cornerPower qLo qHi (23974541/33554432:ℚ) (5869432657344,5869432657368) (by decide +kernel)

private def pw414 := cornerPower qLo qHi (17968499/33554432:ℚ) (3716189019316,3716189019344) (by decide +kernel)

private def pw415 := cornerPower qLo qHi (34745715/33554432:ℚ) (10568524042837,10568524042844) (by decide +kernel)

private def pw416 := cornerPower qLo qHi (26357107/33554432:ℚ) (6820453793261,6820453793281) (by decide +kernel)

private def pt98 : CornerPoint qLo qHi := ⟨pw3,pw404,![pw413,pw414,pw415,pw416]⟩

private def shift_1101101 : Fin 3 → ℚ := ![(967371/1048576:ℚ), (182143/2097152:ℚ), (-1677447/4194304:ℚ)]

private def mixed_1101101 : ℚ := (216669/524288:ℚ)

private def form_1101101 : CornerBilinear := cornerBilinearOf 0 shift_1101101 mixed_1101101

private theorem check_1101101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101101) (cross:=mixed_1101101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101101) (ps:=profiles) box_1101101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt93 pt97 pt94 pt98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw60,pw66,pw41,pw50] (by decide +kernel) (gx:=gap28Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap28) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private theorem check_110110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110110 :=
  adaptiveCornerCheck_split box_110110 false check_1101100 check_1101101

private def box_110111 : RayRectangle := box_11011.half true true

private def pw417 := cornerPower qLo qHi (28973769/33554432:ℚ) (7924406153752,7924406153767) (by decide +kernel)

private def pw418 := cornerPower qLo qHi (21357879/33554432:ℚ) (4887011959517,4887011959544) (by decide +kernel)

private def pw419 := cornerPower qLo qHi (38135095/33554432:ℚ) (12248536409332,12248536409352) (by decide +kernel)

private def pt99 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw417,pw418,pw419,pw418]⟩

private def gap30Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw402.cert.values.hi

private theorem gap30 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap30Cap:ℝ) :=
  momentBlendGap_rational_separated pw402 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_110111 : Fin 3 → ℚ := ![(10474287/16777216:ℚ), (714335/1048576:ℚ), (231495/2097152:ℚ)]

private def mixed_110111 : ℚ := (-633957/1048576:ℚ)

private def form_110111 : CornerBilinear := cornerBilinearOf 0 shift_110111 mixed_110111

private theorem check_110111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_110111) (cross:=mixed_110111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_110111) (ps:=profiles) box_110111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt96 pt95 pt98 pt99 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw67,pw257,pw173,pw28] (by decide +kernel) (gx:=gap24Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_11011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11011 :=
  adaptiveCornerCheck_split box_11011 true check_110110 check_110111

private theorem check_1101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_split box_1101 false check_11010 check_11011

private theorem check_110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 true check_1100 check_1101

private def box_111 : RayRectangle := box_11.half false true

private def box_1110 : RayRectangle := box_111.half true false

private def box_11100 : RayRectangle := box_1110.half true false

private def pw420 := cornerPower qLo qHi (12096877/16777216:ℚ) (5954720976075,5954720976099) (by decide +kernel)

private def pw421 := cornerPower qLo qHi (8874643/16777216:ℚ) (3644588491491,3644588491519) (by decide +kernel)

private def pw422 := cornerPower qLo qHi (21457555/16777216:ℚ) (14769630458771,14769630458812) (by decide +kernel)

private def pt100 : CornerPoint qLo qHi := ⟨pw0,pw13,![pw420,pw421,pw421,pw422]⟩

private def pw423 := cornerPower (2-qHi) (2-qLo) (32/45:ℚ) (8680575036273,8680575036307) (by decide +kernel)

private def shift_11100 : Fin 3 → ℚ := ![(1630583/2097152:ℚ), (37031/2097152:ℚ), (580227/1048576:ℚ)]

private def mixed_11100 : ℚ := (-1053419/2097152:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 0 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt71 pt87 pt73 pt100 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw402,pw85,pw28,pw423] (by decide +kernel) (gx:=gap26Cap) (gy:=gap13Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap13) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half true true

private def pw424 := cornerPower qLo qHi (28067123/33554432:ℚ) (7534995514022,7534995514039) (by decide +kernel)

private def pw425 := cornerPower qLo qHi (22264525/33554432:ℚ) (5219878507689,5219878507714) (by decide +kernel)

private def pw426 := cornerPower qLo qHi (39041741/33554432:ℚ) (12713282549330,12713282549353) (by decide +kernel)

private def pt101 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw424,pw425,pw425,pw426]⟩

private def shift_11101 : Fin 3 → ℚ := ![(15437129/16777216:ℚ), (-1101541/8388608:ℚ), (-71557/4194304:ℚ)]

private def mixed_11101 : ℚ := (98123/1048576:ℚ)

private def form_11101 : CornerBilinear := cornerBilinearOf 0 shift_11101 mixed_11101

private theorem check_11101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11101) (cross:=mixed_11101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11101) (ps:=profiles) box_11101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt87 pt94 pt100 pt101 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw86,pw15,pw50,pw173] (by decide +kernel) (gx:=gap26Cap) (gy:=gap24Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap26) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap24) hp (by decide +kernel) hx hy)

private theorem check_1110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 true check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half true true

private def box_11110 : RayRectangle := box_1111.half false false

private def box_111100 : RayRectangle := box_11110.half true false

private def box_1111000 : RayRectangle := box_111100.half true false

private def box_11110000 : RayRectangle := box_1111000.half false false

private def pw427 := cornerPower qLo qHi (5/8:ℚ) (4747636738191,4747636738218) (by decide +kernel)

private def pw428 := cornerPower qLo qHi (10738075/16777216:ℚ) (4929973993540,4929973993567) (by decide +kernel)

private def pw429 := cornerPower qLo qHi (8136293/16777216:ℚ) (3175827314686,3175827314713) (by decide +kernel)

private def pw430 := cornerPower qLo qHi (16524901/16777216:ℚ) (9762685857268,9762685857273) (by decide +kernel)

private def pw431 := cornerPower qLo qHi (14427749/16777216:ℚ) (7873197909921,7873197909937) (by decide +kernel)

private def pt102 : CornerPoint qLo qHi := ⟨pw3,pw427,![pw428,pw429,pw430,pw431]⟩

private def pw432 := cornerPower qLo qHi (20969195/33554432:ℚ) (4746802528100,4746802528127) (by decide +kernel)

private def pw433 := cornerPower qLo qHi (16779541/33554432:ℚ) (3334065514239,3334065514267) (by decide +kernel)

private def pw434 := cornerPower qLo qHi (29362453/33554432:ℚ) (8093557296466,8093557296480) (by decide +kernel)

private def pw435 := cornerPower qLo qHi (33556757/33554432:ℚ) (10001098249105,10001098249108) (by decide +kernel)

private def pt103 : CornerPoint qLo qHi := ⟨pw427,pw3,![pw432,pw433,pw434,pw435]⟩

private def pw436 := cornerPower qLo qHi (22960289/33554432:ℚ) (5480771557434,5480771557460) (by decide +kernel)

private def pw437 := cornerPower qLo qHi (18982751/33554432:ℚ) (4054104632487,4054104632515) (by decide +kernel)

private def pw438 := cornerPower qLo qHi (31565663/33554432:ℚ) (9077015103851,9077015103860) (by decide +kernel)

private def pt104 : CornerPoint qLo qHi := ⟨pw427,pw427,![pw436,pw437,pw438,pw438]⟩

private def gap31Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) pw14.cert.values.hi

private theorem gap31 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (gap31Cap:ℝ) :=
  momentBlendGap_rational_separated pw14 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110000 : Fin 3 → ℚ := ![(12041421/8388608:ℚ), (-1964937/2097152:ℚ), (-617973/524288:ℚ)]

private def mixed_11110000 : ℚ := (257795/131072:ℚ)

private def form_11110000 : CornerBilinear := cornerBilinearOf 0 shift_11110000 mixed_11110000

private theorem check_11110000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110000) (cross:=mixed_11110000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110000) (ps:=profiles) box_11110000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt94 pt102 pt103 pt104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw15,pw80,pw18,pw27] (by decide +kernel) (gx:=gap31Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private def box_11110001 : RayRectangle := box_1111000.half false true

private def pw439 := cornerPower qLo qHi (23197413/33554432:ℚ) (5570755880554,5570755880579) (by decide +kernel)

private def pw440 := cornerPower qLo qHi (18745627/33554432:ℚ) (3974132639016,3974132639043) (by decide +kernel)

private def pw441 := cornerPower qLo qHi (27134235/33554432:ℚ) (7141924385938,7141924385957) (by decide +kernel)

private def pw442 := cornerPower qLo qHi (35522843/33554432:ℚ) (10945616402591,10945616402601) (by decide +kernel)

private def pt105 : CornerPoint qLo qHi := ⟨pw404,pw3,![pw439,pw440,pw441,pw442]⟩

private def pw443 := cornerPower qLo qHi (24934501/33554432:ℚ) (6246264020246,6246264020269) (by decide +kernel)

private def pw444 := cornerPower qLo qHi (21202843/33554432:ℚ) (4830905500422,4830905500448) (by decide +kernel)

private def pw445 := cornerPower qLo qHi (29591451/33554432:ℚ) (8193830814800,8193830814814) (by decide +kernel)

private def pw446 := cornerPower qLo qHi (33785755/33554432:ℚ) (10109486833226,10109486833230) (by decide +kernel)

private def pt106 : CornerPoint qLo qHi := ⟨pw404,pw427,![pw443,pw444,pw445,pw446]⟩

private def gap32Cap : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) pw265.cert.values.hi

private theorem gap32 : MomentBlendGap criticalQ ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap32Cap:ℝ) :=
  momentBlendGap_rational_separated pw265 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11110001 : Fin 3 → ℚ := ![(19993607/16777216:ℚ), (-573545/1048576:ℚ), (-290993/524288:ℚ)]

private def mixed_11110001 : ℚ := (127003/131072:ℚ)

private def form_11110001 : CornerBilinear := cornerBilinearOf 0 shift_11110001 mixed_11110001

private theorem check_11110001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110001) (cross:=mixed_11110001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110001) (ps:=profiles) box_11110001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt103 pt104 pt105 pt106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw402,pw257,pw17,pw40] (by decide +kernel) (gx:=gap32Cap) (gy:=gap31Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) hp (by decide +kernel) hx hy)

private theorem check_1111000 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111000 :=
  adaptiveCornerCheck_split box_1111000 false check_11110000 check_11110001

private def box_1111001 : RayRectangle := box_111100.half true true

private def box_11110010 : RayRectangle := box_1111001.half false false

private def pw447 := cornerPower qLo qHi (12676211/16777216:ℚ) (6413008612346,6413008612369) (by decide +kernel)

private def pw448 := cornerPower qLo qHi (10392461/16777216:ℚ) (4680857652929,4680857652956) (by decide +kernel)

private def pw449 := cornerPower qLo qHi (16683917/16777216:ℚ) (9912002854944,9912002854947) (by decide +kernel)

private def pw450 := cornerPower qLo qHi (14586765/16777216:ℚ) (8011175331251,8011175331266) (by decide +kernel)

private def pt107 : CornerPoint qLo qHi := ⟨pw427,pw404,![pw447,pw448,pw449,pw450]⟩

private def shift_11110010 : Fin 3 → ℚ := ![(15854737/16777216:ℚ), (81723/2097152:ℚ), (-826271/2097152:ℚ)]

private def mixed_11110010 : ℚ := (53129/131072:ℚ)

private def form_11110010 : CornerBilinear := cornerBilinearOf 0 shift_11110010 mixed_11110010

private theorem check_11110010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110010) (cross:=mixed_11110010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110010) (ps:=profiles) box_11110010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt102 pt98 pt104 pt107 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw174,pw265,pw40,pw17] (by decide +kernel) (gx:=gap31Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private def box_11110011 : RayRectangle := box_1111001.half false true

private def pw451 := cornerPower qLo qHi (26904619/33554432:ℚ) (7046372049763,7046372049782) (by decide +kernel)

private def pw452 := cornerPower qLo qHi (23427029/33554432:ℚ) (5658405392364,5658405392389) (by decide +kernel)

private def pw453 := cornerPower qLo qHi (31815637/33554432:ℚ) (9191209720616,9191209720625) (by decide +kernel)

private def pt108 : CornerPoint qLo qHi := ⟨pw404,pw404,![pw451,pw452,pw453,pw453]⟩

private def shift_11110011 : Fin 3 → ℚ := ![(26199027/16777216:ℚ), (-1987135/2097152:ℚ), (-37579/32768:ℚ)]

private def mixed_11110011 : ℚ := (422015/262144:ℚ)

private def form_11110011 : CornerBilinear := cornerBilinearOf 0 shift_11110011 mixed_11110011

private theorem check_11110011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110011) (cross:=mixed_11110011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110011) (ps:=profiles) box_11110011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt104 pt107 pt106 pt108 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw28,pw60,pw18,pw27] (by decide +kernel) (gx:=gap32Cap) (gy:=gap32Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) hp (by decide +kernel) hx hy)

private theorem check_1111001 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111001 :=
  adaptiveCornerCheck_split box_1111001 false check_11110010 check_11110011

private theorem check_111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111100 :=
  adaptiveCornerCheck_split box_111100 true check_1111000 check_1111001

private def box_111101 : RayRectangle := box_11110.half true true

private def box_1111010 : RayRectangle := box_111101.half false false

private def pw454 := cornerPower qLo qHi (30869777/33554432:ℚ) (8761901468507,8761901468518) (by decide +kernel)

private def pw455 := cornerPower qLo qHi (23656175/33554432:ℚ) (5746377929450,5746377929474) (by decide +kernel)

private def pw456 := cornerPower qLo qHi (36239087/33554432:ℚ) (11297467633687,11297467633699) (by decide +kernel)

private def pt109 : CornerPoint qLo qHi := ⟨pw427,pw0,![pw454,pw455,pw456,pw455]⟩

private def shift_1111010 : Fin 3 → ℚ := ![(7094359/16777216:ℚ), (568413/524288:ℚ), (9903/32768:ℚ)]

private def mixed_1111010 : ℚ := (-518127/524288:ℚ)

private def form_1111010 : CornerBilinear := cornerBilinearOf 0 shift_1111010 mixed_1111010

private theorem check_1111010 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111010) (cross:=mixed_1111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111010) (ps:=profiles) box_1111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt98 pt99 pt107 pt109 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw60,pw280,pw67] (by decide +kernel) (gx:=gap31Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap31) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private def box_1111011 : RayRectangle := box_111101.half false true

private def pw457 := cornerPower qLo qHi (32244381/33554432:ℚ) (9388295059885,9388295059892) (by decide +kernel)

private def pw458 := cornerPower qLo qHi (26475875/33554432:ℚ) (6869229729349,6869229729369) (by decide +kernel)

private def pw459 := cornerPower qLo qHi (34864483/33554432:ℚ) (10625838646077,10625838646085) (by decide +kernel)

private def pt110 : CornerPoint qLo qHi := ⟨pw404,pw0,![pw457,pw458,pw459,pw458]⟩

private def shift_1111011 : Fin 3 → ℚ := ![(18401739/16777216:ℚ), (761/131072:ℚ), (-276377/524288:ℚ)]

private def mixed_1111011 : ℚ := (177593/524288:ℚ)

private def form_1111011 : CornerBilinear := cornerBilinearOf 0 shift_1111011 mixed_1111011

private theorem check_1111011 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111011) (cross:=mixed_1111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111011) (ps:=profiles) box_1111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt107 pt109 pt108 pt110 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw17,pw28,pw41,pw17] (by decide +kernel) (gx:=gap32Cap) (gy:=gap30Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap32) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) hp (by decide +kernel) hx hy)

private theorem check_111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111101 :=
  adaptiveCornerCheck_split box_111101 false check_1111010 check_1111011

private theorem check_11110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_split box_11110 true check_111100 check_111101

private def box_11111 : RayRectangle := box_1111.half false true

private def box_111110 : RayRectangle := box_11111.half true false

private def pw460 := cornerPower qLo qHi (31063655/33554432:ℚ) (8849280804993,8849280805003) (by decide +kernel)

private def pw461 := cornerPower qLo qHi (27656601/33554432:ℚ) (7361065371293,7361065371311) (by decide +kernel)

private def pw462 := cornerPower qLo qHi (36045209/33554432:ℚ) (11201820761020,11201820761031) (by decide +kernel)

private def pt111 : CornerPoint qLo qHi := ⟨pw0,pw404,![pw460,pw461,pw461,pw462]⟩

private def shift_111110 : Fin 3 → ℚ := ![(19867389/16777216:ℚ), (-1048377/2097152:ℚ), (-411231/1048576:ℚ)]

private def mixed_111110 : ℚ := (355337/524288:ℚ)

private def form_111110 : CornerBilinear := cornerBilinearOf 0 shift_111110 mixed_111110

private theorem check_111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111110) (cross:=mixed_111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111110) (ps:=profiles) box_111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt105 pt108 pt101 pt111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw86,pw17,pw308] (by decide +kernel) (gx:=gap30Cap) (gy:=gap29Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap30) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap29) hp (by decide +kernel) hx hy)

private def box_111111 : RayRectangle := box_11111.half true true

private def box_1111110 : RayRectangle := box_111111.half false false

private def box_11111100 : RayRectangle := box_1111110.half true false

private def pw463 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw464 := cornerPower qLo qHi (29180453/33554432:ℚ) (8014188689169,8014188689184) (by decide +kernel)

private def pw465 := cornerPower qLo qHi (25345499/33554432:ℚ) (6410233241627,6410233241649) (by decide +kernel)

private def pw466 := cornerPower qLo qHi (33734107/33554432:ℚ) (10085003320966,10085003320970) (by decide +kernel)

private def pw467 := cornerPower qLo qHi (29539803/33554432:ℚ) (8171175431231,8171175431246) (by decide +kernel)

private def pt112 : CornerPoint qLo qHi := ⟨pw404,pw463,![pw464,pw465,pw466,pw467]⟩

private def pw468 := cornerPower qLo qHi (28915103/33554432:ℚ) (7898989998270,7898989998285) (by decide +kernel)

private def pw469 := cornerPower qLo qHi (25610849/33554432:ℚ) (6516926497427,6516926497449) (by decide +kernel)

private def pw470 := cornerPower qLo qHi (29805153/33554432:ℚ) (8287816942765,8287816942779) (by decide +kernel)

private def pw471 := cornerPower qLo qHi (33999457/33554432:ℚ) (10211024005707,10211024005712) (by decide +kernel)

private def pt113 : CornerPoint qLo qHi := ⟨pw463,pw404,![pw468,pw469,pw470,pw471]⟩

private def pw472 := cornerPower qLo qHi (7703895/8388608:ℚ) (8737532564881,8737532564892) (by decide +kernel)

private def pw473 := cornerPower qLo qHi (6976169/8388608:ℚ) (7465990700096,7465990700114) (by decide +kernel)

private def pw474 := cornerPower qLo qHi (8024745/8388608:ℚ) (9321284145453,9321284145461) (by decide +kernel)

private def pt114 : CornerPoint qLo qHi := ⟨pw463,pw463,![pw472,pw473,pw474,pw474]⟩

private def gap33Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw402.cert.values.hi

private theorem gap33 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap33Cap:ℝ) :=
  momentBlendGap_rational_separated pw402 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111100 : Fin 3 → ℚ := ![(29103357/16777216:ℚ), (-1082737/1048576:ℚ), (-303853/262144:ℚ)]

private def mixed_11111100 : ℚ := (375357/262144:ℚ)

private def form_11111100 : CornerBilinear := cornerBilinearOf 0 shift_11111100 mixed_11111100

private theorem check_11111100 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111100) (cross:=mixed_11111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111100) (ps:=profiles) box_11111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt108 pt112 pt113 pt114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw50,pw86,pw27,pw27] (by decide +kernel) (gx:=gap33Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_11111101 : RayRectangle := box_1111110.half true true

private def pw475 := cornerPower qLo qHi (4121665/4194304:ℚ) (9726902215511,9726902215516) (by decide +kernel)

private def pw476 := cornerPower qLo qHi (3742655/4194304:ℚ) (8347873944508,8347873944521) (by decide +kernel)

private def pw477 := cornerPower qLo qHi (4266943/4194304:ℚ) (10275878607169,10275878607174) (by decide +kernel)

private def pt115 : CornerPoint qLo qHi := ⟨pw463,pw0,![pw475,pw476,pw477,pw476]⟩

private def gap34Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw67.cert.values.hi

private theorem gap34 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap34Cap:ℝ) :=
  momentBlendGap_rational_separated pw67 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_11111101 : Fin 3 → ℚ := ![(56914917/16777216:ℚ), (-5881291/2097152:ℚ), (-100061/32768:ℚ)]

private def mixed_11111101 : ℚ := (226547/65536:ℚ)

private def form_11111101 : CornerBilinear := cornerBilinearOf 0 shift_11111101 mixed_11111101

private theorem check_11111101 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111101) (cross:=mixed_11111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111101) (ps:=profiles) box_11111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt112 pt110 pt114 pt115 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw100,pw40,pw17] (by decide +kernel) (gx:=gap33Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_split box_1111110 true check_11111100 check_11111101

private def box_1111111 : RayRectangle := box_111111.half false true

private def box_11111110 : RayRectangle := box_1111111.half true false

private def pw478 := cornerPower qLo qHi (32891037/33554432:ℚ) (9688458639594,9688458639599) (by decide +kernel)

private def pw479 := cornerPower qLo qHi (30023523/33554432:ℚ) (8384264108646,8384264108659) (by decide +kernel)

private def pw480 := cornerPower qLo qHi (34217827/33554432:ℚ) (10315165458388,10315165458393) (by decide +kernel)

private def pt116 : CornerPoint qLo qHi := ⟨pw0,pw463,![pw478,pw479,pw479,pw480]⟩

private def shift_11111110 : Fin 3 → ℚ := ![(17374829/16777216:ℚ), (-244985/1048576:ℚ), (-157495/1048576:ℚ)]

private def mixed_11111110 : ℚ := (73095/262144:ℚ)

private def form_11111110 : CornerBilinear := cornerBilinearOf 0 shift_11111110 mixed_11111110

private theorem check_11111110 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111110) (cross:=mixed_11111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111110) (ps:=profiles) box_11111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt113 pt114 pt111 pt116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw18,pw100,pw17,pw41] (by decide +kernel) (gx:=gap34Cap) (gy:=gap33Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap33) hp (by decide +kernel) hx hy)

private def box_11111111 : RayRectangle := box_1111111.half true true

private def pw481 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw482 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt117 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw481,pw482,pw482,pw482]⟩

private def shift_11111111 : Fin 3 → ℚ := ![(8154215/4194304:ℚ), (-602535/524288:ℚ), (-2492423/2097152:ℚ)]

private def mixed_11111111 : ℚ := (347405/262144:ℚ)

private def form_11111111 : CornerBilinear := cornerBilinearOf 0 shift_11111111 mixed_11111111

private theorem check_11111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11111111) (cross:=mixed_11111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11111111) (ps:=profiles) box_11111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt114 pt115 pt116 pt117 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw40,pw17,pw27,pw27] (by decide +kernel) (gx:=gap34Cap) (gy:=gap34Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap34) hp (by decide +kernel) hx hy)

private theorem check_1111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_split box_1111111 true check_11111110 check_11111111

private theorem check_111111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 false check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 true check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 false check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 true check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 false check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 0 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 true check_10 check_11

private theorem check_root : AdaptiveCornerCheck 0 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root false check_0 check_1

def weights : Fin 12 → Fin 4 → ℚ := ![![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)], ![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (249/640:ℚ), (339/3200:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)], ![(49/100:ℚ), (1197/3200:ℚ), (339/3200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)]]

def coeffs : Fin 12 → Fin 3 → ℚ := ![![(185897277/1000000000:ℚ), (20453703/50000000:ℚ), (405028663/1000000000:ℚ)], ![(185585407/1000000000:ℚ), (401624173/1000000000:ℚ), (20639521/50000000:ℚ)], ![(35675931/200000000:ℚ), (204122297/500000000:ℚ), (413375751/1000000000:ℚ)], ![(26782007/200000000:ℚ), (81506607/200000000:ℚ), (45855693/100000000:ℚ)], ![(121566099/1000000000:ℚ), (109951207/250000000:ℚ), (438629073/1000000000:ℚ)], ![(6095813/50000000:ℚ), (209719753/500000000:ℚ), (229322117/500000000:ℚ)], ![(22316037/125000000:ℚ), (408312751/1000000000:ℚ), (413158953/1000000000:ℚ)], ![(85107043/500000000:ℚ), (207677881/500000000:ℚ), (51803769/125000000:ℚ)], ![(170184099/1000000000:ℚ), (198606813/500000000:ℚ), (17304091/40000000:ℚ)], ![(134200747/1000000000:ℚ), (397139053/1000000000:ℚ), (2343301/5000000:ℚ)], ![(21465637/200000000:ℚ), (111829717/250000000:ℚ), (445352947/1000000000:ℚ)], ![(10738561/100000000:ℚ), (423072577/1000000000:ℚ), (469541813/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 12, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamLowStrip11100Chart0
end

section
open HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

set_option linter.unusedVariables false

namespace HlawkaSeamLowStrip111010Chart2

private def qLo : ℚ := (780239/492276:ℚ)

private def qHi : ℚ := (301994/190537:ℚ)

private def cornerPower (lo hi x : ℚ) (b : ℕ × ℕ)
    (h : (powerIntervalFromScaled x b).Valid x lo hi) : CubePower lo hi :=
  ⟨x,powerIntervalFromScaled x b,h⟩

private def rayProfiles : List RayProfile := [
  ⟨![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)],![(45444527/250000000:ℚ), (25687319/62500000:ℚ), (101806197/250000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)],![(184421349/1000000000:ℚ), (360387363/1000000000:ℚ), (56898911/125000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (357/6400:ℚ)],![(19661887/125000000:ℚ), (410980353/1000000000:ℚ), (431724551/1000000000:ℚ)]⟩,
  ⟨![(19/40:ℚ), (93/256:ℚ), (843/6400:ℚ), (3/100:ℚ)],![(79095063/500000000:ℚ), (385177791/1000000000:ℚ), (456632083/1000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)],![(84651159/500000000:ℚ), (99106103/250000000:ℚ), (43427327/100000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)],![(169294463/1000000000:ℚ), (180119251/500000000:ℚ), (94093407/200000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (339/3200:ℚ), (261/6400:ℚ)],![(71999/500000:ℚ), (198371051/500000000:ℚ), (229629949/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (93/256:ℚ), (747/6400:ℚ), (3/100:ℚ)],![(72018649/500000000:ℚ), (77044531/200000000:ℚ), (470740047/1000000000:ℚ)]⟩
]

private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)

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

private def pw1 := cornerPower qLo qHi (263149/8388608:ℚ) (41402600523,41402600528) (by decide +kernel)

private def pw2 := cornerPower qLo qHi (16514067/8388608:ℚ) (29257629373712,29257629373926) (by decide +kernel)

private def pt0 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw1,pw1,pw1,pw2]⟩

private def pw3 := cornerPower qLo qHi (0:ℚ) (0,0) (by decide +kernel)

private def pw4 := cornerPower qLo qHi (5955319/33554432:ℚ) (645563622595,645563622610) (by decide +kernel)

private def pw5 := cornerPower qLo qHi (27599113/33554432:ℚ) (7336828649881,7336828649899) (by decide +kernel)

private def pw6 := cornerPower qLo qHi (39509751/33554432:ℚ) (12955675595932,12955675595958) (by decide +kernel)

private def pt1 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw4,pw5,pw4,pw6]⟩

private def pw7 := cornerPower qLo qHi (3611887/33554432:ℚ) (292234413370,292234413380) (by decide +kernel)

private def pw8 := cornerPower qLo qHi (63496977/33554432:ℚ) (27481448384552,27481448384742) (by decide +kernel)

private def pt2 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw7,pw7,pw8,pw7]⟩

private def pw9 := cornerPower qLo qHi (11295023/16777216:ℚ) (5341355613548,5341355613574) (by decide +kernel)

private def pw10 := cornerPower qLo qHi (5482193/16777216:ℚ) (1698555645785,1698555645808) (by decide +kernel)

private def pw11 := cornerPower qLo qHi (22259409/16777216:ℚ) (15653932717612,15653932717663) (by decide +kernel)

private def pt3 : CornerPoint qLo qHi := ⟨pw0,pw3,![pw9,pw10,pw11,pw10]⟩

private def gap0Cap : ℚ := 4*(pw0.cert.values.hi)

private theorem gap0 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((1:ℚ):ℝ) (gap0Cap:ℝ) :=
  momentBlendGap_rational_uniform pw0 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw12 := cornerPower qLo qHi (1/2:ℚ) (3333333333331,3333333333358) (by decide +kernel)

private def gap1Cap : ℚ := 4*(pw12.cert.values.hi)

private theorem gap1 : MomentBlendGap criticalQ ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (gap1Cap:ℝ) :=
  momentBlendGap_rational_uniform pw12 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw13 := cornerPower (2-qHi) (2-qLo) (16/11:ℚ) (11682557590820,11682557590870) (by decide +kernel)

private def pw14 := cornerPower (2-qHi) (2-qLo) (32/27:ℚ) (10730600979586,10730600979609) (by decide +kernel)

private def pw15 := cornerPower (2-qHi) (2-qLo) (32/61:ℚ) (7650940999994,7650941000050) (by decide +kernel)

private def pw16 := cornerPower (2-qHi) (2-qLo) (32/63:ℚ) (7549181744902,7549181744960) (by decide +kernel)

private def shift_0 : Fin 3 → ℚ := ![(16919705/33554432:ℚ), (3784179/16777216:ℚ), (5009067/33554432:ℚ)]

private def mixed_0 : ℚ := (-2992561/8388608:ℚ)

private def form_0 : CornerBilinear := cornerBilinearOf 2 shift_0 mixed_0

private theorem check_0 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_0 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_0) (cross:=mixed_0)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_0) (ps:=profiles) box_0 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt0 pt1 pt2 pt3 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw13,pw14,pw15,pw16] (by decide +kernel) (gx:=gap0Cap) (gy:=gap1Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap0) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) hp (by decide +kernel) hx hy)

private def box_1 : RayRectangle := box_root.half true true

private def box_10 : RayRectangle := box_1.half false false

private def box_100 : RayRectangle := box_10.half true false

private def pw17 := cornerPower qLo qHi (3261835/8388608:ℚ) (2237711753710,2237711753735) (by decide +kernel)

private def pw18 := cornerPower qLo qHi (9321077/8388608:ℚ) (11818260351161,11818260351177) (by decide +kernel)

private def pw19 := cornerPower qLo qHi (7456139/8388608:ℚ) (8296369959971,8296369959984) (by decide +kernel)

private def pt4 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw17,pw18,pw17,pw19]⟩

private def pw20 := cornerPower qLo qHi (13559111/33554432:ℚ) (2378415113554,2378415113580) (by decide +kernel)

private def pw21 := cornerPower qLo qHi (19995321/33554432:ℚ) (4402165193880,4402165193908) (by decide +kernel)

private def pt5 : CornerPoint qLo qHi := ⟨pw3,pw3,![pw20,pw21,pw21,pw20]⟩

private def pw22 := cornerPower qLo qHi (10193839/16777216:ℚ) (4539859837465,4539859837492) (by decide +kernel)

private def pw23 := cornerPower qLo qHi (14971985/16777216:ℚ) (8349080366707,8349080366720) (by decide +kernel)

private def pw24 := cornerPower qLo qHi (6583377/16777216:ℚ) (2270259126996,2270259127022) (by decide +kernel)

private def pw25 := cornerPower qLo qHi (1805231/16777216:ℚ) (292051695536,292051695546) (by decide +kernel)

private def pt6 : CornerPoint qLo qHi := ⟨pw3,pw12,![pw22,pw23,pw24,pw25]⟩

private def pw26 := cornerPower qLo qHi (1/4:ℚ) (1111111111109,1111111111128) (by decide +kernel)

private def gap2Cap : ℚ := 4*(pw26.cert.values.hi)

private theorem gap2 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap2Cap:ℝ) :=
  momentBlendGap_rational_uniform pw26 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw27 := cornerPower (2-qHi) (2-qLo) (8/5:ℚ) (12153950049772,12153950049836) (by decide +kernel)

private def pw28 := cornerPower (2-qHi) (2-qLo) (8/9:ℚ) (9522912305044,9522912305059) (by decide +kernel)

private def pw29 := cornerPower (2-qHi) (2-qLo) (16/19:ℚ) (9311598671857,9311598671877) (by decide +kernel)

private def shift_100 : Fin 3 → ℚ := ![(573339/1048576:ℚ), (1560041/8388608:ℚ), (3218105/16777216:ℚ)]

private def mixed_100 : ℚ := (131727/4194304:ℚ)

private def form_100 : CornerBilinear := cornerBilinearOf 2 shift_100 mixed_100

private theorem check_100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_100) (cross:=mixed_100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_100) (ps:=profiles) box_100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt1 pt4 pt5 pt6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw27,pw28,pw27,pw29] (by decide +kernel) (gx:=gap1Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private def box_101 : RayRectangle := box_10.half true true

private def pw30 := cornerPower qLo qHi (4647619/8388608:ℚ) (3922125597687,3922125597715) (by decide +kernel)

private def pw31 := cornerPower qLo qHi (12129597/8388608:ℚ) (17940808135645,17940808135719) (by decide +kernel)

private def pt7 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw30,pw31,pw30,pw30]⟩

private def pw32 := cornerPower qLo qHi (1828595/2097152:ℚ) (8047761693062,8047761693077) (by decide +kernel)

private def pw33 := cornerPower qLo qHi (2365709/2097152:ℚ) (12104401688162,12104401688180) (by decide +kernel)

private def pw34 := cornerPower qLo qHi (268557/2097152:ℚ) (384833509845,384833509856) (by decide +kernel)

private def pt8 : CornerPoint qLo qHi := ⟨pw3,pw0,![pw32,pw33,pw34,pw34]⟩

private def pw35 := cornerPower (2-qHi) (2-qLo) (2:ℚ) (13333333333327,13333333333429) (by decide +kernel)

private def gap3Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) pw35.cert.values.hi

private theorem gap3 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (gap3Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw36 := cornerPower (2-qHi) (2-qLo) (8/7:ℚ) (10569850207057,10569850207075) (by decide +kernel)

private def pw37 := cornerPower (2-qHi) (2-qLo) (32/47:ℚ) (8525313722457,8525313722495) (by decide +kernel)

private def pw38 := cornerPower (2-qHi) (2-qLo) (16/9:ℚ) (12697216406738,12697216406818) (by decide +kernel)

private def pw39 := cornerPower (2-qHi) (2-qLo) (32/29:ℚ) (10417024247062,10417024247076) (by decide +kernel)

private def shift_101 : Fin 3 → ℚ := ![(199431/262144:ℚ), (-240617/4194304:ℚ), (1314845/4194304:ℚ)]

private def mixed_101 : ℚ := (-1663353/4194304:ℚ)

private def form_101 : CornerBilinear := cornerBilinearOf 2 shift_101 mixed_101

private theorem check_101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_101) (cross:=mixed_101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_101) (ps:=profiles) box_101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt4 pt7 pt6 pt8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw37,pw38,pw39] (by decide +kernel) (gx:=gap1Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap1) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private theorem check_10 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_10 :=
  adaptiveCornerCheck_split box_10 true check_100 check_101

private def box_11 : RayRectangle := box_1.half false true

private def box_110 : RayRectangle := box_11.half true false

private def box_1100 : RayRectangle := box_110.half false false

private def box_11000 : RayRectangle := box_1100.half true false

private def pw40 := cornerPower qLo qHi (2113349/4194304:ℚ) (3374229377511,3374229377539) (by decide +kernel)

private def pw41 := cornerPower qLo qHi (3129531/4194304:ℚ) (6286710244532,6286710244555) (by decide +kernel)

private def pw42 := cornerPower qLo qHi (2080955/4194304:ℚ) (3292621636279,3292621636306) (by decide +kernel)

private def pw43 := cornerPower qLo qHi (1064773/4194304:ℚ) (1138436393699,1138436393719) (by decide +kernel)

private def pt9 : CornerPoint qLo qHi := ⟨pw3,pw26,![pw40,pw41,pw42,pw43]⟩

private def pw44 := cornerPower qLo qHi (8907783/16777216:ℚ) (3666182980596,3666182980624) (by decide +kernel)

private def pw45 := cornerPower qLo qHi (7869433/16777216:ℚ) (3012323775947,3012323775975) (by decide +kernel)

private def pw46 := cornerPower qLo qHi (16258041/16777216:ℚ) (9513987943946,9513987943952) (by decide +kernel)

private def pw47 := cornerPower qLo qHi (519175/16777216:ℚ) (40517990149,40517990153) (by decide +kernel)

private def pt10 : CornerPoint qLo qHi := ⟨pw12,pw3,![pw44,pw45,pw46,pw47]⟩

private def pw48 := cornerPower qLo qHi (5438015/8388608:ℚ) (5030736879291,5030736879317) (by decide +kernel)

private def pw49 := cornerPower qLo qHi (5047745/8388608:ℚ) (4470634555580,4470634555608) (by decide +kernel)

private def pw50 := cornerPower qLo qHi (7144897/8388608:ℚ) (7754213203639,7754213203655) (by decide +kernel)

private def pw51 := cornerPower qLo qHi (853441/8388608:ℚ) (267238317477,267238317487) (by decide +kernel)

private def pt11 : CornerPoint qLo qHi := ⟨pw12,pw26,![pw48,pw49,pw50,pw51]⟩

private def pw52 := cornerPower qLo qHi (1/8:ℚ) (370370370368,370370370380) (by decide +kernel)

private def gap4Cap : ℚ := 4*(pw52.cert.values.hi)

private theorem gap4 : MomentBlendGap criticalQ ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (gap4Cap:ℝ) :=
  momentBlendGap_rational_uniform pw52 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo

private def pw53 := cornerPower (2-qHi) (2-qLo) (32/21:ℚ) (11910310769712,11910310769768) (by decide +kernel)

private def pw54 := cornerPower (2-qHi) (2-qLo) (4/3:ℚ) (11268192582103,11268192582140) (by decide +kernel)

private def pw55 := cornerPower (2-qHi) (2-qLo) (1:ℚ) (10000000000000,10000000000000) (by decide +kernel)

private def pw56 := cornerPower (2-qHi) (2-qLo) (32/13:ℚ) (14533339531334,14533339531476) (by decide +kernel)

private def shift_11000 : Fin 3 → ℚ := ![(4132153/8388608:ℚ), (846623/4194304:ℚ), (3218105/16777216:ℚ)]

private def mixed_11000 : ℚ := (-588813/2097152:ℚ)

private def form_11000 : CornerBilinear := cornerBilinearOf 2 shift_11000 mixed_11000

private theorem check_11000 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11000 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11000) (cross:=mixed_11000)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11000) (ps:=profiles) box_11000 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt5 pt9 pt10 pt11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw53,pw54,pw55,pw56] (by decide +kernel) (gx:=gap2Cap) (gy:=gap4Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) hp (by decide +kernel) hx hy)

private def box_11001 : RayRectangle := box_1100.half true true

private def pw57 := cornerPower qLo qHi (6407683/8388608:ℚ) (6524947309553,6524947309574) (by decide +kernel)

private def pw58 := cornerPower qLo qHi (6175229/8388608:ℚ) (6153774938236,6153774938260) (by decide +kernel)

private def pw59 := cornerPower qLo qHi (1980925/8388608:ℚ) (1015104716649,1015104716668) (by decide +kernel)

private def pt12 : CornerPoint qLo qHi := ⟨pw12,pw12,![pw57,pw58,pw58,pw59]⟩

private def pw60 := cornerPower (2-qHi) (2-qLo) (4:ℚ) (17777777777764,17777777778030) (by decide +kernel)

private def gap5Cap : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) pw60.cert.values.hi

private theorem gap5 : MomentBlendGap criticalQ ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (gap5Cap:ℝ) :=
  momentBlendGap_rational_separated pw60 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw61 := cornerPower (2-qHi) (2-qLo) (32/25:ℚ) (11078887635931,11078887635963) (by decide +kernel)

private def pw62 := cornerPower (2-qHi) (2-qLo) (32/9:ℚ) (16929621875645,16929621875877) (by decide +kernel)

private def shift_11001 : Fin 3 → ℚ := ![(1970563/4194304:ℚ), (356709/2097152:ℚ), (1675655/8388608:ℚ)]

private def mixed_11001 : ℚ := (-198893/1048576:ℚ)

private def form_11001 : CornerBilinear := cornerBilinearOf 2 shift_11001 mixed_11001

private theorem check_11001 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11001 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11001) (cross:=mixed_11001)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11001) (ps:=profiles) box_11001 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt9 pt6 pt11 pt12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw61,pw39,pw36,pw62] (by decide +kernel) (gx:=gap2Cap) (gy:=gap5Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) hp (by decide +kernel) hx hy)

private theorem check_1100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1100 :=
  adaptiveCornerCheck_split box_1100 true check_11000 check_11001

private def box_1101 : RayRectangle := box_110.half false true

private def pw63 := cornerPower qLo qHi (14904025/16777216:ℚ) (8289093759680,8289093759693) (by decide +kernel)

private def pw64 := cornerPower qLo qHi (10261799/16777216:ℚ) (4587924098257,4587924098284) (by decide +kernel)

private def pw65 := cornerPower qLo qHi (18650407/16777216:ℚ) (11826553978654,11826553978670) (by decide +kernel)

private def pt13 : CornerPoint qLo qHi := ⟨pw0,pw12,![pw63,pw64,pw65,pw64]⟩

private def pw66 := cornerPower (2-qHi) (2-qLo) (32/43:ℚ) (8845920258083,8845920258113) (by decide +kernel)

private def shift_1101 : Fin 3 → ℚ := ![(225883/524288:ℚ), (-2965/1048576:ℚ), (1868065/8388608:ℚ)]

private def mixed_1101 : ℚ := (298581/2097152:ℚ)

private def form_1101 : CornerBilinear := cornerBilinearOf 2 shift_1101 mixed_1101

private theorem check_1101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1101) (cross:=mixed_1101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1101) (ps:=profiles) box_1101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt10 pt12 pt3 pt13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw39,pw54,pw66,pw27] (by decide +kernel) (gx:=gap3Cap) (gy:=gap2Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap2) hp (by decide +kernel) hx hy)

private theorem check_110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_110 :=
  adaptiveCornerCheck_split box_110 false check_1100 check_1101

private def box_111 : RayRectangle := box_11.half true true

private def box_1110 : RayRectangle := box_111.half false false

private def box_11100 : RayRectangle := box_1110.half false false

private def pw67 := cornerPower qLo qHi (2933137/4194304:ℚ) (5672985166428,5672985166453) (by decide +kernel)

private def pw68 := cornerPower qLo qHi (3358319/4194304:ℚ) (7030576797294,7030576797314) (by decide +kernel)

private def pw69 := cornerPower qLo qHi (2309743/4194304:ℚ) (3884562985037,3884562985064) (by decide +kernel)

private def pw70 := cornerPower qLo qHi (212591/4194304:ℚ) (88570937915,88570937921) (by decide +kernel)

private def pt14 : CornerPoint qLo qHi := ⟨pw26,pw12,![pw67,pw68,pw69,pw70]⟩

private def pw71 := cornerPower qLo qHi (31503529/33554432:ℚ) (9048712507714,9048712507723) (by decide +kernel)

private def pw72 := cornerPower qLo qHi (35605335/33554432:ℚ) (10985930608829,10985930608838) (by decide +kernel)

private def pw73 := cornerPower qLo qHi (10439511/33554432:ℚ) (1571496739157,1571496739179) (by decide +kernel)

private def pt15 : CornerPoint qLo qHi := ⟨pw26,pw0,![pw71,pw72,pw73,pw73]⟩

private def pw74 := cornerPower (2-qHi) (2-qLo) (32/31:ℚ) (10132640982837,10132640982843) (by decide +kernel)

private def pw75 := cornerPower (2-qHi) (2-qLo) (32/37:ℚ) (9415234931445,9415234931463) (by decide +kernel)

private def pw76 := cornerPower (2-qHi) (2-qLo) (16/5:ℚ) (16205266733024,16205266733228) (by decide +kernel)

private def shift_11100 : Fin 3 → ℚ := ![(285477/4194304:ℚ), (-240617/4194304:ℚ), (1314845/4194304:ℚ)]

private def mixed_11100 : ℚ := (831409/2097152:ℚ)

private def form_11100 : CornerBilinear := cornerBilinearOf 2 shift_11100 mixed_11100

private theorem check_11100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11100) (cross:=mixed_11100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11100) (ps:=profiles) box_11100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt6 pt8 pt14 pt15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw74,pw75,pw38,pw76] (by decide +kernel) (gx:=gap4Cap) (gy:=gap3Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap4) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) hp (by decide +kernel) hx hy)

private def box_11101 : RayRectangle := box_1110.half false true

private def box_111010 : RayRectangle := box_11101.half true false

private def pw77 := cornerPower qLo qHi (3/4:ℚ) (6338358327432,6338358327455) (by decide +kernel)

private def pw78 := cornerPower qLo qHi (27276509/33554432:ℚ) (7201368277350,7201368277369) (by decide +kernel)

private def pw79 := cornerPower qLo qHi (31443747/33554432:ℚ) (9021512073099,9021512073108) (by decide +kernel)

private def pw80 := cornerPower qLo qHi (14666531/33554432:ℚ) (2693573533229,2693573533255) (by decide +kernel)

private def pw81 := cornerPower qLo qHi (6277923/33554432:ℚ) (701862525119,701862525134) (by decide +kernel)

private def pt16 : CornerPoint qLo qHi := ⟨pw26,pw77,![pw78,pw79,pw80,pw81]⟩

private def pw82 := cornerPower qLo qHi (14660867/16777216:ℚ) (8075775035279,8075775035293) (by decide +kernel)

private def pw83 := cornerPower qLo qHi (14699261/16777216:ℚ) (8109320924754,8109320924769) (by decide +kernel)

private def pw84 := cornerPower qLo qHi (10504957/16777216:ℚ) (4761420328423,4761420328449) (by decide +kernel)

private def pw85 := cornerPower qLo qHi (6310653/16777216:ℚ) (2123013008270,2123013008295) (by decide +kernel)

private def pt17 : CornerPoint qLo qHi := ⟨pw12,pw77,![pw82,pw83,pw84,pw85]⟩

private def gap6Cap : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) pw35.cert.values.hi

private theorem gap6 : MomentBlendGap criticalQ ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (gap6Cap:ℝ) :=
  momentBlendGap_rational_separated pw35 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw86 := cornerPower (2-qHi) (2-qLo) (16/15:ℚ) (10271478734561,10271478734571) (by decide +kernel)

private def shift_111010 : Fin 3 → ℚ := ![(893923/2097152:ℚ), (16405/262144:ℚ), (835351/4194304:ℚ)]

private def mixed_111010 : ℚ := (120411/1048576:ℚ)

private def form_111010 : CornerBilinear := cornerBilinearOf 2 shift_111010 mixed_111010

private theorem check_111010 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111010 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111010) (cross:=mixed_111010)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111010) (ps:=profiles) box_111010 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt14 pt16 pt12 pt17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw36,pw86,pw54,pw56] (by decide +kernel) (gx:=gap5Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_111011 : RayRectangle := box_11101.half true true

private def pw87 := cornerPower qLo qHi (16439335/16777216:ℚ) (9682685491344,9682685491349) (by decide +kernel)

private def pw88 := cornerPower qLo qHi (17115097/16777216:ℚ) (10321074989570,10321074989575) (by decide +kernel)

private def pw89 := cornerPower qLo qHi (8726489/16777216:ℚ) (3548626488571,3548626488598) (by decide +kernel)

private def pt18 : CornerPoint qLo qHi := ⟨pw12,pw0,![pw87,pw88,pw89,pw89]⟩

private def gap7Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) pw54.cert.values.hi

private theorem gap7 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (gap7Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw90 := cornerPower (2-qHi) (2-qLo) (16/17:ℚ) (9751524205490,9751524205499) (by decide +kernel)

private def pw91 := cornerPower (2-qHi) (2-qLo) (32/17:ℚ) (13002032273991,13002032274081) (by decide +kernel)

private def shift_111011 : Fin 3 → ℚ := ![(138827/4194304:ℚ), (-43925/262144:ℚ), (1559311/4194304:ℚ)]

private def mixed_111011 : ℚ := (167521/262144:ℚ)

private def form_111011 : CornerBilinear := cornerBilinearOf 2 shift_111011 mixed_111011

private theorem check_111011 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111011 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_111011) (cross:=mixed_111011)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_111011) (ps:=profiles) box_111011 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt16 pt15 pt17 pt18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw90,pw53,pw91] (by decide +kernel) (gx:=gap5Cap) (gy:=gap7Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap5) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) hp (by decide +kernel) hx hy)

private theorem check_11101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11101 :=
  adaptiveCornerCheck_split box_11101 true check_111010 check_111011

private theorem check_1110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1110 :=
  adaptiveCornerCheck_split box_1110 false check_11100 check_11101

private def box_1111 : RayRectangle := box_111.half false true

private def box_11110 : RayRectangle := box_1111.half true false

private def pw92 := cornerPower qLo qHi (8293737/8388608:ℚ) (9821342456988,9821342456993) (by decide +kernel)

private def pw93 := cornerPower qLo qHi (6386327/8388608:ℚ) (6490513018917,6490513018939) (by decide +kernel)

private def pw94 := cornerPower qLo qHi (8483479/8388608:ℚ) (10179843412489,10179843412493) (by decide +kernel)

private def pt19 : CornerPoint qLo qHi := ⟨pw0,pw77,![pw92,pw93,pw94,pw93]⟩

private def shift_11110 : Fin 3 → ℚ := ![(1781541/4194304:ℚ), (89599/2097152:ℚ), (1677007/8388608:ℚ)]

private def mixed_11110 : ℚ := (40513/262144:ℚ)

private def form_11110 : CornerBilinear := cornerBilinearOf 2 shift_11110 mixed_11110

private theorem check_11110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_11110) (cross:=mixed_11110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_11110) (ps:=profiles) box_11110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt12 pt17 pt13 pt19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw39,pw28,pw61] (by decide +kernel) (gx:=gap3Cap) (gy:=gap6Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap3) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) hp (by decide +kernel) hx hy)

private def box_11111 : RayRectangle := box_1111.half true true

private def box_111110 : RayRectangle := box_11111.half false false

private def box_1111100 : RayRectangle := box_111110.half true false

private def pw95 := cornerPower qLo qHi (7/8:ℚ) (8092541564778,8092541564792) (by decide +kernel)

private def pw96 := cornerPower qLo qHi (31444767/33554432:ℚ) (9021975913235,9021975913244) (by decide +kernel)

private def pw97 := cornerPower qLo qHi (31469793/33554432:ℚ) (9033359124211,9033359124220) (by decide +kernel)

private def pw98 := cornerPower qLo qHi (18886881/33554432:ℚ) (4021700896622,4021700896650) (by decide +kernel)

private def pw99 := cornerPower qLo qHi (14692577/33554432:ℚ) (2701159080567,2701159080594) (by decide +kernel)

private def pt20 : CornerPoint qLo qHi := ⟨pw12,pw95,![pw96,pw97,pw98,pw99]⟩

private def pw100 := cornerPower qLo qHi (15557003/16777216:ℚ) (8872025929071,8872025929081) (by decide +kernel)

private def pw101 := cornerPower qLo qHi (13803125/16777216:ℚ) (7339835977792,7339835977811) (by decide +kernel)

private def pw102 := cornerPower qLo qHi (9608821/16777216:ℚ) (4133901792650,4133901792677) (by decide +kernel)

private def pt21 : CornerPoint qLo qHi := ⟨pw77,pw77,![pw100,pw101,pw101,pw102]⟩

private def pw103 := cornerPower qLo qHi (4116589/4194304:ℚ) (9707922662696,9707922662701) (by decide +kernel)

private def pw104 := cornerPower qLo qHi (3747731/4194304:ℚ) (8365825781714,8365825781727) (by decide +kernel)

private def pw105 := cornerPower qLo qHi (3223443/4194304:ℚ) (6588332832481,6588332832502) (by decide +kernel)

private def pw106 := cornerPower qLo qHi (2699155/4194304:ℚ) (4972643583204,4972643583231) (by decide +kernel)

private def pt22 : CornerPoint qLo qHi := ⟨pw77,pw95,![pw103,pw104,pw105,pw106]⟩

private def pw107 := cornerPower qLo qHi (1/16:ℚ) (123456790122,123456790128) (by decide +kernel)

private def gap8Cap : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) pw54.cert.values.hi

private theorem gap8 : MomentBlendGap criticalQ ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (gap8Cap:ℝ) :=
  momentBlendGap_rational_separated pw54 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def shift_1111100 : Fin 3 → ℚ := ![(288035/2097152:ℚ), (-634535/2097152:ℚ), (1857537/4194304:ℚ)]

private def mixed_1111100 : ℚ := (304327/524288:ℚ)

private def form_1111100 : CornerBilinear := cornerBilinearOf 2 shift_1111100 mixed_1111100

private theorem check_1111100 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111100 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111100) (cross:=mixed_1111100)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111100) (ps:=profiles) box_1111100 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt17 pt20 pt21 pt22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw74,pw14,pw53] (by decide +kernel) (gx:=gap6Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1111101 : RayRectangle := box_111110.half true true

private def pw108 := cornerPower qLo qHi (33424457/33554432:ℚ) (9938675170138,9938675170141) (by decide +kernel)

private def pw109 := cornerPower qLo qHi (33684407/33554432:ℚ) (10061463942695,10061463942699) (by decide +kernel)

private def pw110 := cornerPower qLo qHi (25295799/33554432:ℚ) (6390321963091,6390321963114) (by decide +kernel)

private def pt23 : CornerPoint qLo qHi := ⟨pw77,pw0,![pw108,pw109,pw110,pw110]⟩

private def gap9Cap : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) pw36.cert.values.hi

private theorem gap9 : MomentBlendGap criticalQ ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (gap9Cap:ℝ) :=
  momentBlendGap_rational_separated pw36 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo

private def pw111 := cornerPower (2-qHi) (2-qLo) (32/33:ℚ) (9873098158866,9873098158873) (by decide +kernel)

private def shift_1111101 : Fin 3 → ℚ := ![(-3888747/4194304:ℚ), (-1221067/2097152:ℚ), (22531/32768:ℚ)]

private def mixed_1111101 : ℚ := (471079/262144:ℚ)

private def form_1111101 : CornerBilinear := cornerBilinearOf 2 shift_1111101 mixed_1111101

private theorem check_1111101 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111101 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111101) (cross:=mixed_1111101)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111101) (ps:=profiles) box_1111101 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt20 pt18 pt22 pt23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw55,pw111,pw61,pw61] (by decide +kernel) (gx:=gap6Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap6) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111110 :=
  adaptiveCornerCheck_split box_111110 true check_1111100 check_1111101

private def box_111111 : RayRectangle := box_11111.half false true

private def box_1111110 : RayRectangle := box_111111.half true false

private def pw112 := cornerPower qLo qHi (16787235/16777216:ℚ) (10009466715262,10009466715265) (by decide +kernel)

private def pw113 := cornerPower qLo qHi (14670045/16777216:ℚ) (8083789437010,8083789437024) (by decide +kernel)

private def pw114 := cornerPower qLo qHi (16767197/16777216:ℚ) (9990536591139,9990536591143) (by decide +kernel)

private def pt24 : CornerPoint qLo qHi := ⟨pw0,pw95,![pw112,pw113,pw114,pw113]⟩

private def shift_1111110 : Fin 3 → ℚ := ![(-3190871/2097152:ℚ), (-1989553/1048576:ℚ), (884487/524288:ℚ)]

private def mixed_1111110 : ℚ := (88699/32768:ℚ)

private def form_1111110 : CornerBilinear := cornerBilinearOf 2 shift_1111110 mixed_1111110

private theorem check_1111110 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111110 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111110) (cross:=mixed_1111110)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111110) (ps:=profiles) box_1111110 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt21 pt22 pt19 pt24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw111,pw39,pw111,pw36] (by decide +kernel) (gx:=gap7Cap) (gy:=gap8Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap8) hp (by decide +kernel) hx hy)

private def box_1111111 : RayRectangle := box_111111.half true true

private def pw115 := cornerPower qLo qHi (8675343/8388608:ℚ) (10547154512249,10547154512256) (by decide +kernel)

private def pw116 := cornerPower qLo qHi (8101873/8388608:ℚ) (9463678605749,9463678605756) (by decide +kernel)

private def pt25 : CornerPoint qLo qHi := ⟨pw0,pw0,![pw115,pw116,pw116,pw116]⟩

private def shift_1111111 : Fin 3 → ℚ := ![(7998645/4194304:ℚ), (1755439/1048576:ℚ), (-753947/524288:ℚ)]

private def mixed_1111111 : ℚ := (-635157/524288:ℚ)

private def form_1111111 : CornerBilinear := cornerBilinearOf 2 shift_1111111 mixed_1111111

private theorem check_1111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111111 :=
  adaptiveCornerCheck_of_bilinear (shift:=shift_1111111) (cross:=mixed_1111111)
    (fun _ _ hx hy => CornerBilinear.check (f:=form_1111111) (ps:=profiles) box_1111111 qloOne qhiTwo qBounds.1 qBounds.2 qOne
    pt22 pt23 pt24 pt25 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ![pw90,pw111,pw55,pw74] (by decide +kernel) (gx:=gap7Cap) (gy:=gap9Cap)
    (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap7) (momentBlendGap_cast_interval (by decide +kernel) (by decide +kernel) gap9) hp (by decide +kernel) hx hy)

private theorem check_111111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111111 :=
  adaptiveCornerCheck_split box_111111 true check_1111110 check_1111111

private theorem check_11111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11111 :=
  adaptiveCornerCheck_split box_11111 false check_111110 check_111111

private theorem check_1111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1111 :=
  adaptiveCornerCheck_split box_1111 true check_11110 check_11111

private theorem check_111 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_111 :=
  adaptiveCornerCheck_split box_111 false check_1110 check_1111

private theorem check_11 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_11 :=
  adaptiveCornerCheck_split box_11 true check_110 check_111

private theorem check_1 : AdaptiveCornerCheck 2 rayProfiles criticalQ box_1 :=
  adaptiveCornerCheck_split box_1 false check_10 check_11

private theorem check_root : AdaptiveCornerCheck 2 rayProfiles criticalQ box_root :=
  adaptiveCornerCheck_split box_root true check_0 check_1

def weights : Fin 8 → Fin 4 → ℚ := ![![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (357/6400:ℚ)], ![(19/40:ℚ), (93/256:ℚ), (843/6400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (93/256:ℚ), (339/3200:ℚ), (261/6400:ℚ)], ![(49/100:ℚ), (93/256:ℚ), (747/6400:ℚ), (3/100:ℚ)]]

def coeffs : Fin 8 → Fin 3 → ℚ := ![![(45444527/250000000:ℚ), (25687319/62500000:ℚ), (101806197/250000000:ℚ)], ![(184421349/1000000000:ℚ), (360387363/1000000000:ℚ), (56898911/125000000:ℚ)], ![(19661887/125000000:ℚ), (410980353/1000000000:ℚ), (431724551/1000000000:ℚ)], ![(79095063/500000000:ℚ), (385177791/1000000000:ℚ), (456632083/1000000000:ℚ)], ![(84651159/500000000:ℚ), (99106103/250000000:ℚ), (43427327/100000000:ℚ)], ![(169294463/1000000000:ℚ), (180119251/500000000:ℚ), (94093407/200000000:ℚ)], ![(71999/500000:ℚ), (198371051/500000000:ℚ), (229629949/500000000:ℚ)], ![(72018649/500000000:ℚ), (77044531/200000000:ℚ), (470740047/1000000000:ℚ)]]

theorem verified (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 8, RayBudget criticalQ (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  have hX : box_root.horizontal.Contains x := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : box_root.vertical.Contains y := by
    simpa [box_root,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := check_root x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv


end HlawkaSeamLowStrip111010Chart2
end

open HlawkaSchatten.Threshold

theorem solution :
    ∀ x y : ℝ, |x|≤1 → |y|≤1 →
    (let z : Fin 3 → ℝ := ![1, x, y]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 12 → Fin 4 → ℚ := ![![(19/40:ℚ), (27/80:ℚ), (39/400:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)], ![(19/40:ℚ), (69/200:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(19/40:ℚ), (249/640:ℚ), (339/3200:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (99/1600:ℚ), (99/1600:ℚ)], ![(19/40:ℚ), (321/800:ℚ), (3/32:ℚ), (3/100:ℚ)], ![(193/400:ℚ), (27/80:ℚ), (9/100:ℚ), (9/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (69/800:ℚ), (69/800:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)], ![(49/100:ℚ), (1197/3200:ℚ), (339/3200:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (87/1600:ℚ), (87/1600:ℚ)], ![(49/100:ℚ), (321/800:ℚ), (63/800:ℚ), (3/100:ℚ)]]
      let A : Fin 12 → Fin 3 → ℚ := ![![(185897277/1000000000:ℚ), (20453703/50000000:ℚ), (405028663/1000000000:ℚ)], ![(185585407/1000000000:ℚ), (401624173/1000000000:ℚ), (20639521/50000000:ℚ)], ![(35675931/200000000:ℚ), (204122297/500000000:ℚ), (413375751/1000000000:ℚ)], ![(26782007/200000000:ℚ), (81506607/200000000:ℚ), (45855693/100000000:ℚ)], ![(121566099/1000000000:ℚ), (109951207/250000000:ℚ), (438629073/1000000000:ℚ)], ![(6095813/50000000:ℚ), (209719753/500000000:ℚ), (229322117/500000000:ℚ)], ![(22316037/125000000:ℚ), (408312751/1000000000:ℚ), (413158953/1000000000:ℚ)], ![(85107043/500000000:ℚ), (207677881/500000000:ℚ), (51803769/125000000:ℚ)], ![(170184099/1000000000:ℚ), (198606813/500000000:ℚ), (17304091/40000000:ℚ)], ![(134200747/1000000000:ℚ), (397139053/1000000000:ℚ), (2343301/5000000:ℚ)], ![(21465637/200000000:ℚ), (111829717/250000000:ℚ), (445352947/1000000000:ℚ)], ![(10738561/100000000:ℚ), (423072577/1000000000:ℚ), (469541813/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 12,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) ∧
    (let z : Fin 3 → ℝ := ![x, y, 1]
      let q := Real.log 3 / Real.log 2
      let rows : Fin 4 → ℝ := ![z 0+z 1+z 2,z 0-z 1-z 2,-z 0+z 1-z 2,-z 0-z 1+z 2]
      let W : Fin 8 → Fin 4 → ℚ := ![![(19/40:ℚ), (27/80:ℚ), (339/3200:ℚ), (261/3200:ℚ)], ![(19/40:ℚ), (27/80:ℚ), (63/400:ℚ), (3/100:ℚ)], ![(19/40:ℚ), (93/256:ℚ), (339/3200:ℚ), (357/6400:ℚ)], ![(19/40:ℚ), (93/256:ℚ), (843/6400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (339/3200:ℚ), (213/3200:ℚ)], ![(49/100:ℚ), (27/80:ℚ), (57/400:ℚ), (3/100:ℚ)], ![(49/100:ℚ), (93/256:ℚ), (339/3200:ℚ), (261/6400:ℚ)], ![(49/100:ℚ), (93/256:ℚ), (747/6400:ℚ), (3/100:ℚ)]]
      let A : Fin 8 → Fin 3 → ℚ := ![![(45444527/250000000:ℚ), (25687319/62500000:ℚ), (101806197/250000000:ℚ)], ![(184421349/1000000000:ℚ), (360387363/1000000000:ℚ), (56898911/125000000:ℚ)], ![(19661887/125000000:ℚ), (410980353/1000000000:ℚ), (431724551/1000000000:ℚ)], ![(79095063/500000000:ℚ), (385177791/1000000000:ℚ), (456632083/1000000000:ℚ)], ![(84651159/500000000:ℚ), (99106103/250000000:ℚ), (43427327/100000000:ℚ)], ![(169294463/1000000000:ℚ), (180119251/500000000:ℚ), (94093407/200000000:ℚ)], ![(71999/500000:ℚ), (198371051/500000000:ℚ), (229629949/500000000:ℚ)], ![(72018649/500000000:ℚ), (77044531/200000000:ℚ), (470740047/1000000000:ℚ)]]
      ∃ h : ℝ, ∀ j : Fin 8,
        (∑ i,(W j i:ℝ)*|(rows i-h)/2|^q)≤∑ k,(A j k:ℝ)*|z k|^q) := by
  intro x y hx hy
  constructor
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip11100Chart0.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj
  · obtain ⟨h,H⟩ := HlawkaSeamLowStrip111010Chart2.verified x y hx hy
    refine ⟨h,?_⟩
    intro j
    have Hj := H j
    fin_cases j <;> exact Hj


#print axioms solution

