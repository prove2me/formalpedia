-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.critical_scalar_budget_near_half_enlarged_edge
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T16:29:21.02424+00:00
-- url     : https://prove2.me/submissions/0d5ba0b3-3210-41a2-94eb-47e4859cfab5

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
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 16000
set_option maxHeartbeats 45000000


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
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_abs_sub_bound {q x y : ℝ} (hq : 1<q) (h₂ : q≤2) :
    |signedMoment q y-signedMoment q x|≤2^(2-q)*|y-x|^(q-1) := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (signedMoment_mono hq.le h)),
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact signedMoment_sub_bound hq h₂ h

private theorem multiply_power_sub_one {x q : ℝ} (_hx : 0≤x) (hq : 0<q) :
    x*x^(q-1)=x^q := by
  by_cases h0 : x=0
  · simp [h0,Real.zero_rpow hq.ne']
  · rw [mul_comm,← Real.rpow_add_one h0]
    congr 1
    ring

theorem moment_taylor_upper {q : ℝ} (hq : 1<q) (h₂ : q≤2) (x d : ℝ) :
    moment q (x+d)≤moment q x+q*signedMoment q x*d+2^(2-q)*moment q d := by
  let C := 2^(2-q)*moment q d
  let f := fun t : ℝ => (moment q x+q*signedMoment q x*d*t+C*t^q)-moment q (x+d*t)
  have hder (t : ℝ) :
      HasDerivAt f (C*q*t^(q-1)-q*d*(signedMoment q (x+d*t)-signedMoment q x)) t := by
    have hA := ((hasDerivAt_id t).const_mul (q*signedMoment q x*d)).const_add (moment q x)
    have hB := (Real.hasDerivAt_rpow_const (x:=t) (p:=q) (Or.inr hq.le)).const_mul C
    have hD : HasDerivAt (fun s : ℝ => x+d*s) d t := by
      simpa only [id_eq,mul_one] using ((hasDerivAt_id t).const_mul d).const_add x
    have hE := (hasDerivAt_moment hq _).comp t hD
    convert (hA.add hB).sub hE using 1 <;> first | rfl | ring
  have hf : MonotoneOn f (Icc (0:ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t _ => (hder t).continuousAt.continuousWithinAt)
      (fun t _ => (hder t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht₀ := (interior_subset ht : t∈Icc (0:ℝ) 1).1
    have hq₀ : 0<q := zero_lt_one.trans hq
    let g := signedMoment q (x+d*t)-signedMoment q x
    have H : |g|≤2^(2-q)*(|d|^(q-1)*t^(q-1)) := by
      have H := signedMoment_abs_sub_bound (x:=x) (y:=x+d*t) hq h₂
      simpa only [g,add_sub_cancel_left,abs_mul,abs_of_nonneg ht₀,
        Real.mul_rpow (abs_nonneg d) ht₀] using H
    have HH : q*d*g≤C*q*t^(q-1) := by
      calc
        q*d*g = q*(d*g) := by ring
        _ ≤ q*(|d| * |g|) := mul_le_mul_of_nonneg_left
          (by rw [←abs_mul]; exact le_abs_self _) hq₀.le
        _ ≤ q*(|d| * (2^(2-q)*(|d|^(q-1)*t^(q-1)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (abs_nonneg _)) hq₀.le
        _ = C*q*t^(q-1) := by
          dsimp [C,moment]
          calc
            _ = ((2:ℝ)^(2-q))*(|d| * |d|^(q-1))*q*t^(q-1) := by ring
            _ = _ := by rw [multiply_power_sub_one (abs_nonneg d) hq₀]
    rw [(hder t).deriv]
    exact sub_nonneg.mpr HH
  have H := hf (show (0:ℝ)∈Icc 0 1 by norm_num)
    (show (1:ℝ)∈Icc 0 1 by norm_num) zero_le_one
  simpa only [f,Real.zero_rpow (by linarith only [hq] : q≠0),mul_zero,add_zero,sub_self,
    Real.one_rpow,mul_one,sub_nonneg] using H

/-- A weighted collection of translated moments gains a power of its center gradient. -/
theorem weighted_moment_descent {ι : Type*} [Fintype ι] {q A : ℝ}
    (hq : 1<q) (h₂ : q≤2) (hA : 2^(2-q)≤A)
    (w x u : ι → ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hu : ∀ i,|u i|=1) :
    let g := ∑ i,w i*u i*signedMoment q (x i)
    ∃ s : ℝ, (∑ i,w i*moment q (x i+u i*s))≤
      (∑ i,w i*moment q (x i))-(q-1)*(|g|^(q/(q-1))/A^(1/(q-1))) := by
  intro g
  let R : ℝ := 1/(q-1)
  let b := (|g|/A)^R
  let s := if 0≤g then -b else b
  have hA₀ : 0<A := (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _).trans_le hA
  have hR : R*(q-1)=1 := by
    dsimp [R]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hq.ne')
  have hb : 0≤b := Real.rpow_nonneg (div_nonneg (abs_nonneg _) hA₀.le) _
  have hB : b^(q-1)=|g|/A := by
    dsimp only [b]
    rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hA₀.le),hR,Real.rpow_one]
  have hp : 0<q := zero_lt_one.trans hq
  have hP : A*b^q=|g| * b := by
    rw [← multiply_power_sub_one hb hp,hB]
    field_simp [hA₀.ne']
  have hS : |s|=b := by
    dsimp only [s]
    split <;> simp [abs_of_nonneg hb]
  have hGs : g*s= -(|g| * b) := by
    dsimp only [s]
    split
    · rw [abs_of_nonneg ‹0≤g›]; ring
    · rw [abs_of_neg (lt_of_not_ge ‹¬0≤g›)]; ring
  have hExp : R+1=q/(q-1) := by
    dsimp [R]
    field_simp [sub_ne_zero.mpr hq.ne']
    <;> ring
  have hGain : |g| * b=|g|^(q/(q-1))/A^R := by
    dsimp only [b]
    rw [Real.div_rpow (abs_nonneg _) hA₀.le,←mul_div_assoc,←hExp,mul_comm |g|]
    by_cases hg : g=0
    · have hr : 0<R+1 := by dsimp [R]; positivity
      simp [hg,Real.zero_rpow hr.ne']
    · rw [Real.rpow_add_one (abs_ne_zero.mpr hg)]
  refine ⟨s,?_⟩
  have upper (i : ι) :
      moment q (x i+u i*s)≤moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q := by
    have H := moment_taylor_upper hq h₂ (x i) (u i*s)
    have hpw : moment q (u i*s)=b^q := by rw [moment,abs_mul,hu i,one_mul,hS]
    rw [hpw] at H
    have hPow := mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hb q)
    linarith only [H,hPow,show q * signedMoment q (x i) * (u i*s)=q*s*(u i*signedMoment q (x i)) by ring]
  calc
    _ ≤ ∑ i,w i*(moment q (x i) + q*s*(u i*signedMoment q (x i))+A*b^q) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (upper i) (hw i)
    _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q := by
      simp_rw [mul_add,Finset.sum_add_distrib]
      have h (i : ι) : w i*(q*s*(u i*signedMoment q (x i)))=q*s*(w i*u i*signedMoment q (x i)) := by ring
      simp_rw [h,← Finset.mul_sum,← Finset.sum_mul,hs,one_mul]
      change _ = (∑ i,w i*moment q (x i))+q*(g*s)+A*b^q
      ring
    _ = _ := by
      rw [hGs,hP,← hGain]
      ring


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
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

noncomputable def edgeMix (η : ℝ) : ℝ := (1+η)/2

noncomputable def edgeGap (q θ a b : ℝ) : ℝ :=
  θ*moment q a+(1-θ)*moment q b-moment q (θ*a+(1-θ)*b)

noncomputable def edgeLargeGap (q ε σ η t d : ℝ) : ℝ :=
  (1-ε+σ*ε)/2*edgeGap q (edgeMix η) (t-d) (t+d)+
    (1-ε-σ*ε)/2*edgeGap q (1-edgeMix η) (t-d) (t+d)

noncomputable def edgeSmallGap (q ε η a d : ℝ) : ℝ :=
  ε*edgeGap q (edgeMix η) (a-d+η*d) (a+d+η*d)

noncomputable def edgeScore (q ε σ η a t d s : ℝ) : ℝ :=
  (1-ε+σ*ε)/2*moment q (t-s)+(1-ε-σ*ε)/2*moment q (t+s)+
    ε*edgeMix η*moment q (a-d+s)+ε*(1-edgeMix η)*moment q (a+d+s)

noncomputable def edgeBudgetValue (q ε σ η a t d : ℝ) : ℝ :=
  ε*moment q a+(1-ε-σ*ε*η)/2*moment q (t+d)+
    (1-ε+σ*ε*η)/2*moment q (t-d)

theorem edge_budget_gap (q ε σ η a t d : ℝ) :
    edgeScore q ε σ η a t d (η*d)-edgeBudgetValue q ε σ η a t d=
      edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d := by
  have HA : edgeMix η*(a-d+η*d)+(1-edgeMix η)*(a+d+η*d)=a := by
    unfold edgeMix
    ring
  have HB : edgeMix η*(t-d)+(1-edgeMix η)*(t+d)=t-η*d := by
    unfold edgeMix
    ring
  have HC : (1-edgeMix η)*(t-d)+(1-(1-edgeMix η))*(t+d)=t+η*d := by
    unfold edgeMix
    ring
  simp only [edgeScore,edgeBudgetValue,edgeSmallGap,edgeLargeGap,edgeGap,HA,HB,HC]
  unfold edgeMix
  ring

theorem edge_smallGap_upper {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) :
    edgeSmallGap q ε η a d≤ε*(1-η^2)*moment q d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have h₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have h₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have H := moment_jensen_gap hq hq₂ h₀ h₁
    (show a-d+η*d≤a+d+η*d by linarith only [hd])
  have E : ((a+d+η*d)-(a-d+η*d))/2=d := by ring
  rw [E] at H
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

theorem edge_largeGap_lower {q ε σ η t d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε)
    (hη : |η|≤1) (ht : 0≤t) (hd : 0≤d) (hB : 0<t+d) :
    q*(q-1)/2*(t+d)^(q-2)*(1-ε)*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have ha : |t-d|≤t+d := by
    exact abs_le.mpr ⟨by linarith only [ht],by linarith only [hd]⟩
  have hb : |t+d|≤t+d := by rw [abs_of_pos hB]
  have H := moment_jensen_gap_lower hq hq₂ hB ha hb hθ₀ hθ₁
  have G := moment_jensen_gap_lower hq hq₂ hB ha hb
    (sub_nonneg.mpr hθ₁) (by linarith only [hθ₀] : 1-edgeMix η≤1)
  have L := mul_le_mul_of_nonneg_left H (div_nonneg h₀ (by norm_num : (0:ℝ)≤2))
  have R := mul_le_mul_of_nonneg_left G (div_nonneg h₁ (by norm_num : (0:ℝ)≤2))
  unfold edgeLargeGap edgeGap
  refine le_trans ?_ (add_le_add L R)
  unfold edgeMix
  ring_nf
  exact le_rfl


end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

private theorem vec_four_two {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 2=c := rfl
private theorem vec_four_three {α : Type*} (a b c d : α) : (![a,b,c,d] : Fin 4 → α) 3=d := rfl

noncomputable def edgeGradient (q ε σ η a t d s : ℝ) : ℝ :=
  -(1-ε+σ*ε)/2*signedMoment q (t-s)+(1-ε-σ*ε)/2*signedMoment q (t+s)+
    ε*edgeMix η*signedMoment q (a-d+s)+ε*(1-edgeMix η)*signedMoment q (a+d+s)

theorem edge_score_descent {q C ε σ η a t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hC : 2^(2-q)≤C) (hE : 0≤ε) (hη : |η|≤1)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) :
    ∃ s', edgeScore q ε σ η a t d s'≤edgeScore q ε σ η a t d s-
      (q-1)*(|edgeGradient q ε σ η a t d s|^(q/(q-1))/C^(1/(q-1))) := by
  let w : Fin 4 → ℝ :=
    ![(1-ε+σ*ε)/2,(1-ε-σ*ε)/2,ε*edgeMix η,ε*(1-edgeMix η)]
  let x : Fin 4 → ℝ := ![t-s,t+s,a-d+s,a+d+s]
  let u : Fin 4 → ℝ := ![-1,1,1,1]
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hW : ∀ i,0≤w i := by
    intro i
    fin_cases i
    · exact div_nonneg h₀ (by norm_num)
    · exact div_nonneg h₁ (by norm_num)
    · exact mul_nonneg hE hθ₀
    · exact mul_nonneg hE (sub_nonneg.mpr hθ₁)
  have hSum : ∑ i,w i=1 := by
    simp only [w,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three]
    ring
  have hU : ∀ i,|u i|=1 := by
    intro i
    fin_cases i <;> norm_num [u,Matrix.cons_val_two,Matrix.cons_val_three]
  obtain ⟨z,H⟩ := weighted_moment_descent hq hq₂ hC w x u hW hSum hU
  have E (z : ℝ) :
      (∑ i,w i*moment q (x i+u i*z))=edgeScore q ε σ η a t d (s+z) := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeScore,one_mul,neg_one_mul]
    have e₀ : t-s + -z=t-(s+z) := by ring
    rw [e₀]
    simp only [add_assoc]
  have hG : (∑ i,w i*u i*signedMoment q (x i))=edgeGradient q ε σ η a t d s := by
    simp only [w,x,u,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,
      vec_four_two,vec_four_three,edgeGradient]
    ring
  have E0 : (∑ i,w i*moment q (x i))=edgeScore q ε σ η a t d s := by
    simpa only [mul_zero,add_zero] using E 0
  refine ⟨s+z,?_⟩
  rw [←E z,←E0,←hG]
  exact H

theorem edge_smallGap_smooth {q ε η a d : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (hE : 0≤ε) (hη : |η|≤1) (hd : 0≤d) (hA : 0 < |a|-2*d) :
    edgeSmallGap q ε η a d≤ε*(q*(q-1)/2)*(|a|-2*d)^(q-2)*(1-η^2)*d^2 := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  have hθ₀ : 0≤edgeMix η := by dsimp [edgeMix]; linarith only [hm]
  have hθ₁ : edgeMix η≤1 := by dsimp [edgeMix]; linarith only [hM]
  have hu := mul_le_mul_of_nonneg_right hm hd
  have hv := mul_le_mul_of_nonneg_right hM hd
  have Hsign :
      (|a|-2*d≤a-d+η*d ∧ |a|-2*d≤a+d+η*d) ∨
        (a-d+η*d≤ -(|a|-2*d) ∧ a+d+η*d≤ -(|a|-2*d)) := by
    rcases le_total 0 a with H | H
    · left
      rw [abs_of_nonneg H]
      constructor <;> linarith only [hd,hu,hv]
    · right
      rw [abs_of_nonpos H]
      constructor <;> linarith only [hd,hu,hv]
  have H := moment_jensen_gap_upper_of_separation hq hq₂ hA Hsign hθ₀ hθ₁
  unfold edgeSmallGap edgeGap
  refine (mul_le_mul_of_nonneg_left H hE).trans_eq ?_
  unfold edgeMix
  ring

theorem abs_signedMoment {q x : ℝ} : |signedMoment q x|=|x|^(q-1) := by
  unfold signedMoment
  by_cases hx : 0≤x
  · rw [if_pos hx,abs_of_nonneg (Real.rpow_nonneg hx _),abs_of_nonneg hx]
  · have H : x<0 := lt_of_not_ge hx
    rw [if_neg hx,abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr H.le) _),abs_of_neg H]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem power_sub_quadratic_upper {q e c d : ℝ} (hq : 0<q) (hq₂ : q<2)
    (he : 0<e) (hc : 0<c) (hd : 0≤d) :
    e*d^q-c*d^2≤(1-q/2)*e*(q*e/(2*c))^(q/(2-q)) := by
  let a := q*e/(2*c)
  let t := a^(1/(2-q))
  have hz : 0<2-q := sub_pos.mpr hq₂
  have ha : 0<a := by dsimp [a]; positivity
  have ht : 0<t := Real.rpow_pos_of_pos ha _
  have hT : t^(2-q)=a := by
    dsimp only [t]
    rw [←Real.rpow_mul ha.le,div_mul_cancel₀ _ hz.ne',Real.rpow_one]
  have hTq : t^q=a^(q/(2-q)) := by
    dsimp only [t]
    rw [←Real.rpow_mul ha.le]
    congr 1
    ring
  have hRatio : t^q/t^2=1/a := by
    rw [← Real.rpow_natCast t 2,←Real.rpow_sub ht]
    norm_num
    rw [show q-2= -(2-q) by ring,Real.rpow_neg ht.le,hT]
  let u := d/t
  have hu : 0≤u := div_nonneg hd ht.le
  have H := rpow_one_add_le_one_add_mul_self
    (by linarith only [sq_nonneg u] : -1≤u^2-1) (by positivity : 0≤q/2)
    (by linarith only [hq₂] : q/2≤1)
  rw [show 1+(u^2-1)=u^2 by ring,←Real.rpow_natCast u 2,←Real.rpow_mul hu] at H
  rw [show ((2:ℕ):ℝ)*(q/2)=q by push_cast; ring] at H
  rw [Real.rpow_natCast u 2] at H
  have hScaled : e*d^q≤e*t^q*(1+q/2*(u^2-1)) := by
    have H' := mul_le_mul_of_nonneg_left H (mul_nonneg he.le (Real.rpow_nonneg ht.le q))
    have hEq : t^q*u^q=d^q := by
      rw [← Real.mul_rpow ht.le hu,show t*u=d by dsimp [u]; field_simp [ht.ne']]
    calc
      _ = (e*t^q)*u^q := by rw [mul_assoc,hEq]
      _ ≤ _ := H'
  have hQuad : e*t^q*(q/2)*u^2=c*d^2 := by
    calc
      _ = (e*(q/2))*(t^q/t^2)*d^2 := by dsimp [u]; rw [div_pow]; ring
      _ = _ := by rw [hRatio]; dsimp [a]; field_simp [hc.ne',hq.ne',he.ne'] <;> ring
  have hEq : e*t^q*(1+q/2*(u^2-1))=c*d^2+(1-q/2)*e*a^(q/(2-q)) := by
    calc
      _ = e*t^q*(q/2)*u^2+(1-q/2)*e*t^q := by ring
      _ = _ := by rw [hQuad,hTq]
  rw [hEq] at hScaled
  exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using hScaled)


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem signedMoment_lipschitz_separated {q B x y : ℝ} (hq : 1<q) (hq₂ : q≤2) (hB : 0<B)
    (hs : (B≤x ∧ B≤y) ∨ (x≤ -B ∧ y≤ -B)) :
    |signedMoment q y-signedMoment q x|≤(q-1)*B^(q-2)*|y-x| := by
  have positive {x y : ℝ} (hx : B≤x) (hy : B≤y) :
      |y^(q-1)-x^(q-1)|≤(q-1)*B^(q-2)*|y-x| := by
    have he := sub_nonneg.mpr hq.le
    rcases le_total x y with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hx) h he)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hx h
    · rw [abs_sub_comm (y^(q-1)),abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (hB.le.trans hy) h he)),
        abs_sub_comm y x,abs_of_nonneg (sub_nonneg.mpr h)]
      exact rpow_sub_upper hq hq₂ hB hy h
  unfold signedMoment
  rcases hs with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · rw [if_pos (hB.le.trans hy),if_pos (hB.le.trans hx)]
    exact positive hx hy
  · have hx₀ : ¬0≤x := not_le.mpr (hx.trans_lt (neg_lt_zero.mpr hB))
    have hy₀ : ¬0≤y := not_le.mpr (hy.trans_lt (neg_lt_zero.mpr hB))
    rw [if_neg hx₀,if_neg hy₀,neg_sub_neg]
    have H := positive (x:= -y) (y:= -x) (le_neg.mp hy) (le_neg.mp hx)
    convert H using 1 <;> first | rfl | ring

noncomputable def largeShift (q a b t s : ℝ) : ℝ :=
  a*(signedMoment q t-signedMoment q (t-s))+
    b*(signedMoment q (t+s)-signedMoment q t)

theorem largeShift_abs_power {q a b t s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) :
    |largeShift q a b t s|≤|s|^(q-1) := by
  have positive {a b s : ℝ} (ha : 0≤a) (hb : 0≤b) (ha' : a≤1/2) (hb' : b≤1/2) (hs : 0≤s) :
      |largeShift q a b t s|≤s^(q-1) := by
    have A := signedMoment_mono hq.le (show t-s≤t by linarith only [hs])
    have B := signedMoment_mono hq.le (show t≤t+s by linarith only [hs])
    have h := add_nonneg (mul_nonneg ha (sub_nonneg.mpr A)) (mul_nonneg hb (sub_nonneg.mpr B))
    unfold largeShift
    rw [abs_of_nonneg h]
    have H := add_le_add (mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr A))
      (mul_le_mul_of_nonneg_right hb' (sub_nonneg.mpr B))
    have G := mul_le_mul_of_nonneg_left (signedMoment_sub_bound hq hq₂
      (show t-s≤t+s by linarith only [hs])) (by norm_num : (0:ℝ)≤1/2)
    have E : (1/2:ℝ)*((2:ℝ)^(2-q)*(t+s-(t-s))^(q-1))=s^(q-1) := by
      rw [show t+s-(t-s)=2*s by ring,Real.mul_rpow (by norm_num) hs]
      have hpow : (2:ℝ)^(2-q)*2^(q-1)=2 := by
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),show (2-q)+(q-1)=1 by ring,
          Real.rpow_one]
      calc
        _ = (1/2:ℝ)*(2^(2-q)*2^(q-1))*s^(q-1) := by ring
        _ = _ := by rw [hpow]; ring
    rw [E] at G
    linarith only [H,G]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact positive ha hb ha' hb' hs
  · have E : largeShift q b a t (-s)= -(largeShift q a b t s) := by
      unfold largeShift
      rw [sub_neg_eq_add,show t+ -s=t-s by ring]
      ring
    rw [abs_of_nonpos hs]
    simpa only [E,abs_neg] using positive hb ha hb' ha' (neg_nonneg.mpr hs)

theorem largeShift_abs_smooth {q a b t d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (ha : 0≤a) (hb : 0≤b) (hSum : a+b≤1) (hd : |s|≤d) (hT : 0<t-d) :
    |largeShift q a b t s|≤(q-1)*(t-d)^(q-2)*d := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have h0 : t-d≤t := by linarith only [hd₀]
  have h1 : t-d≤t-s := by linarith only [hhi]
  have h2 : t-d≤t+s := by linarith only [hlo]
  have H := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h1,h0⟩)
  have G := signedMoment_lipschitz_separated hq hq₂ hT (Or.inl ⟨h0,h2⟩)
  rw [show t-(t-s)=s by ring] at H
  rw [add_sub_cancel_left] at G
  let C := (q-1)*(t-d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hT.le _)
  unfold largeShift
  calc
    _ ≤ a * |signedMoment q t-signedMoment q (t-s)| +
          b * |signedMoment q (t+s)-signedMoment q t| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le
        (a*(signedMoment q t-signedMoment q (t-s))) (b*(signedMoment q (t+s)-signedMoment q t))
    _ ≤ a*(C * |s|)+b*(C * |s|) :=
      add_le_add (mul_le_mul_of_nonneg_left H ha) (mul_le_mul_of_nonneg_left G hb)
    _ = C*((a+b) * |s|) := by ring
    _ ≤ C*d := mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) hSum).trans hd) hC

noncomputable def smallPairGradient (q e θ a d s : ℝ) : ℝ :=
  e*θ*signedMoment q (a-d+s)+e*(1-θ)*signedMoment q (a+d+s)

private theorem smallPair_abs_arguments {a d s : ℝ} (hd : |s|≤d) :
    |a-d+s|≤|a|+2*d ∧ |a+d+s|≤|a|+2*d := by
  have hd₀ := (abs_nonneg s).trans hd
  have hminus : |a-d|≤|a|+d := by
    simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg hd₀] using abs_add_le a (-d)
  have hplus : |a+d|≤|a|+d := by simpa only [abs_of_nonneg hd₀] using abs_add_le a d
  constructor
  · exact (abs_add_le (a-d) s).trans (by linarith only [hminus,hd])
  · exact (abs_add_le (a+d) s).trans (by linarith only [hplus,hd])

private theorem weighted_pair_abs_le {a b x y C : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hx : |x|≤C) (hy : |y|≤C) : |a*x+b*y|≤(a+b)*C := by
  calc
    _ ≤ a * |x| + b * |y| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)
    _ ≤ a*C+b*C := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by ring

theorem smallPairGradient_abs {q e θ a d s : ℝ} (hq : 1<q)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) :
    |smallPairGradient q e θ a d s|≤e*(|a|+2*d)^(q-1) := by
  obtain ⟨hm,hp⟩ := smallPair_abs_arguments (a:=a) hd
  have A := Real.rpow_le_rpow (abs_nonneg (a-d+s)) hm (sub_nonneg.mpr hq.le)
  have B := Real.rpow_le_rpow (abs_nonneg (a+d+s)) hp (sub_nonneg.mpr hq.le)
  rw [←abs_signedMoment (q:=q)] at A B
  unfold smallPairGradient
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

theorem smallPairGradient_shift_smooth {q e θ a d s : ℝ} (hq : 1<q) (hq₂ : q≤2)
    (he : 0≤e) (hθ : 0≤θ) (hθ₁ : θ≤1) (hd : |s|≤d) (hA : 0 < |a|-2*d) :
    |smallPairGradient q e θ a d s-e*signedMoment q a|≤
      e*((q-1)*(|a|-2*d)^(q-2)*(2*d)) := by
  obtain ⟨hs₀,hs₁⟩ := abs_le.mp hd
  have hd₀ := (abs_nonneg s).trans hd
  have hsign (v : ℝ) (hv : |v|≤2*d) :
      ((|a|-2*d≤a ∧ |a|-2*d≤a+v) ∨
        (a≤ -(|a|-2*d) ∧ a+v≤ -(|a|-2*d))) := by
    obtain ⟨hv₀,hv₁⟩ := abs_le.mp hv
    rcases le_total 0 a with h | h
    · left; rw [abs_of_nonneg h]
      constructor <;> linarith only [hd₀,hv₀]
    · right; rw [abs_of_nonpos h]
      constructor <;> linarith only [hd₀,hv₁]
  let C := (q-1)*(|a|-2*d)^(q-2)
  have hC : 0≤C := mul_nonneg (sub_nonneg.mpr hq.le) (Real.rpow_nonneg hA.le _)
  have secant {v : ℝ} (hv : |v|≤2*d) :
      |signedMoment q (a+v)-signedMoment q a|≤C*(2*d) := by
    have H := signedMoment_lipschitz_separated hq hq₂ hA (hsign v hv)
    rw [add_sub_cancel_left] at H
    exact H.trans (mul_le_mul_of_nonneg_left hv hC)
  have e₀ : a-d+s=a+(-d+s) := by ring
  have e₁ : a+d+s=a+(d+s) := by ring
  have A := secant (v:= -d+s) (abs_le.mpr ⟨by linarith only [hs₀],by linarith only [hs₁,hd₀]⟩)
  have B := secant (v:= d+s) (abs_le.mpr ⟨by linarith only [hs₀,hd₀],by linarith only [hs₁]⟩)
  rw [←e₀] at A
  rw [←e₁] at B
  have E : smallPairGradient q e θ a d s-e*signedMoment q a=
      (e*θ)*(signedMoment q (a-d+s)-signedMoment q a)+
        (e*(1-θ))*(signedMoment q (a+d+s)-signedMoment q a) := by
    unfold smallPairGradient
    ring
  rw [E]
  have H := weighted_pair_abs_le (mul_nonneg he hθ) (mul_nonneg he (sub_nonneg.mpr hθ₁)) A B
  exact H.trans_eq (by ring)

theorem edgeGradient_split (q e σ η a t d s : ℝ) :
    edgeGradient q e σ η a t d s= -(σ*e*signedMoment q t)+
      largeShift q ((1-e+σ*e)/2) ((1-e-σ*e)/2) t s+smallPairGradient q e (edgeMix η) a d s := by
  unfold edgeGradient largeShift smallPairGradient
  ring


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem edge_rpow_root_bound {d z u m : ℝ} (hd : 0≤d) (hz : 0<z)
    (hu : 0≤u) (hm : 0≤m) (H : d^z≤u*m) :
    d≤u^(1/z)*m^(1/z) := by
  have T := Real.rpow_le_rpow (Real.rpow_nonneg hd z) H (div_nonneg zero_le_one hz.le)
  rw [←Real.rpow_mul hd,mul_one_div_cancel hz.ne',Real.rpow_one,Real.mul_rpow hu hm] at T
  exact T

private theorem edge_fraction_bound {ε E : ℝ} (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0≤ε) (hε : ε≤E) :
    ε/(1-ε)≤(ε/E)*(E/(1-E)) := by
  have h₀ : 0<1-E := sub_pos.mpr hE₁
  calc
    _ ≤ ε/(1-E) := div_le_div_of_nonneg_left hε₀ h₀ (sub_le_sub_left hε 1)
    _ = _ := by field_simp [hE₀.ne',h₀.ne']

theorem edge_positive_defect_local {q E ε σ η a t d D U : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|<1)
    (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hD : (E/((q*(q-1)/2)*(1-E)))^(1/(2-q))≤D)
    (hU₀ : 4*D≤U) (hU₁ : 2*D+(E/(1-E))^(1/(2-q))≤U)
    (hPos : edgeLargeGap q ε σ η t d<edgeSmallGap q ε η a d) :
    d≤D*(ε/E)^(1/(2-q)) ∧ |a|≤U*(ε/E)^(1/(2-q)) := by
  let B := q*(q-1)/2
  let z := 2-q
  let u := ε/E
  have hZ : 0<z := sub_pos.mpr hq₂
  have hB : 0<B := by dsimp [B]; positivity
  have hU : 0≤u := div_nonneg hε₀.le hE₀.le
  have hW : 0<1-ε := sub_pos.mpr (hε.trans_lt hE₁)
  have hW' : 0<1-E := sub_pos.mpr hE₁
  have hη' : 0<1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_lt.mp hη
    have h := mul_pos (sub_pos.mpr hM) (by linarith only [hm] : 0<1+η)
    nlinarith only [h]
  have hP : 0<q := zero_lt_one.trans hq
  have H := edge_largeGap_lower hq hq₂.le h₀ h₁ hη.le ht hd (by linarith only [hNorm])
  rw [hNorm,Real.one_rpow,mul_one] at H
  change B*(1-ε)*(1-η^2)*d^2≤_ at H
  have Hsmall := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη.le hd
  rw [moment,abs_of_nonneg hd] at Hsmall
  have T := (H.trans_lt hPos).trans_le Hsmall
  have hd' : 0<d := by
    rcases hd.eq_or_lt with h | h
    · rw [←h,Real.zero_rpow hP.ne'] at T
      norm_num at T
    · exact h
  have hEq : d^2=d^q*d^z := by
    rw [←Real.rpow_add hd',show q+z=2 by dsimp [z]; ring]
    exact (Real.rpow_natCast d 2).symm
  have hDpow₀ : B*(1-ε)*d^z<ε := by
    rw [hEq] at T
    have X : (B*(1-ε)*d^z)*((1-η^2)*d^q)<ε*((1-η^2)*d^q) := by
      calc
        _ = B*(1-ε)*(1-η^2)*(d^q*d^z) := by ring
        _ < ε*(1-η^2)*d^q := T
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right X (mul_nonneg hη'.le (Real.rpow_nonneg hd q))
  have hDpow : d^z≤u*(E/(B*(1-E))) := by
    calc
      _ ≤ ε/(B*(1-ε)) := (le_div_iff₀ (mul_pos hB hW)).mpr (by
        linarith only [hDpow₀,show d^z*(B*(1-ε))=B*(1-ε)*d^z by ring])
      _ ≤ ε/(B*(1-E)) := div_le_div_of_nonneg_left hε₀.le (mul_pos hB hW')
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hB.le)
      _ = _ := by dsimp only [u]; field_simp [hE₀.ne',hB.ne',hW'.ne']
  have hDroot := edge_rpow_root_bound hd hZ hU (div_nonneg hE₀.le (mul_nonneg hB.le hW'.le)) hDpow
  have hn := Real.rpow_nonneg hU (1/z)
  have hFinalD : d≤D*u^(1/z) := hDroot.trans (by nlinarith only [mul_le_mul_of_nonneg_left hD hn])
  refine ⟨hFinalD,?_⟩
  by_cases hcase : |a|≤4*d
  · exact hcase.trans (by
      have H := mul_le_mul_of_nonneg_left hFinalD (by norm_num : (0:ℝ)≤4)
      have G := mul_le_mul_of_nonneg_right hU₀ hn
      nlinarith only [H,G])
  have hX : 0 < |a|-2*d := by linarith only [hcase,hd]
  have G := (H.trans_lt hPos).trans_le (edge_smallGap_smooth hq hq₂.le hε₀.le hη.le hd hX)
  have G' : 1-ε<ε*(|a|-2*d)^(q-2) := by
    have S : (1-ε)*(B*((1-η^2)*d^2))<(ε*(|a|-2*d)^(q-2))*(B*((1-η^2)*d^2)) := by
      calc
        _ = B*(1-ε)*(1-η^2)*d^2 := by ring
        _ < ε*B*(|a|-2*d)^(q-2)*(1-η^2)*d^2 := G
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right S (mul_nonneg hB.le (mul_nonneg hη'.le (sq_nonneg d)))
  have HC : (|a|-2*d)^z≤u*(E/(1-E)) := by
    have hJ : 0<(|a|-2*d)^z := Real.rpow_pos_of_pos hX _
    have E₀ : (|a|-2*d)^(q-2)=((|a|-2*d)^z)⁻¹ := by
      rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hX.le]
    rw [E₀,←div_eq_mul_inv,lt_div_iff₀ hJ] at G'
    exact ((le_div_iff₀ hW).mpr (by linarith only [G',mul_comm (1-ε) ((|a|-2*d)^z)])).trans
      (edge_fraction_bound hE₀ hE₁ hε₀.le hε)
  have HD := edge_rpow_root_bound hX.le hZ hU (div_nonneg hE₀.le hW'.le) HC
  have HF := mul_le_mul_of_nonneg_right hU₁ hn
  nlinarith only [hFinalD,HD,HF]

theorem edge_raw_excess_bound {q E ε σ η a t d M : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|≤1)
    (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hConst : (1-q/2)*E*(q*E/(2*(q*(q-1)/2)*(1-E)))^(q/(2-q))≤M) :
    edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d≤
      M*(1-η^2)*(ε/E)^(2/(2-q)) := by
  let B := q*(q-1)/2
  let c := B*(1-E)
  let z := 2-q
  let u := ε/E
  have hp : 0<q := zero_lt_one.trans hq
  have hZ : 0<z := sub_pos.mpr hq₂
  have hB : 0<B := by dsimp [B]; positivity
  have hc : 0<c := mul_pos hB (sub_pos.mpr hE₁)
  have hu : 0<u := div_pos hε₀ hE₀
  have hη' : 0≤1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_le.mp hη
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
  have hL := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη hd
  rw [moment,abs_of_nonneg hd] at hL
  have hH := edge_largeGap_lower hq hq₂.le h₀ h₁ hη ht hd (by linarith only [hNorm])
  rw [hNorm,Real.one_rpow,mul_one] at hH
  have hH' : c*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
    apply le_trans _ hH
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hε 1) hB.le) hη') (sq_nonneg _)
  have hRaw : edgeSmallGap q ε η a d-edgeLargeGap q ε σ η t d≤
      (1-η^2)*(ε*d^q-c*d^2) := by
    nlinarith only [hL,hH']
  have hMax := power_sub_quadratic_upper hp hq₂ hε₀ hc hd
  have hScale : ε=E*u := by dsimp [u]; field_simp [hE₀.ne']
  have hBase : q*ε/(2*c)=u*(q*E/(2*c)) := by
    rw [hScale]
    ring
  have hPow : u*u^(q/z)=u^(2/z) := by
    rw [mul_comm,←Real.rpow_add_one hu.ne']
    congr 1
    apply (eq_div_iff hZ.ne').2
    rw [add_mul,div_mul_cancel₀ _ hZ.ne',one_mul]
    dsimp [z]
    ring
  have hFinal : (1-q/2)*ε*(q*ε/(2*c))^(q/z)≤M*u^(2/z) := by
    have hBase₀ : 0≤q*E/(2*c) := by positivity
    rw [hBase,Real.mul_rpow hu.le hBase₀]
    nth_rw 1 [hScale]
    calc
      _ = ((1-q/2)*E*(q*E/(2*c))^(q/z))*(u*u^(q/z)) := by ring
      _ ≤ _ := by
        rw [hPow]
        have hConst' : (1-q/2)*E*(q*E/(2*c))^(q/z)≤M := by
          convert hConst using 1 <;> dsimp [c,B,z] <;> ring
        exact mul_le_mul_of_nonneg_right hConst' (Real.rpow_nonneg hu.le _)
  exact hRaw.trans ((mul_le_mul_of_nonneg_left (hMax.trans hFinal) hη').trans_eq (by ring))

theorem edge_descent_gain_scaled {q E ε C ξ g M : ℝ}
    (hq : 1<q) (_hq₂ : q<2) (hE : 0<E) (hε : 0<ε) (hεE : ε≤E)
    (hC : 0<C) (hξ : 0≤ξ) (hG : ξ*ε≤|g|) (hM : 0≤M)
    (hExponent : q/(q-1)≤2/(2-q))
    (hConst : M≤(q-1)*((ξ*E)^(q/(q-1))/C^(1/(q-1)))) :
    M*(ε/E)^(2/(2-q))≤(q-1)*(|g|^(q/(q-1))/C^(1/(q-1))) := by
  let u := ε/E
  let p := q/(q-1)
  let R := 1/(q-1)
  have hu : 0<u := div_pos hε hE
  have hu₁ : u≤1 := (div_le_one hE).mpr hεE
  have hP : 0<p := div_pos (zero_lt_one.trans hq) (sub_pos.mpr hq)
  have H := Real.rpow_le_rpow_of_exponent_ge' hu.le hu₁ hP.le hExponent
  have hBase : ξ*ε=(ξ*E)*u := by dsimp [u]; field_simp [hE.ne']
  have hR : 0<C^R := Real.rpow_pos_of_pos hC _
  have hG' := Real.rpow_le_rpow (mul_nonneg hξ hε.le) hG hP.le
  change M*u^(2/(2-q))≤(q-1)*(|g|^p/C^R)
  calc
    _ ≤ M*u^p := mul_le_mul_of_nonneg_left H hM
    _ ≤ (q-1)*((ξ*E)^p/C^R)*u^p :=
      mul_le_mul_of_nonneg_right hConst (Real.rpow_nonneg hu.le _)
    _ = (q-1)*((ξ*ε)^p/C^R) := by
      rw [hBase,Real.mul_rpow (mul_nonneg hξ hE.le) hu.le]
      ring
    _ ≤ _ := by gcongr


end HlawkaSchatten.Threshold
end

section
open Set

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

noncomputable def pairAverage (q t d : ℝ) : ℝ :=
  (moment q (t+d)+moment q (t-d))/2

theorem pairAverage_nonneg (q t d : ℝ) : 0≤pairAverage q t d :=
  div_nonneg (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    (by norm_num)

theorem pairAverage_lower {q : ℝ} (hq : 1≤q) (t d : ℝ) :
    moment q t≤pairAverage q t d ∧ moment q d≤pairAverage q t d := by
  have HH : (0:ℝ)≤1/2 := by norm_num
  have Hsum : (1/2:ℝ)+(1/2:ℝ)=1 := by norm_num
  have H₀ := (moment_convex hq).2 (mem_univ (t+d)) (mem_univ (t-d)) HH HH Hsum
  have H₁ := (moment_convex hq).2 (mem_univ (t+d)) (mem_univ (-(t-d))) HH HH Hsum
  simp only [smul_eq_mul] at H₀ H₁
  rw [show (1/2:ℝ)*(t+d)+1/2*(t-d)=t by ring] at H₀
  rw [show (1/2:ℝ)*(t+d)+1/2* -(t-d)=d by ring,
    show moment q (-(t-d))=moment q (t-d) by simp only [moment,abs_neg]] at H₁
  unfold pairAverage
  constructor <;> linarith only [H₀,H₁]

theorem pairAverage_le_one_dimensions {q t d : ℝ} (hq : 1≤q) (ht : 0≤t) (hd : 0≤d)
    (H : pairAverage q t d≤1) : t≤1 ∧ d≤1 ∧ t+d≤2^(1/q) := by
  have hq₀ := zero_lt_one.trans_le hq
  have hOne {x : ℝ} (hx : 0≤x) (J : moment q x≤1) : x≤1 := by
    by_contra! h
    have HH := Real.rpow_lt_rpow (by norm_num : (0:ℝ)≤1) h hq₀
    rw [Real.one_rpow] at HH
    exact HH.not_ge (by simpa [moment,abs_of_nonneg hx] using J)
  obtain ⟨hT,hD⟩ := pairAverage_lower hq t d
  refine ⟨hOne ht (hT.trans H),hOne hd (hD.trans H),?_⟩
  have hpos : 0≤t+d := add_nonneg ht hd
  have Hpow : (t+d)^q≤2 := by
    unfold pairAverage at H
    have hM : 0≤moment q (t-d) := Real.rpow_nonneg (abs_nonneg _) _
    unfold moment at H
    change 0≤|t-d|^q at hM
    rw [abs_of_nonneg hpos] at H
    exact (by linarith only [H,hM] : (t+d)^q≤2)
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg hpos q) Hpow (by positivity : 0≤1/q)
  rw [←Real.rpow_mul hpos,mul_one_div_cancel hq₀.ne',Real.rpow_one] at HH
  exact HH

noncomputable def edgeTailHigh (q E : ℝ) : ℝ :=
  (q*(q-1)/2)*(1-E)/2^((2-q)/q)

noncomputable def edgeTailLow (q E : ℝ) : ℝ :=
  max ((q*(q-1)/2)*E*2^(2-q)) (E*4^(2-q))

theorem edge_far_tail_gap {q E ε σ η a t d D M : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE₀ : 0<E) (hE₁ : E<1) (hε₀ : 0<ε) (hε : ε≤E)
    (h₀ : 0≤1-ε+σ*ε) (h₁ : 0≤1-ε-σ*ε) (hη : |η|≤1)
    (ht : 0≤t) (hd : 0≤d) (ha : |a|=1) (hAvg : pairAverage q t d≤1)
    (hD₀ : 0<D) (hD : D*(ε/E)^(1/(2-q))≤d)
    (hRate : edgeTailLow q E≤edgeTailHigh q E)
    (hNum : M≤(edgeTailHigh q E-edgeTailLow q E)*D^2) :
    M*(1-η^2)*(ε/E)^(2/(2-q))≤edgeLargeGap q ε σ η t d-edgeSmallGap q ε η a d := by
  let B := q*(q-1)/2
  let z := 2-q
  let u := ε/E
  have hz : 0<z := sub_pos.mpr hq₂
  have hq₀ := zero_lt_one.trans hq
  have hZ' : q-2= -z := by dsimp [z]; ring
  have hB : 0<B := by dsimp [B]; positivity
  have hu := div_pos hε₀ hE₀
  have hd₁ : 0<d := (mul_pos hD₀ (Real.rpow_pos_of_pos hu _)).trans_le hD
  have hη' : 0≤1-η^2 := by
    obtain ⟨hm,hM⟩ := abs_le.mp hη
    nlinarith only [mul_nonneg (sub_nonneg.mpr hM) (by linarith only [hm] : 0≤1+η)]
  have hPos : 0<t+d := add_pos_of_nonneg_of_pos ht hd₁
  obtain ⟨_,_,hRadius⟩ := pairAverage_le_one_dimensions hq.le ht hd hAvg
  have H := edge_largeGap_lower hq hq₂.le h₀ h₁ hη ht hd hPos
  have powH : 1/(2:ℝ)^(z/q)≤(t+d)^(q-2) := by
    have HH := Real.rpow_le_rpow_of_nonpos hPos hRadius (sub_nonpos.mpr hq₂.le)
    rw [←Real.rpow_mul (by norm_num : (0:ℝ)≤2),hZ',
      show 1/q * -z= -(z/q) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at HH
    simpa only [one_div,hZ'] using HH
  have hHigh : edgeTailHigh q E*(1-η^2)*d^2≤edgeLargeGap q ε σ η t d := by
    unfold edgeTailHigh
    change B*(1-E)/2^(z/q)*(1-η^2)*d^2≤_
    have H' := mul_le_mul (mul_le_mul_of_nonneg_left powH hB.le) (sub_le_sub_left hε 1)
      (sub_nonneg.mpr hE₁.le) (by positivity)
    have G := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H' hη') (sq_nonneg d)
    refine le_trans ?_ (G.trans H)
    ring_nf
    exact le_rfl
  have hLow : edgeSmallGap q ε η a d≤edgeTailLow q E*(1-η^2)*d^2 := by
    unfold edgeTailLow
    by_cases hSmall : d≤1/4
    · have hA : 0 < |a|-2*d := by rw [ha]; linarith only [hSmall]
      have H := edge_smallGap_smooth hq hq₂.le hε₀.le hη hd hA
      have tPow : (|a|-2*d)^(q-2)≤(2:ℝ)^z := by
        have G := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/2)
          (by rw [ha]; linarith only [hSmall] : 1/2≤|a|-2*d) (sub_nonpos.mpr hq₂.le)
        rw [hZ',one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤2),
          Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv] at G
        simpa only [hZ'] using G
      have G := mul_le_mul (mul_le_mul_of_nonneg_right hε hB.le) tPow (Real.rpow_nonneg hA.le _)
        (mul_nonneg hE₀.le hB.le)
      have X := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right G hη') (sq_nonneg d)
      have E₀ : E*B*(2:ℝ)^z=B*E*(2:ℝ)^z := by ring
      rw [E₀] at X
      exact H.trans (X.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hη') (sq_nonneg d)))
    · have hd₄ : 1/4≤d := le_of_lt (lt_of_not_ge hSmall)
      have H := edge_smallGap_upper (a:=a) hq hq₂.le hε₀.le hη hd
      rw [moment,abs_of_nonneg hd] at H
      have powL : d^q≤4^z*d^2 := by
        have G := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/4) hd₄ (sub_nonpos.mpr hq₂.le)
        rw [hZ',one_div,Real.inv_rpow (by norm_num : (0:ℝ)≤4),
          Real.rpow_neg (by norm_num : (0:ℝ)≤4),inv_inv] at G
        have H := mul_le_mul_of_nonneg_right G (sq_nonneg d)
        have E₀ : d^q=d^(-z)*d^2 := by
          rw [←Real.rpow_natCast d 2,←Real.rpow_add hd₁]
          congr 1
          dsimp [z]
          push_cast
          ring
        exact E₀.le.trans H
      have G := mul_le_mul (mul_le_mul_of_nonneg_right hε hη') powL
        (Real.rpow_nonneg hd _) (mul_nonneg hE₀.le hη')
      have E₀ : E*(1-η^2)*(4^z*d^2)=(E*4^z)*(1-η^2)*d^2 := by ring
      rw [E₀] at G
      exact H.trans (G.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hη') (sq_nonneg d)))
  have hSquare : D^2*u^(2/z)≤d^2 := by
    have H := pow_le_pow_left₀ (mul_nonneg hD₀.le (Real.rpow_nonneg hu.le _)) hD 2
    rw [mul_pow,←Real.rpow_natCast (u^(1/z)) 2,←Real.rpow_mul hu.le,
      show (1/z)*((2:ℕ):ℝ)=2/z by push_cast; ring] at H
    exact H
  have ZZ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNum hη')
    (Real.rpow_nonneg hu.le (2/z))
  have YY := mul_le_mul_of_nonneg_left hSquare (mul_nonneg (sub_nonneg.mpr hRate) hη')
  change M*(1-η^2)*u^(2/z)≤_
  nlinarith only [hHigh,hLow,ZZ,YY]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem edge_moment_scale (q c x : ℝ) : moment q (c*x)=moment q c*moment q x := by
  unfold moment
  rw [abs_mul,Real.mul_rpow (abs_nonneg c) (abs_nonneg x)]

theorem edge_moment_neg (q x : ℝ) : moment q (-x)=moment q x := by
  simp only [moment,abs_neg]

theorem edgeScore_scale (q e σ η c a t d s : ℝ) :
    edgeScore q e σ η (c*a) (c*t) (c*d) (c*s)=moment q c*edgeScore q e σ η a t d s := by
  unfold edgeScore
  rw [←mul_sub,←mul_add,←mul_sub,←mul_add,←mul_add,←mul_add]
  simp only [edge_moment_scale]
  ring

theorem edgeBudgetValue_scale (q e σ η c a t d : ℝ) :
    edgeBudgetValue q e σ η (c*a) (c*t) (c*d)=moment q c*edgeBudgetValue q e σ η a t d := by
  unfold edgeBudgetValue
  rw [←mul_add,←mul_sub]
  simp only [edge_moment_scale]
  ring

theorem pairAverage_scale (q c t d : ℝ) :
    pairAverage q (c*t) (c*d)=moment q c*pairAverage q t d := by
  unfold pairAverage
  rw [←mul_add,←mul_sub]
  simp only [edge_moment_scale]
  ring

noncomputable def edgeCorrectedBudget (q e σ η γ a t d : ℝ) : ℝ :=
  edgeBudgetValue q e σ η a t d+γ*(pairAverage q t d-moment q a)

theorem edgeCorrectedBudget_scale (q e σ η γ c a t d : ℝ) :
    edgeCorrectedBudget q e σ η γ (c*a) (c*t) (c*d)=moment q c*edgeCorrectedBudget q e σ η γ a t d := by
  simp only [edgeCorrectedBudget,edgeBudgetValue_scale,pairAverage_scale,edge_moment_scale]
  ring

theorem edgeScore_flip_tail (q e σ η a t d s : ℝ) :
    edgeScore q e σ (-η) a t (-d) s=edgeScore q e σ η a t d s := by
  have E₀ : a- -d+s=a+d+s := by ring
  have E₁ : a+ -d+s=a-d+s := by ring
  have H : edgeMix (-η)=1-edgeMix η := by unfold edgeMix; ring
  simp only [edgeScore,E₀,E₁,H,sub_sub_cancel]
  ring

theorem edgeCorrectedBudget_flip_tail (q e σ η γ a t d : ℝ) :
    edgeCorrectedBudget q e σ (-η) γ a t (-d)=edgeCorrectedBudget q e σ η γ a t d := by
  have E₀ : t+ -d=t-d := by ring
  have E₁ : t- -d=t+d := by ring
  simp only [edgeCorrectedBudget,edgeBudgetValue,pairAverage,E₀,E₁]
  ring

theorem edgeScore_flip_all (q e σ η a t d s : ℝ) :
    edgeScore q e σ η (-a) (-t) (-d) (-s)=edgeScore q e σ η a t d s := by
  have H := edgeScore_scale q e σ η (-1) a t d s
  simpa only [neg_one_mul,moment,abs_neg,abs_one,Real.one_rpow,one_mul] using H

theorem edgeCorrectedBudget_flip_all (q e σ η γ a t d : ℝ) :
    edgeCorrectedBudget q e σ η γ (-a) (-t) (-d)=edgeCorrectedBudget q e σ η γ a t d := by
  have H := edgeCorrectedBudget_scale q e σ η γ (-1) a t d
  simpa only [neg_one_mul,moment,abs_neg,abs_one,Real.one_rpow,one_mul] using H

end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem edge_mix_bounds {η : ℝ} (hη : |η|≤1) : 0≤edgeMix η ∧ edgeMix η≤1 := by
  obtain ⟨hm,hM⟩ := abs_le.mp hη
  unfold edgeMix
  constructor <;> linarith

private theorem edge_shift_abs_le {η d : ℝ} (hη : |η|≤1) (hd : 0≤d) : |η*d|≤d := by
  rw [abs_mul,abs_of_nonneg hd]
  exact mul_le_of_le_one_left hd hη

private theorem edge_scale_linear_bound {q E ε d D : ℝ}
    (_hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hD : 0≤D) (hPow : 1≤1/(2-q)) (hd : d≤D*(ε/E)^(1/(2-q))) :
    d≤D*(ε/E) ∧ d≤D := by
  have hu : 0≤ε/E := div_nonneg hε hE.le
  have hu₁ : ε/E≤1 := (div_le_one hE).mpr hεE
  have pow := Real.rpow_le_rpow_of_exponent_ge' hu hu₁ (by norm_num : (0:ℝ)≤1) hPow
  rw [Real.rpow_one] at pow
  have h := hd.trans (mul_le_mul_of_nonneg_left pow hD)
  exact ⟨h,h.trans (mul_le_of_le_one_right hD hu₁)⟩

theorem edge_gradient_large_imbalance {q E ε σ η a t d D U k ξ : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hσ : k≤σ) (hk : 0≤k) (hη : |η|≤1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) (hd₀ : 0≤d)
    (hNorm : t+d=1) (hD₀ : 0≤D) (hD₁ : 2*D<1) (hU : 0≤U)
    (hExponent : 1≤1/(2-q))
    (hd : d≤D*(ε/E)^(1/(2-q))) (ha : |a|≤U*(ε/E)^(1/(2-q)))
    (hNum : ξ≤k*(1-D)^(q-1)-(q-1)*D/(E*(1-2*D)^(2-q))-(U+2*D)^(q-1)) :
    ξ*ε≤|edgeGradient q ε σ η a t d (η*d)| := by
  let z := 2-q
  let r := q-1
  let u := ε/E
  let s := η*d
  let A := (1-ε+σ*ε)/2
  let B := (1-ε-σ*ε)/2
  have hR : 0≤r := sub_nonneg.mpr hq.le
  obtain ⟨hd₁,hd₂⟩ := edge_scale_linear_bound hq₂ hE hε hεE hD₀ hExponent hd
  have ha₁ : |a|≤U := (edge_scale_linear_bound hq₂ hE hε hεE hU hExponent ha).2
  have hs : |s|≤d := edge_shift_abs_le hη hd₀
  have hMid : 0<1-2*D := by linarith only [hD₁]
  have hTa : 0<t-d := by linarith only [hNorm,hd₂,hMid]
  have hn : 0≤1-D := by linarith only [hD₀,hD₁]
  have ht : 1-D≤t := by linarith only [hNorm,hd₂]
  have hwS : A+B≤1 := by dsimp [A,B]; linarith only [hε]
  have LS := largeShift_abs_smooth hq hq₂.le (div_nonneg hw₀ (by norm_num)) (div_nonneg hw₁ (by norm_num))
    hwS hs hTa
  have powL : (t-d)^(q-2)≤(1-2*D)^(q-2) :=
    Real.rpow_le_rpow_of_nonpos hMid (by linarith only [hNorm,hd₂]) (sub_nonpos.mpr hq₂.le)
  have LS' : |largeShift q A B t s|≤ε*(r*D/(E*(1-2*D)^z)) := by
    refine LS.trans ?_
    have H := mul_le_mul (mul_le_mul_of_nonneg_left powL hR) hd₁ hd₀
      (mul_nonneg hR (Real.rpow_nonneg hMid.le _))
    refine H.trans_eq ?_
    rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hMid.le]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  obtain ⟨hθ₀,hθ₁⟩ := edge_mix_bounds hη
  have SS := smallPairGradient_abs (a:=a) hq hε hθ₀ hθ₁ hs
  have SS' : |smallPairGradient q ε (edgeMix η) a d s|≤ε*(U+2*D)^r :=
    SS.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (by positivity) (by linarith only [ha₁,hd₂]) hR) hε)
  have hJ : signedMoment q t=t^r := by rw [signedMoment,if_pos (hn.trans ht)]
  have base : k*ε*(1-D)^r≤σ*ε*t^r := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right hσ hε)
      (Real.rpow_le_rpow hn ht hR) (Real.rpow_nonneg hn _) (mul_nonneg (hk.trans hσ) hε)
  have bound :=
    (le_abs_self (largeShift q A B t s+smallPairGradient q ε (edgeMix η) a d s)).trans
      ((abs_add_le _ _).trans (add_le_add LS' SS'))
  have H := mul_le_mul_of_nonneg_right hNum hε
  rw [edgeGradient_split,hJ]
  have G := le_abs_self (-(-(σ*ε*t^r)+largeShift q A B t s+
    smallPairGradient q ε (edgeMix η) a d s))
  rw [abs_neg] at G
  exact (by nlinarith only [base,bound,H] :
    ξ*ε≤ -(-(σ*ε*t^r)+largeShift q A B t s+smallPairGradient q ε (edgeMix η) a d s)).trans G

theorem edge_gradient_small_imbalance {q E ε σ η a t d D T k ξ : ℝ}
    (hq : 1<q) (hq₂ : q<2) (hE : 0<E) (hε : 0≤ε) (hεE : ε≤E)
    (hσ₀ : 0≤σ) (hσ : σ≤k) (hk : 0≤k) (hk₁ : k≤1) (hη : |η|≤1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε)
    (ht₀ : 0≤t) (ht₁ : t≤1) (hd₀ : 0≤d) (ha : |a|=1)
    (hD₀ : 0≤D) (hD₁ : 2*D<1) (hT : D<T)
    (hExponent : 1≤1/(2-q)) (hExponent' : 1≤(q-1)/(2-q))
    (hd : d≤D*(ε/E)^(1/(2-q)))
    (hNum₀ : ξ≤1-k*T^(q-1)-D^(q-1)/E-2*(q-1)*D/(1-2*D)^(2-q))
    (hNum₁ : ξ≤1-k-(q-1)*D/(E*(T-D)^(2-q))-2*(q-1)*D/(1-2*D)^(2-q)) :
    ξ*ε≤|edgeGradient q ε σ η a t d (η*d)| := by
  let z := 2-q
  let r := q-1
  let u := ε/E
  let s := η*d
  let A := (1-ε+σ*ε)/2
  let B := (1-ε-σ*ε)/2
  let SS := smallPairGradient q ε (edgeMix η) a d s
  let LS := largeShift q A B t s
  let J := signedMoment q
  let g := edgeGradient q ε σ η a t d s
  have hR : 0≤r := sub_nonneg.mpr hq.le
  have hu : 0≤u := div_nonneg hε hE.le
  have hu₁ : u≤1 := (div_le_one hE).mpr hεE
  obtain ⟨hd₁,hd₂⟩ := edge_scale_linear_bound hq₂ hE hε hεE hD₀ hExponent hd
  have hs : |s|≤d := edge_shift_abs_le hη hd₀
  have hDPos : 0<1-2*D := by linarith only [hD₁]
  have hTPos : 0<T-D := sub_pos.mpr hT
  have hTa : 0 < |a|-2*d := by rw [ha]; linarith only [hd₂,hDPos]
  have hA : 0≤A := div_nonneg hw₀ (by norm_num)
  have hB : 0≤B := div_nonneg hw₁ (by norm_num)
  have hSA : A+B≤1 := by dsimp [A,B]; linarith only [hε]
  have hLA : A≤1/2 := by
    have H := mul_le_of_le_one_left hε (hσ.trans hk₁)
    dsimp [A]
    linarith only [H]
  have hLB : B≤1/2 := by
    have H := mul_nonneg hσ₀ hε
    dsimp [B]
    linarith only [H,hε]
  obtain ⟨hθ₀,hθ₁⟩ := edge_mix_bounds hη
  have sm := smallPairGradient_shift_smooth hq hq₂.le hε hθ₀ hθ₁ hs hTa
  have sm' : |SS-ε*J a|≤ε*(2*r*D/(1-2*D)^z) := by
    have powS : (|a|-2*d)^(q-2)≤(1-2*D)^(q-2) :=
      Real.rpow_le_rpow_of_nonpos hDPos (by rw [ha]; linarith only [hd₂]) (sub_nonpos.mpr hq₂.le)
    refine sm.trans ((mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left powS hR)
      (mul_le_mul_of_nonneg_left hd₂ (by norm_num : (0:ℝ)≤2)) (by positivity)
      (mul_nonneg hR (Real.rpow_nonneg hDPos.le _))) hε).trans_eq ?_)
    rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hDPos.le]
    ring
  have Jpos : J t=t^r := by dsimp only [J,r]; rw [signedMoment,if_pos ht₀]
  have Tabs : 0≤σ*ε*t^r := by positivity
  have hCore : ε≤|g|+σ*ε*t^r+|LS|+|SS-ε*J a| := by
    have H : |ε*J a|=ε := by
      rw [abs_mul,abs_of_nonneg hε]
      dsimp only [J]
      rw [abs_signedMoment,ha,Real.one_rpow,mul_one]
    have eq : ε*J a=g+σ*ε*t^r + -LS + -(SS-ε*J a) := by
      have eg : g= -(σ*ε*J t)+LS+SS := edgeGradient_split q ε σ η a t d s
      rw [eg,Jpos]
      ring
    rw [eq] at H
    calc
      ε = |g+σ*ε*t^r + -LS + -(SS-ε*J a)| := H.symm
      _ ≤ |g+σ*ε*t^r + -LS|+|SS-ε*J a| := by
        simpa only [abs_neg] using abs_add_le (g+σ*ε*t^r + -LS) (-(SS-ε*J a))
      _ ≤ |g|+σ*ε*t^r+|LS|+|SS-ε*J a| := by
        have h₀ := abs_add_le g (σ*ε*t^r)
        have h₁ := abs_add_le (g+σ*ε*t^r) (-LS)
        rw [abs_of_nonneg Tabs] at h₀
        rw [abs_neg] at h₁
        linarith only [h₀,h₁]
  rcases le_or_gt t T with ht | ht
  · have base : σ*ε*t^r≤k*ε*T^r :=
      mul_le_mul (mul_le_mul_of_nonneg_right hσ hε) (Real.rpow_le_rpow ht₀ ht hR)
        (Real.rpow_nonneg ht₀ _) (mul_nonneg hk hε)
    have L := largeShift_abs_power hq hq₂.le hA hB hLA hLB (t:=t) (s:=s)
    have H := Real.rpow_le_rpow_of_exponent_ge' hu hu₁ (by norm_num : (0:ℝ)≤1) hExponent'
    rw [Real.rpow_one] at H
    have hLP : |LS|≤ε*(D^r/E) := by
      calc
        _ ≤ |s|^r := L
        _ ≤ d^r := Real.rpow_le_rpow (abs_nonneg _) hs hR
        _ ≤ (D*u^(1/z))^r :=
          Real.rpow_le_rpow hd₀ hd hR
        _ = D^r*u^(r/z) := by
          rw [Real.mul_rpow hD₀ (Real.rpow_nonneg hu _),←Real.rpow_mul hu]
          congr 2
          ring
        _ ≤ D^r*u := mul_le_mul_of_nonneg_left H (Real.rpow_nonneg hD₀ _)
        _ = _ := by dsimp [u]; ring
    have N := mul_le_mul_of_nonneg_right hNum₀ hε
    change ξ*ε≤|g|
    nlinarith only [hCore,base,hLP,sm',N]
  · have base : σ*ε*t^r≤k*ε :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hσ hε)
        (by simpa using Real.rpow_le_rpow ht₀ ht₁ hR) (Real.rpow_nonneg ht₀ _) (mul_nonneg hk hε)).trans_eq
        (by ring)
    have hTd : 0<t-d := by linarith only [ht,hd₂,hTPos]
    have L := largeShift_abs_smooth hq hq₂.le hA hB hSA hs hTd
    have powL : (t-d)^(q-2)≤(T-D)^(q-2) :=
      Real.rpow_le_rpow_of_nonpos hTPos (by linarith only [ht,hd₂]) (sub_nonpos.mpr hq₂.le)
    have hLP : |LS|≤ε*(r*D/(E*(T-D)^z)) := by
      refine L.trans ?_
      have H := mul_le_mul (mul_le_mul_of_nonneg_left powL hR) hd₁ hd₀
        (mul_nonneg hR (Real.rpow_nonneg hTPos.le _))
      refine H.trans_eq ?_
      rw [show q-2= -z by dsimp [z]; ring,Real.rpow_neg hTPos.le]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    have N := mul_le_mul_of_nonneg_right hNum₁ hε
    change ξ*ε≤|g|
    nlinarith only [hCore,base,hLP,sm',N]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold

set_option maxRecDepth 12000

set_option maxHeartbeats 25000000

private def box_0 : RatInterval := ⟨(780239/492276:ℚ), (301994/190537:ℚ)⟩

private theorem bounded_0 : box_0.Contains criticalQ := criticalQ_tight_rational_bounds

private def box_1 : RatInterval := ⟨(1:ℚ), (1:ℚ)⟩

private theorem bounded_1 : box_1.Contains (((1:ℚ)):ℝ) := RatInterval.point_contains (1:ℚ)

private def box_2 : RatInterval := ⟨(2:ℚ), (2:ℚ)⟩

private theorem bounded_2 : box_2.Contains (((2:ℚ)):ℝ) := RatInterval.point_contains (2:ℚ)

private def box_3 : RatInterval := ⟨(4/3:ℚ), (4/3:ℚ)⟩

private theorem bounded_3 : box_3.Contains (((4/3:ℚ)):ℝ) := RatInterval.point_contains (4/3:ℚ)

private def box_4 : RatInterval := ⟨(287963/492276:ℚ), (111457/190537:ℚ)⟩

private theorem bounded_4 : box_4.Contains (criticalQ - (((1:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_0 bounded_1) (by decide +kernel) (by decide +kernel)

private def box_5 : RatInterval := ⟨(79080/190537:ℚ), (204313/492276:ℚ)⟩

private theorem bounded_5 : box_5.Contains ((((2:ℚ)):ℝ) - criticalQ) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_2 bounded_0) (by decide +kernel) (by decide +kernel)

private def box_6 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_6 : box_6.Contains (criticalQ * (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_7 : RatInterval := ⟨(927143627949/2000000000000:ℚ), (4635718139861/10000000000000:ℚ)⟩

private theorem bounded_7 : box_7.Contains ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_6 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_8 : RatInterval := ⟨(2/25:ℚ), (2/25:ℚ)⟩

private theorem bounded_8 : box_8.Contains (((2/25:ℚ)):ℝ) := RatInterval.point_contains (2/25:ℚ)

private def box_9 : RatInterval := ⟨(5/7:ℚ), (5/7:ℚ)⟩

private theorem bounded_9 : box_9.Contains (((5/7:ℚ)):ℝ) := RatInterval.point_contains (5/7:ℚ)

private def box_10 : RatInterval := ⟨(17739/1000000:ℚ), (17739/1000000:ℚ)⟩

private theorem bounded_10 : box_10.Contains (((17739/1000000:ℚ)):ℝ) := RatInterval.point_contains (17739/1000000:ℚ)

private def box_11 : RatInterval := ⟨(70961/1000000:ℚ), (70961/1000000:ℚ)⟩

private theorem bounded_11 : box_11.Contains (((70961/1000000:ℚ)):ℝ) := RatInterval.point_contains (70961/1000000:ℚ)

private def box_12 : RatInterval := ⟨(29/100:ℚ), (29/100:ℚ)⟩

private theorem bounded_12 : box_12.Contains (((29/100:ℚ)):ℝ) := RatInterval.point_contains (29/100:ℚ)

private def box_13 : RatInterval := ⟨(179/15625000:ℚ), (179/15625000:ℚ)⟩

private theorem bounded_13 : box_13.Contains (((179/15625000:ℚ)):ℝ) := RatInterval.point_contains (179/15625000:ℚ)

private def box_14 : RatInterval := ⟨(23/25:ℚ), (23/25:ℚ)⟩

private theorem bounded_14 : box_14.Contains ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_8) (by decide +kernel) (by decide +kernel)

private def box_15 : RatInterval := ⟨(852972137713/2000000000000:ℚ), (4264860688673/10000000000000:ℚ)⟩

private theorem bounded_15 : box_15.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_14 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_16 : RatInterval := ⟨(375158795749/2000000000000:ℚ), (1875793978793/10000000000000:ℚ)⟩

private theorem bounded_16 : box_16.Contains ((((2/25:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_8 bounded_15 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_17 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_17 : box_17.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_18 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_18 : box_18.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_17 (by decide +kernel) (by decide +kernel)

private def lower_19 : PowerIntervalCertificate := ⟨⟨(35467040201/2000000000000:ℚ), (5541866549/312500000000:ℚ)⟩, ⟨375158795749, 250000000000, -3⟩, ⟨35467040201, 31250000000, -6⟩, ⟨5541866549, 4882812500, -6⟩⟩
private def upper_19 : PowerIntervalCertificate := ⟨⟨(22166900127/1250000000000:ℚ), (177339729579/10000000000000:ℚ)⟩, ⟨1875793978793, 1250000000000, -3⟩, ⟨22166900127, 19531250000, -6⟩, ⟨177339729579, 156250000000, -6⟩⟩

private def box_19 : RatInterval := ⟨(35467040201/2000000000000:ℚ), (177339729579/10000000000000:ℚ)⟩

private theorem bounded_19 : box_19.Contains (((((2/25:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_19) (right:=upper_19) bounded_16 bounded_18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_20 : RatInterval := ⟨(50270421/10000000000000:ℚ), (10959799/2000000000000:ℚ)⟩

private theorem bounded_20 : box_20.Contains ((((17739/1000000:ℚ)):ℝ) - (((((2/25:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_10 bounded_19) (by decide +kernel) (by decide +kernel)

private def box_21 : RatInterval := ⟨(17739/500000:ℚ), (17739/500000:ℚ)⟩

private theorem bounded_21 : box_21.Contains ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_22 : RatInterval := ⟨(35483/1000000:ℚ), (35483/1000000:ℚ)⟩

private theorem bounded_22 : box_22.Contains ((((70961/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_11 bounded_21) (by decide +kernel) (by decide +kernel)

private def box_23 : RatInterval := ⟨(23/25:ℚ), (23/25:ℚ)⟩

private theorem bounded_23 : box_23.Contains ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_8) (by decide +kernel) (by decide +kernel)

private def box_24 : RatInterval := ⟨(869565217391/10000000000000:ℚ), (54347826087/625000000000:ℚ)⟩

private theorem bounded_24 : box_24.Contains ((((2/25:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_8 bounded_23 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_25 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_25 : box_25.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_26 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_26 : box_26.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_25 (by decide +kernel) (by decide +kernel)

private def lower_27 : PowerIntervalCertificate := ⟨⟨(27818220741/10000000000000:ℚ), (217337949/78125000000:ℚ)⟩, ⟨869565217391, 625000000000, -4⟩, ⟨27818220741, 19531250000, -9⟩, ⟨1738703592, 1220703125, -9⟩⟩
private def upper_27 : PowerIntervalCertificate := ⟨⟨(27818220741/10000000000000:ℚ), (27819257473/10000000000000:ℚ)⟩, ⟨54347826087, 39062500000, -4⟩, ⟨27818220741, 19531250000, -9⟩, ⟨27819257473, 19531250000, -9⟩⟩

private def box_27 : RatInterval := ⟨(27818220741/10000000000000:ℚ), (27819257473/10000000000000:ℚ)⟩

private theorem bounded_27 : box_27.Contains (((((2/25:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_27) (right:=upper_27) bounded_24 bounded_26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_28 : RatInterval := ⟨(327010742527/10000000000000:ℚ), (327011779259/10000000000000:ℚ)⟩

private theorem bounded_28 : box_28.Contains (((((70961/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) - (((((2/25:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_22 bounded_27) (by decide +kernel) (by decide +kernel)

private def box_29 : RatInterval := ⟨(3962406251777/5000000000000:ℚ), (7924812503609/10000000000000:ℚ)⟩

private theorem bounded_29 : box_29.Contains (criticalQ / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_30 : RatInterval := ⟨(2075187496391/10000000000000:ℚ), (1037593748223/5000000000000:ℚ)⟩

private theorem bounded_30 : box_30.Contains ((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_29) (by decide +kernel) (by decide +kernel)

private def box_31 : RatInterval := ⟨(166014999711/10000000000000:ℚ), (41503749929/2500000000000:ℚ)⟩

private theorem bounded_31 : box_31.Contains (((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_30 bounded_8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_32 : RatInterval := ⟨(158496250071/1250000000000:ℚ), (633985000289/5000000000000:ℚ)⟩

private theorem bounded_32 : box_32.Contains (criticalQ * (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_33 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_33 : box_33.Contains ((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_34 : RatInterval := ⟨(23/25:ℚ), (23/25:ℚ)⟩

private theorem bounded_34 : box_34.Contains ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_8) (by decide +kernel) (by decide +kernel)

private def box_35 : RatInterval := ⟨(852972137713/1000000000000:ℚ), (1705944275469/2000000000000:ℚ)⟩

private theorem bounded_35 : box_35.Contains (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_33 bounded_34 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_36 : RatInterval := ⟨(371632889421/2500000000000:ℚ), (743265778867/5000000000000:ℚ)⟩

private theorem bounded_36 : box_36.Contains ((criticalQ * (((2/25:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_32 bounded_35 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_37 : RatInterval := ⟨(38188416791883/10000000000000:ℚ), (38188416793121/10000000000000:ℚ)⟩

private theorem bounded_37 : box_37.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_38 : RatInterval := ⟨(250271/65536:ℚ), (7821/2048:ℚ)⟩

private theorem bounded_38 : box_38.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_37 (by decide +kernel) (by decide +kernel)

private def lower_39 : PowerIntervalCertificate := ⟨⟨(344849129/500000000000:ℚ), (1724295797/2500000000000:ℚ)⟩, ⟨371632889421, 312500000000, -3⟩, ⟨344849129, 244140625, -11⟩, ⟨1724295797, 1220703125, -11⟩⟩
private def upper_39 : PowerIntervalCertificate := ⟨⟨(6896982581/10000000000000:ℚ), (6897183189/10000000000000:ℚ)⟩, ⟨743265778867, 625000000000, -3⟩, ⟨6896982581, 4882812500, -11⟩, ⟨6897183189, 4882812500, -11⟩⟩

private def box_39 : RatInterval := ⟨(344849129/500000000000:ℚ), (6897183189/10000000000000:ℚ)⟩

private theorem bounded_39 : box_39.Contains (((criticalQ * (((2/25:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_39) (right:=upper_39) bounded_36 bounded_38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_40 : RatInterval := ⟨(3578133/312500000000:ℚ), (114503587/10000000000000:ℚ)⟩

private theorem bounded_40 : box_40.Contains ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((2/25:ℚ)):ℝ)) * (((criticalQ * (((2/25:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_31 bounded_39 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_41 : RatInterval := ⟨(56413/10000000000000:ℚ), (1867/312500000000:ℚ)⟩

private theorem bounded_41 : box_41.Contains ((((179/15625000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((2/25:ℚ)):ℝ)) * (((criticalQ * (((2/25:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_13 bounded_40) (by decide +kernel) (by decide +kernel)

private def box_42 : RatInterval := ⟨(982261/1000000:ℚ), (982261/1000000:ℚ)⟩

private theorem bounded_42 : box_42.Contains ((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_10) (by decide +kernel) (by decide +kernel)

private def lower_43 : PowerIntervalCertificate := ⟨⟨(9895848288603/10000000000000:ℚ), (309245259019/312500000000:ℚ)⟩, ⟨982261, 500000, -1⟩, ⟨9895848288603, 5000000000000, -1⟩, ⟨309245259019, 156250000000, -1⟩⟩
private def upper_43 : PowerIntervalCertificate := ⟨⟨(9895848288603/10000000000000:ℚ), (309245259019/312500000000:ℚ)⟩, ⟨982261, 500000, -1⟩, ⟨9895848288603, 5000000000000, -1⟩, ⟨309245259019, 156250000000, -1⟩⟩

private def box_43 : RatInterval := ⟨(9895848288603/10000000000000:ℚ), (309245259019/312500000000:ℚ)⟩

private theorem bounded_43 : box_43.Contains (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_43) (right:=upper_43) bounded_42 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_44 : RatInterval := ⟨(7068463063287/10000000000000:ℚ), (1767115765823/2500000000000:ℚ)⟩

private theorem bounded_44 : box_44.Contains ((((5/7:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_9 bounded_43 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_45 : RatInterval := ⟨(103766498001/10000000000000:ℚ), (25941624501/2500000000000:ℚ)⟩

private theorem bounded_45 : box_45.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_46 : RatInterval := ⟨(17739/500000:ℚ), (17739/500000:ℚ)⟩

private theorem bounded_46 : box_46.Contains ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_47 : RatInterval := ⟨(482261/500000:ℚ), (482261/500000:ℚ)⟩

private theorem bounded_47 : box_47.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_46) (by decide +kernel) (by decide +kernel)

private def lower_48 : PowerIntervalCertificate := ⟨⟨(9851195752443/10000000000000:ℚ), (197023915049/200000000000:ℚ)⟩, ⟨482261, 250000, -1⟩, ⟨9851195752443, 5000000000000, -1⟩, ⟨197023915049, 100000000000, -1⟩⟩
private def upper_48 : PowerIntervalCertificate := ⟨⟨(9851195752443/10000000000000:ℚ), (197023915049/200000000000:ℚ)⟩, ⟨482261, 250000, -1⟩, ⟨9851195752443, 5000000000000, -1⟩, ⟨197023915049, 100000000000, -1⟩⟩

private def box_48 : RatInterval := ⟨(9851195752443/10000000000000:ℚ), (197023915049/200000000000:ℚ)⟩

private theorem bounded_48 : box_48.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_48) (right:=upper_48) bounded_47 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_49 : RatInterval := ⟨(157619132039/2000000000000:ℚ), (197023915049/2500000000000:ℚ)⟩

private theorem bounded_49 : box_49.Contains ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_8 bounded_48 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_50 : RatInterval := ⟨(658336945893/5000000000000:ℚ), (658336945913/5000000000000:ℚ)⟩

private theorem bounded_50 : box_50.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) / ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_45 bounded_49 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_51 : RatInterval := ⟨(5751789171461/10000000000000:ℚ), (2875894585753/5000000000000:ℚ)⟩

private theorem bounded_51 : box_51.Contains (((((5/7:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) / ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_44 bounded_50) (by decide +kernel) (by decide +kernel)

private def box_52 : RatInterval := ⟨(17739/500000:ℚ), (17739/500000:ℚ)⟩

private theorem bounded_52 : box_52.Contains ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_10 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_53 : RatInterval := ⟨(106439/1000000:ℚ), (106439/1000000:ℚ)⟩

private theorem bounded_53 : box_53.Contains ((((70961/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_11 bounded_52) (by decide +kernel) (by decide +kernel)

private def lower_54 : PowerIntervalCertificate := ⟨⟨(2697058972653/10000000000000:ℚ), (2697058972721/10000000000000:ℚ)⟩, ⟨106439, 62500, -4⟩, ⟨2697058972653, 2500000000000, -2⟩, ⟨2697058972721, 2500000000000, -2⟩⟩
private def upper_54 : PowerIntervalCertificate := ⟨⟨(2697058972653/10000000000000:ℚ), (2697058972721/10000000000000:ℚ)⟩, ⟨106439, 62500, -4⟩, ⟨2697058972653, 2500000000000, -2⟩, ⟨2697058972721, 2500000000000, -2⟩⟩

private def box_54 : RatInterval := ⟨(2697058972653/10000000000000:ℚ), (2697058972721/10000000000000:ℚ)⟩

private theorem bounded_54 : box_54.Contains (((((70961/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_54) (right:=upper_54) bounded_53 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_55 : RatInterval := ⟨(152736509937/500000000000:ℚ), (3054730198853/10000000000000:ℚ)⟩

private theorem bounded_55 : box_55.Contains ((((((5/7:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) / ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((70961/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_51 bounded_54) (by decide +kernel) (by decide +kernel)

private def box_56 : RatInterval := ⟨(7736509937/500000000000:ℚ), (154730198853/10000000000000:ℚ)⟩

private theorem bounded_56 : box_56.Contains (((((((5/7:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) / ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((70961/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((29/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_55 bounded_12) (by decide +kernel) (by decide +kernel)

private def box_57 : RatInterval := ⟨(29/1250:ℚ), (29/1250:ℚ)⟩

private theorem bounded_57 : box_57.Contains ((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_12 bounded_8 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_58 : RatInterval := ⟨(13547556456659/5000000000000:ℚ), (5419022582799/2000000000000:ℚ)⟩

private theorem bounded_58 : box_58.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_59 : RatInterval := ⟨(88785/32768:ℚ), (177571/65536:ℚ)⟩

private theorem bounded_59 : box_59.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_58 (by decide +kernel) (by decide +kernel)

private def lower_60 : PowerIntervalCertificate := ⟨⟨(18630717/500000000000:ℚ), (186317871/5000000000000:ℚ)⟩, ⟨928, 625, -6⟩, ⟨298091472, 244140625, -15⟩, ⟨1490542968, 1220703125, -15⟩⟩
private def upper_60 : PowerIntervalCertificate := ⟨⟨(18630717/500000000000:ℚ), (186317871/5000000000000:ℚ)⟩, ⟨928, 625, -6⟩, ⟨298091472, 244140625, -15⟩, ⟨1490542968, 1220703125, -15⟩⟩

private def box_60 : RatInterval := ⟨(18630717/500000000000:ℚ), (186317871/5000000000000:ℚ)⟩

private theorem bounded_60 : box_60.Contains (((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_60) (right:=upper_60) bounded_57 bounded_59 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_61 : RatInterval := ⟨(34190225827/20000000000:ℚ), (4273778228453/2500000000000:ℚ)⟩

private theorem bounded_61 : box_61.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_62 : RatInterval := ⟨(56017/32768:ℚ), (112035/65536:ℚ)⟩

private theorem bounded_62 : box_62.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_61 (by decide +kernel) (by decide +kernel)

private def lower_63 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩
private def upper_63 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩

private def box_63 : RatInterval := ⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩

private theorem bounded_63 : box_63.Contains ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_63) (right:=upper_63) bounded_3 bounded_62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_64 : RatInterval := ⟨(227863357/10000000000000:ℚ), (113938723/5000000000000:ℚ)⟩

private theorem bounded_64 : box_64.Contains ((((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_60 bounded_63 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_65 : RatInterval := ⟨(133291519/10000000000000:ℚ), (133299761/10000000000000:ℚ)⟩

private theorem bounded_65 : box_65.Contains ((criticalQ - (((1:ℚ)):ℝ)) * ((((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_64 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_66 : RatInterval := ⟨(18731519/10000000000000:ℚ), (18739761/10000000000000:ℚ)⟩

private theorem bounded_66 : box_66.Contains (((criticalQ - (((1:ℚ)):ℝ)) * ((((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((179/15625000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_65 bounded_13) (by decide +kernel) (by decide +kernel)

theorem high_edge_numeric_0_localization : 0<((((17739/1000000:ℚ)):ℝ) - (((((2/25:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_20.lo:ℝ) := by norm_num [box_20]
  exact h.trans_le bounded_20.1

theorem high_edge_numeric_0_omitted : 0<(((((70961/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) - (((((2/25:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_28.lo:ℝ) := by norm_num [box_28]
  exact h.trans_le bounded_28.1

theorem high_edge_numeric_0_excess : 0<((((179/15625000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((2/25:ℚ)):ℝ)) * (((criticalQ * (((2/25:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((2/25:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := by
  have h : (0:ℝ)<(box_41.lo:ℝ) := by norm_num [box_41]
  exact h.trans_le bounded_41.1

theorem high_edge_numeric_0_gradient : 0<(((((((5/7:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((17739/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((17739/1000000:ℚ)):ℝ)) / ((((2/25:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((70961/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((17739/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((29/100:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_56.lo:ℝ) := by norm_num [box_56]
  exact h.trans_le bounded_56.1

theorem high_edge_numeric_0_gain : 0<(((criticalQ - (((1:ℚ)):ℝ)) * ((((((29/100:ℚ)):ℝ) * (((2/25:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((179/15625000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_66.lo:ℝ) := by norm_num [box_66]
  exact h.trans_le bounded_66.1

private def box_67 : RatInterval := ⟨(17/200:ℚ), (17/200:ℚ)⟩

private theorem bounded_67 : box_67.Contains (((17/200:ℚ)):ℝ) := RatInterval.point_contains (17/200:ℚ)

private def box_68 : RatInterval := ⟨(3/4:ℚ), (3/4:ℚ)⟩

private theorem bounded_68 : box_68.Contains (((3/4:ℚ)):ℝ) := RatInterval.point_contains (3/4:ℚ)

private def box_69 : RatInterval := ⟨(20799/1000000:ℚ), (20799/1000000:ℚ)⟩

private theorem bounded_69 : box_69.Contains (((20799/1000000:ℚ)):ℝ) := RatInterval.point_contains (20799/1000000:ℚ)

private def box_70 : RatInterval := ⟨(83201/1000000:ℚ), (83201/1000000:ℚ)⟩

private theorem bounded_70 : box_70.Contains (((83201/1000000:ℚ)):ℝ) := RatInterval.point_contains (83201/1000000:ℚ)

private def box_71 : RatInterval := ⟨(59/200:ℚ), (59/200:ℚ)⟩

private theorem bounded_71 : box_71.Contains (((59/200:ℚ)):ℝ) := RatInterval.point_contains (59/200:ℚ)

private def box_72 : RatInterval := ⟨(15663/1000000000:ℚ), (15663/1000000000:ℚ)⟩

private theorem bounded_72 : box_72.Contains (((15663/1000000000:ℚ)):ℝ) := RatInterval.point_contains (15663/1000000000:ℚ)

private def box_73 : RatInterval := ⟨(183/200:ℚ), (183/200:ℚ)⟩

private theorem bounded_73 : box_73.Contains ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_67) (by decide +kernel) (by decide +kernel)

private def box_74 : RatInterval := ⟨(2120841048933/5000000000000:ℚ), (4241682097973/10000000000000:ℚ)⟩

private theorem bounded_74 : box_74.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_73 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_75 : RatInterval := ⟨(1001960991379/5000000000000:ℚ), (2003921982809/10000000000000:ℚ)⟩

private theorem bounded_75 : box_75.Contains ((((17/200:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_67 bounded_74 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_76 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_76 : box_76.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_77 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_77 : box_77.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_76 (by decide +kernel) (by decide +kernel)

private def lower_78 : PowerIntervalCertificate := ⟨⟨(41587707721/2000000000000:ℚ), (8317745561/400000000000:ℚ)⟩, ⟨1001960991379, 625000000000, -3⟩, ⟨41587707721, 31250000000, -6⟩, ⟨8317745561, 6250000000, -6⟩⟩
private def upper_78 : PowerIntervalCertificate := ⟨⟨(103969269309/5000000000000:ℚ), (207943639037/10000000000000:ℚ)⟩, ⟨2003921982809, 1250000000000, -3⟩, ⟨103969269309, 78125000000, -6⟩, ⟨207943639037, 156250000000, -6⟩⟩

private def box_78 : RatInterval := ⟨(41587707721/2000000000000:ℚ), (207943639037/10000000000000:ℚ)⟩

private theorem bounded_78 : box_78.Contains (((((17/200:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_78) (right:=upper_78) bounded_75 bounded_77 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_79 : RatInterval := ⟨(46360963/10000000000000:ℚ), (10292279/2000000000000:ℚ)⟩

private theorem bounded_79 : box_79.Contains ((((20799/1000000:ℚ)):ℝ) - (((((17/200:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_69 bounded_78) (by decide +kernel) (by decide +kernel)

private def box_80 : RatInterval := ⟨(20799/500000:ℚ), (20799/500000:ℚ)⟩

private theorem bounded_80 : box_80.Contains ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_69 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_81 : RatInterval := ⟨(41603/1000000:ℚ), (41603/1000000:ℚ)⟩

private theorem bounded_81 : box_81.Contains ((((83201/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_70 bounded_80) (by decide +kernel) (by decide +kernel)

private def box_82 : RatInterval := ⟨(183/200:ℚ), (183/200:ℚ)⟩

private theorem bounded_82 : box_82.Contains ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_67) (by decide +kernel) (by decide +kernel)

private def box_83 : RatInterval := ⟨(928961748633/10000000000000:ℚ), (464480874317/5000000000000:ℚ)⟩

private theorem bounded_83 : box_83.Contains ((((17/200:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_67 bounded_82 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_84 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_84 : box_84.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_85 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_85 : box_85.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_84 (by decide +kernel) (by decide +kernel)

private def lower_86 : PowerIntervalCertificate := ⟨⟨(32618905523/10000000000000:ℚ), (16310044139/5000000000000:ℚ)⟩, ⟨928961748633, 625000000000, -4⟩, ⟨32618905523, 19531250000, -9⟩, ⟨16310044139, 9765625000, -9⟩⟩
private def upper_86 : PowerIntervalCertificate := ⟨⟨(8154726381/2500000000000:ℚ), (16310044139/5000000000000:ℚ)⟩, ⟨464480874317, 312500000000, -4⟩, ⟨8154726381, 4882812500, -9⟩, ⟨16310044139, 9765625000, -9⟩⟩

private def box_86 : RatInterval := ⟨(32618905523/10000000000000:ℚ), (16310044139/5000000000000:ℚ)⟩

private theorem bounded_86 : box_86.Contains (((((17/200:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_86) (right:=upper_86) bounded_83 bounded_85 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_87 : RatInterval := ⟨(191704955861/5000000000000:ℚ), (383411094477/10000000000000:ℚ)⟩

private theorem bounded_87 : box_87.Contains (((((83201/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) - (((((17/200:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_81 bounded_86) (by decide +kernel) (by decide +kernel)

private def box_88 : RatInterval := ⟨(3962406251777/5000000000000:ℚ), (7924812503609/10000000000000:ℚ)⟩

private theorem bounded_88 : box_88.Contains (criticalQ / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_89 : RatInterval := ⟨(2075187496391/10000000000000:ℚ), (1037593748223/5000000000000:ℚ)⟩

private theorem bounded_89 : box_89.Contains ((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_88) (by decide +kernel) (by decide +kernel)

private def box_90 : RatInterval := ⟨(176390937193/10000000000000:ℚ), (88195468599/5000000000000:ℚ)⟩

private theorem bounded_90 : box_90.Contains (((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_89 bounded_67 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_91 : RatInterval := ⟨(336804531401/2500000000000:ℚ), (673609062807/5000000000000:ℚ)⟩

private theorem bounded_91 : box_91.Contains (criticalQ * (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_67 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_92 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_92 : box_92.Contains ((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_93 : RatInterval := ⟨(183/200:ℚ), (183/200:ℚ)⟩

private theorem bounded_93 : box_93.Contains ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_67) (by decide +kernel) (by decide +kernel)

private def box_94 : RatInterval := ⟨(8483364195733/10000000000000:ℚ), (4241682097973/5000000000000:ℚ)⟩

private theorem bounded_94 : box_94.Contains (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_92 bounded_93 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_95 : RatInterval := ⟨(158807059851/1000000000000:ℚ), (1588070598563/10000000000000:ℚ)⟩

private theorem bounded_95 : box_95.Contains ((criticalQ * (((17/200:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_91 bounded_94 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_96 : RatInterval := ⟨(38188416791883/10000000000000:ℚ), (38188416793121/10000000000000:ℚ)⟩

private theorem bounded_96 : box_96.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_97 : RatInterval := ⟨(250271/65536:ℚ), (7821/2048:ℚ)⟩

private theorem bounded_97 : box_97.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_96 (by decide +kernel) (by decide +kernel)

private def lower_98 : PowerIntervalCertificate := ⟨⟨(8876536207/10000000000000:ℚ), (4438392721/5000000000000:ℚ)⟩, ⟨158807059851, 125000000000, -3⟩, ⟨8876536207, 4882812500, -11⟩, ⟨4438392721, 2441406250, -11⟩⟩
private def upper_98 : PowerIntervalCertificate := ⟨⟨(554783513/625000000000:ℚ), (8876785443/10000000000000:ℚ)⟩, ⟨1588070598563, 1250000000000, -3⟩, ⟨2219134052, 1220703125, -11⟩, ⟨8876785443, 4882812500, -11⟩⟩

private def box_98 : RatInterval := ⟨(8876536207/10000000000000:ℚ), (8876785443/10000000000000:ℚ)⟩

private theorem bounded_98 : box_98.Contains (((criticalQ * (((17/200:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_98) (right:=upper_98) bounded_95 bounded_97 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_99 : RatInterval := ⟨(78287027/5000000000000:ℚ), (156578451/10000000000000:ℚ)⟩

private theorem bounded_99 : box_99.Contains ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((17/200:ℚ)):ℝ)) * (((criticalQ * (((17/200:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_90 bounded_98 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_100 : RatInterval := ⟨(51549/10000000000000:ℚ), (27973/5000000000000:ℚ)⟩

private theorem bounded_100 : box_100.Contains ((((15663/1000000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((17/200:ℚ)):ℝ)) * (((criticalQ * (((17/200:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_72 bounded_99) (by decide +kernel) (by decide +kernel)

private def box_101 : RatInterval := ⟨(979201/1000000:ℚ), (979201/1000000:ℚ)⟩

private theorem bounded_101 : box_101.Contains ((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_69) (by decide +kernel) (by decide +kernel)

private def lower_102 : PowerIntervalCertificate := ⟨⟨(9877803297871/10000000000000:ℚ), (2469450824469/2500000000000:ℚ)⟩, ⟨979201, 500000, -1⟩, ⟨9877803297871, 5000000000000, -1⟩, ⟨2469450824469, 1250000000000, -1⟩⟩
private def upper_102 : PowerIntervalCertificate := ⟨⟨(9877803297871/10000000000000:ℚ), (2469450824469/2500000000000:ℚ)⟩, ⟨979201, 500000, -1⟩, ⟨9877803297871, 5000000000000, -1⟩, ⟨2469450824469, 1250000000000, -1⟩⟩

private def box_102 : RatInterval := ⟨(9877803297871/10000000000000:ℚ), (2469450824469/2500000000000:ℚ)⟩

private theorem bounded_102 : box_102.Contains (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_102) (right:=upper_102) bounded_101 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_103 : RatInterval := ⟨(7408352473403/10000000000000:ℚ), (7408352473407/10000000000000:ℚ)⟩

private theorem bounded_103 : box_103.Contains ((((3/4:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_68 bounded_102 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_104 : RatInterval := ⟨(60833175261/5000000000000:ℚ), (60833175263/5000000000000:ℚ)⟩

private theorem bounded_104 : box_104.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_69 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_105 : RatInterval := ⟨(20799/500000:ℚ), (20799/500000:ℚ)⟩

private theorem bounded_105 : box_105.Contains ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_69 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_106 : RatInterval := ⟨(479201/500000:ℚ), (479201/500000:ℚ)⟩

private theorem bounded_106 : box_106.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_105) (by decide +kernel) (by decide +kernel)

private def lower_107 : PowerIntervalCertificate := ⟨⟨(1965040944293/2000000000000:ℚ), (153518823773/156250000000:ℚ)⟩, ⟨479201, 250000, -1⟩, ⟨1965040944293, 1000000000000, -1⟩, ⟨153518823773, 78125000000, -1⟩⟩
private def upper_107 : PowerIntervalCertificate := ⟨⟨(1965040944293/2000000000000:ℚ), (153518823773/156250000000:ℚ)⟩, ⟨479201, 250000, -1⟩, ⟨1965040944293, 1000000000000, -1⟩, ⟨153518823773, 78125000000, -1⟩⟩

private def box_107 : RatInterval := ⟨(1965040944293/2000000000000:ℚ), (153518823773/156250000000:ℚ)⟩

private theorem bounded_107 : box_107.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_107) (right:=upper_107) bounded_106 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_108 : RatInterval := ⟨(208785600331/2500000000000:ℚ), (417571200663/5000000000000:ℚ)⟩

private theorem bounded_108 : box_108.Contains ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_67 bounded_107 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_109 : RatInterval := ⟨(291366718607/2000000000000:ℚ), (1456833593087/10000000000000:ℚ)⟩

private theorem bounded_109 : box_109.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) / ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_104 bounded_108 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_110 : RatInterval := ⟨(1487879720079/2500000000000:ℚ), (1487879720093/2500000000000:ℚ)⟩

private theorem bounded_110 : box_110.Contains (((((3/4:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) / ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_103 bounded_109) (by decide +kernel) (by decide +kernel)

private def box_111 : RatInterval := ⟨(20799/500000:ℚ), (20799/500000:ℚ)⟩

private theorem bounded_111 : box_111.Contains ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_69 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_112 : RatInterval := ⟨(124799/1000000:ℚ), (124799/1000000:ℚ)⟩

private theorem bounded_112 : box_112.Contains ((((83201/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_70 bounded_111) (by decide +kernel) (by decide +kernel)

private def lower_113 : PowerIntervalCertificate := ⟨⟨(1480087505457/5000000000000:ℚ), (2960175010983/10000000000000:ℚ)⟩, ⟨124799, 62500, -4⟩, ⟨1480087505457, 1250000000000, -2⟩, ⟨2960175010983, 2500000000000, -2⟩⟩
private def upper_113 : PowerIntervalCertificate := ⟨⟨(1480087505457/5000000000000:ℚ), (2960175010983/10000000000000:ℚ)⟩, ⟨124799, 62500, -4⟩, ⟨1480087505457, 1250000000000, -2⟩, ⟨2960175010983, 2500000000000, -2⟩⟩

private def box_113 : RatInterval := ⟨(1480087505457/5000000000000:ℚ), (2960175010983/10000000000000:ℚ)⟩

private theorem bounded_113 : box_113.Contains (((((83201/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_113) (right:=upper_113) bounded_112 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_114 : RatInterval := ⟨(2991343869333/10000000000000:ℚ), (1495671934729/5000000000000:ℚ)⟩

private theorem bounded_114 : box_114.Contains ((((((3/4:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) / ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((83201/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_110 bounded_113) (by decide +kernel) (by decide +kernel)

private def box_115 : RatInterval := ⟨(41343869333/10000000000000:ℚ), (20671934729/5000000000000:ℚ)⟩

private theorem bounded_115 : box_115.Contains (((((((3/4:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) / ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((83201/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((59/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_114 bounded_71) (by decide +kernel) (by decide +kernel)

private def box_116 : RatInterval := ⟨(1003/40000:ℚ), (1003/40000:ℚ)⟩

private theorem bounded_116 : box_116.Contains ((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_71 bounded_67 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_117 : RatInterval := ⟨(13547556456659/5000000000000:ℚ), (5419022582799/2000000000000:ℚ)⟩

private theorem bounded_117 : box_117.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_118 : RatInterval := ⟨(88785/32768:ℚ), (177571/65536:ℚ)⟩

private theorem bounded_118 : box_118.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_117 (by decide +kernel) (by decide +kernel)

private def lower_119 : PowerIntervalCertificate := ⟨⟨(45995339/1000000000000:ℚ), (229989631/5000000000000:ℚ)⟩, ⟨1003, 625, -6⟩, ⟨367962712, 244140625, -15⟩, ⟨1839917048, 1220703125, -15⟩⟩
private def upper_119 : PowerIntervalCertificate := ⟨⟨(45995339/1000000000000:ℚ), (229989631/5000000000000:ℚ)⟩, ⟨1003, 625, -6⟩, ⟨367962712, 244140625, -15⟩, ⟨1839917048, 1220703125, -15⟩⟩

private def box_119 : RatInterval := ⟨(45995339/1000000000000:ℚ), (229989631/5000000000000:ℚ)⟩

private theorem bounded_119 : box_119.Contains (((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_119) (right:=upper_119) bounded_116 bounded_118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_120 : RatInterval := ⟨(34190225827/20000000000:ℚ), (4273778228453/2500000000000:ℚ)⟩

private theorem bounded_120 : box_120.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_121 : RatInterval := ⟨(56017/32768:ℚ), (112035/65536:ℚ)⟩

private theorem bounded_121 : box_121.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_120 (by decide +kernel) (by decide +kernel)

private def lower_122 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩
private def upper_122 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩

private def box_122 : RatInterval := ⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩

private theorem bounded_122 : box_122.Contains ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_122) (right:=upper_122) bounded_3 bounded_121 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_123 : RatInterval := ⟨(17579591/625000000000:ℚ), (140645257/5000000000000:ℚ)⟩

private theorem bounded_123 : box_123.Contains ((((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_119 bounded_122 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_124 : RatInterval := ⟨(20566803/1250000000000:ℚ), (164544403/10000000000000:ℚ)⟩

private theorem bounded_124 : box_124.Contains ((criticalQ - (((1:ℚ)):ℝ)) * ((((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_123 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_125 : RatInterval := ⟨(988053/1250000000000:ℚ), (7914403/10000000000000:ℚ)⟩

private theorem bounded_125 : box_125.Contains (((criticalQ - (((1:ℚ)):ℝ)) * ((((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((15663/1000000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_124 bounded_72) (by decide +kernel) (by decide +kernel)

theorem high_edge_numeric_1_localization : 0<((((20799/1000000:ℚ)):ℝ) - (((((17/200:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_79.lo:ℝ) := by norm_num [box_79]
  exact h.trans_le bounded_79.1

theorem high_edge_numeric_1_omitted : 0<(((((83201/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) - (((((17/200:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_87.lo:ℝ) := by norm_num [box_87]
  exact h.trans_le bounded_87.1

theorem high_edge_numeric_1_excess : 0<((((15663/1000000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((17/200:ℚ)):ℝ)) * (((criticalQ * (((17/200:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((17/200:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := by
  have h : (0:ℝ)<(box_100.lo:ℝ) := by norm_num [box_100]
  exact h.trans_le bounded_100.1

theorem high_edge_numeric_1_gradient : 0<(((((((3/4:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((20799/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((20799/1000000:ℚ)):ℝ)) / ((((17/200:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((83201/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((20799/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((59/200:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_115.lo:ℝ) := by norm_num [box_115]
  exact h.trans_le bounded_115.1

theorem high_edge_numeric_1_gain : 0<(((criticalQ - (((1:ℚ)):ℝ)) * ((((((59/200:ℚ)):ℝ) * (((17/200:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((15663/1000000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_125.lo:ℝ) := by norm_num [box_125]
  exact h.trans_le bounded_125.1

private def box_126 : RatInterval := ⟨(87/1000:ℚ), (87/1000:ℚ)⟩

private theorem bounded_126 : box_126.Contains (((87/1000:ℚ)):ℝ) := RatInterval.point_contains (87/1000:ℚ)

private def box_127 : RatInterval := ⟨(13/17:ℚ), (13/17:ℚ)⟩

private theorem bounded_127 : box_127.Contains (((13/17:ℚ)):ℝ) := RatInterval.point_contains (13/17:ℚ)

private def box_128 : RatInterval := ⟨(11057/500000:ℚ), (11057/500000:ℚ)⟩

private theorem bounded_128 : box_128.Contains (((11057/500000:ℚ)):ℝ) := RatInterval.point_contains (11057/500000:ℚ)

private def box_129 : RatInterval := ⟨(88461/1000000:ℚ), (88461/1000000:ℚ)⟩

private theorem bounded_129 : box_129.Contains (((88461/1000000:ℚ)):ℝ) := RatInterval.point_contains (88461/1000000:ℚ)

private def box_130 : RatInterval := ⟨(1481/5000:ℚ), (1481/5000:ℚ)⟩

private theorem bounded_130 : box_130.Contains (((1481/5000:ℚ)):ℝ) := RatInterval.point_contains (1481/5000:ℚ)

private def box_131 : RatInterval := ⟨(17667/1000000000:ℚ), (17667/1000000000:ℚ)⟩

private theorem bounded_131 : box_131.Contains (((17667/1000000000:ℚ)):ℝ) := RatInterval.point_contains (17667/1000000000:ℚ)

private def box_132 : RatInterval := ⟨(913/1000:ℚ), (913/1000:ℚ)⟩

private theorem bounded_132 : box_132.Contains ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_126) (by decide +kernel) (by decide +kernel)

private def box_133 : RatInterval := ⟨(4232410661587/10000000000000:ℚ), (2116205330847/5000000000000:ℚ)⟩

private theorem bounded_133 : box_133.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_132 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_134 : RatInterval := ⟨(2055566128953/10000000000000:ℚ), (1027783064503/5000000000000:ℚ)⟩

private theorem bounded_134 : box_134.Contains ((((87/1000:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_126 bounded_133 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_135 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_135 : box_135.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_136 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_136 : box_136.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_135 (by decide +kernel) (by decide +kernel)

private def lower_137 : PowerIntervalCertificate := ⟨⟨(221085709193/10000000000000:ℚ), (55272761563/2500000000000:ℚ)⟩, ⟨2055566128953, 1250000000000, -3⟩, ⟨221085709193, 156250000000, -6⟩, ⟨55272761563, 39062500000, -6⟩⟩
private def upper_137 : PowerIntervalCertificate := ⟨⟨(221085709207/10000000000000:ℚ), (110545523133/5000000000000:ℚ)⟩, ⟨1027783064503, 625000000000, -3⟩, ⟨221085709207, 156250000000, -6⟩, ⟨110545523133, 78125000000, -6⟩⟩

private def box_137 : RatInterval := ⟨(221085709193/10000000000000:ℚ), (110545523133/5000000000000:ℚ)⟩

private theorem bounded_137 : box_137.Contains (((((87/1000:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_137) (right:=upper_137) bounded_134 bounded_136 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_138 : RatInterval := ⟨(24476867/5000000000000:ℚ), (54290807/10000000000000:ℚ)⟩

private theorem bounded_138 : box_138.Contains ((((11057/500000:ℚ)):ℝ) - (((((87/1000:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_128 bounded_137) (by decide +kernel) (by decide +kernel)

private def box_139 : RatInterval := ⟨(11057/250000:ℚ), (11057/250000:ℚ)⟩

private theorem bounded_139 : box_139.Contains ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_128 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_140 : RatInterval := ⟨(44233/1000000:ℚ), (44233/1000000:ℚ)⟩

private theorem bounded_140 : box_140.Contains ((((88461/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_129 bounded_139) (by decide +kernel) (by decide +kernel)

private def box_141 : RatInterval := ⟨(913/1000:ℚ), (913/1000:ℚ)⟩

private theorem bounded_141 : box_141.Contains ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_126) (by decide +kernel) (by decide +kernel)

private def box_142 : RatInterval := ⟨(952902519167/10000000000000:ℚ), (7444550931/78125000000:ℚ)⟩

private theorem bounded_142 : box_142.Contains ((((87/1000:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_126 bounded_141 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_143 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_143 : box_143.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_144 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_144 : box_144.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_143 (by decide +kernel) (by decide +kernel)

private def lower_145 : PowerIntervalCertificate := ⟨⟨(1734063803/500000000000:ℚ), (34682520129/10000000000000:ℚ)⟩, ⟨952902519167, 625000000000, -4⟩, ⟨1734063803, 976562500, -9⟩, ⟨34682520129, 19531250000, -9⟩⟩
private def upper_145 : PowerIntervalCertificate := ⟨⟨(1734063803/500000000000:ℚ), (3468252013/1000000000000:ℚ)⟩, ⟨7444550931, 4882812500, -4⟩, ⟨1734063803, 976562500, -9⟩, ⟨3468252013, 1953125000, -9⟩⟩

private def box_145 : RatInterval := ⟨(1734063803/500000000000:ℚ), (3468252013/1000000000000:ℚ)⟩

private theorem bounded_145 : box_145.Contains (((((87/1000:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_145) (right:=upper_145) bounded_142 bounded_144 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_146 : RatInterval := ⟨(40764747987/1000000000000:ℚ), (20382436197/500000000000:ℚ)⟩

private theorem bounded_146 : box_146.Contains (((((88461/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) - (((((87/1000:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_140 bounded_145) (by decide +kernel) (by decide +kernel)

private def box_147 : RatInterval := ⟨(3962406251777/5000000000000:ℚ), (7924812503609/10000000000000:ℚ)⟩

private theorem bounded_147 : box_147.Contains (criticalQ / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_148 : RatInterval := ⟨(2075187496391/10000000000000:ℚ), (1037593748223/5000000000000:ℚ)⟩

private theorem bounded_148 : box_148.Contains ((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_147) (by decide +kernel) (by decide +kernel)

private def box_149 : RatInterval := ⟨(90270656093/5000000000000:ℚ), (180541312191/10000000000000:ℚ)⟩

private theorem bounded_149 : box_149.Contains (((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_148 bounded_126 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_150 : RatInterval := ⟨(689458687809/5000000000000:ℚ), (344729343907/2500000000000:ℚ)⟩

private theorem bounded_150 : box_150.Contains (criticalQ * (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_126 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_151 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_151 : box_151.Contains ((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_152 : RatInterval := ⟨(913/1000:ℚ), (913/1000:ℚ)⟩

private theorem bounded_152 : box_152.Contains ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_126) (by decide +kernel) (by decide +kernel)

private def box_153 : RatInterval := ⟨(4232410661587/5000000000000:ℚ), (8464821323387/10000000000000:ℚ)⟩

private theorem bounded_153 : box_153.Contains (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_151 bounded_152 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_154 : RatInterval := ⟨(1628997616061/10000000000000:ℚ), (814498808057/5000000000000:ℚ)⟩

private theorem bounded_154 : box_154.Contains ((criticalQ * (((87/1000:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_150 bounded_153 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_155 : RatInterval := ⟨(38188416791883/10000000000000:ℚ), (38188416793121/10000000000000:ℚ)⟩

private theorem bounded_155 : box_155.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_156 : RatInterval := ⟨(250271/65536:ℚ), (7821/2048:ℚ)⟩

private theorem bounded_156 : box_156.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_155 (by decide +kernel) (by decide +kernel)

private def lower_157 : PowerIntervalCertificate := ⟨⟨(9782373773/10000000000000:ℚ), (9782644643/10000000000000:ℚ)⟩, ⟨1628997616061, 1250000000000, -3⟩, ⟨9782373773, 9765625000, -10⟩, ⟨9782644643, 9765625000, -10⟩⟩
private def upper_157 : PowerIntervalCertificate := ⟨⟨(4891186887/5000000000000:ℚ), (2445661161/2500000000000:ℚ)⟩, ⟨814498808057, 625000000000, -3⟩, ⟨4891186887, 4882812500, -10⟩, ⟨2445661161, 2441406250, -10⟩⟩

private def box_157 : RatInterval := ⟨(9782373773/10000000000000:ℚ), (2445661161/2500000000000:ℚ)⟩

private theorem bounded_157 : box_157.Contains (((criticalQ * (((87/1000:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_157) (right:=upper_157) bounded_154 bounded_156 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_158 : RatInterval := ⟨(176612259/10000000000000:ℚ), (176617151/10000000000000:ℚ)⟩

private theorem bounded_158 : box_158.Contains ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((87/1000:ℚ)):ℝ)) * (((criticalQ * (((87/1000:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_149 bounded_157 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_159 : RatInterval := ⟨(52849/10000000000000:ℚ), (57741/10000000000000:ℚ)⟩

private theorem bounded_159 : box_159.Contains ((((17667/1000000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((87/1000:ℚ)):ℝ)) * (((criticalQ * (((87/1000:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_131 bounded_158) (by decide +kernel) (by decide +kernel)

private def box_160 : RatInterval := ⟨(488943/500000:ℚ), (488943/500000:ℚ)⟩

private theorem bounded_160 : box_160.Contains ((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_128) (by decide +kernel) (by decide +kernel)

private def lower_161 : PowerIntervalCertificate := ⟨⟨(4935020740473/5000000000000:ℚ), (1233755185119/1250000000000:ℚ)⟩, ⟨488943, 250000, -1⟩, ⟨4935020740473, 2500000000000, -1⟩, ⟨1233755185119, 625000000000, -1⟩⟩
private def upper_161 : PowerIntervalCertificate := ⟨⟨(4935020740473/5000000000000:ℚ), (1233755185119/1250000000000:ℚ)⟩, ⟨488943, 250000, -1⟩, ⟨4935020740473, 2500000000000, -1⟩, ⟨1233755185119, 625000000000, -1⟩⟩

private def box_161 : RatInterval := ⟨(4935020740473/5000000000000:ℚ), (1233755185119/1250000000000:ℚ)⟩

private theorem bounded_161 : box_161.Contains (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_161) (right:=upper_161) bounded_160 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_162 : RatInterval := ⟨(3773839389773/5000000000000:ℚ), (235864961861/312500000000:ℚ)⟩

private theorem bounded_162 : box_162.Contains ((((13/17:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_127 bounded_161 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_163 : RatInterval := ⟨(129358607407/10000000000000:ℚ), (12935860741/1000000000000:ℚ)⟩

private theorem bounded_163 : box_163.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_128 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_164 : RatInterval := ⟨(11057/250000:ℚ), (11057/250000:ℚ)⟩

private theorem bounded_164 : box_164.Contains ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_128 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_165 : RatInterval := ⟨(238943/250000:ℚ), (238943/250000:ℚ)⟩

private theorem bounded_165 : box_165.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_164) (by decide +kernel) (by decide +kernel)

private def lower_166 : PowerIntervalCertificate := ⟨⟨(9814005549343/10000000000000:ℚ), (9814005549351/10000000000000:ℚ)⟩, ⟨238943, 125000, -1⟩, ⟨9814005549343, 5000000000000, -1⟩, ⟨9814005549351, 5000000000000, -1⟩⟩
private def upper_166 : PowerIntervalCertificate := ⟨⟨(9814005549343/10000000000000:ℚ), (9814005549351/10000000000000:ℚ)⟩, ⟨238943, 125000, -1⟩, ⟨9814005549343, 5000000000000, -1⟩, ⟨9814005549351, 5000000000000, -1⟩⟩

private def box_166 : RatInterval := ⟨(9814005549343/10000000000000:ℚ), (9814005549351/10000000000000:ℚ)⟩

private theorem bounded_166 : box_166.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_166) (right:=upper_166) bounded_165 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_167 : RatInterval := ⟨(106727310349/1250000000000:ℚ), (426909241397/5000000000000:ℚ)⟩

private theorem bounded_167 : box_167.Contains ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_126 bounded_166 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_168 : RatInterval := ⟨(757529908369/5000000000000:ℚ), (757529908389/5000000000000:ℚ)⟩

private theorem bounded_168 : box_168.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) / ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_163 bounded_167 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_169 : RatInterval := ⟨(377038685173/625000000000:ℚ), (3016309481407/5000000000000:ℚ)⟩

private theorem bounded_169 : box_169.Contains (((((13/17:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) / ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_162 bounded_168) (by decide +kernel) (by decide +kernel)

private def box_170 : RatInterval := ⟨(11057/250000:ℚ), (11057/250000:ℚ)⟩

private theorem bounded_170 : box_170.Contains ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_128 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_171 : RatInterval := ⟨(132689/1000000:ℚ), (132689/1000000:ℚ)⟩

private theorem bounded_171 : box_171.Contains ((((88461/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_129 bounded_170) (by decide +kernel) (by decide +kernel)

private def lower_172 : PowerIntervalCertificate := ⟨⟨(9588294033/31250000000:ℚ), (3068254090629/10000000000000:ℚ)⟩, ⟨132689, 125000, -3⟩, ⟨9588294033, 7812500000, -2⟩, ⟨3068254090629, 2500000000000, -2⟩⟩
private def upper_172 : PowerIntervalCertificate := ⟨⟨(9588294033/31250000000:ℚ), (3068254090629/10000000000000:ℚ)⟩, ⟨132689, 125000, -3⟩, ⟨9588294033, 7812500000, -2⟩, ⟨3068254090629, 2500000000000, -2⟩⟩

private def box_172 : RatInterval := ⟨(9588294033/31250000000:ℚ), (3068254090629/10000000000000:ℚ)⟩

private theorem bounded_172 : box_172.Contains (((((88461/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_172) (right:=upper_172) bounded_171 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_173 : RatInterval := ⟨(2964364872139/10000000000000:ℚ), (1482182436127/5000000000000:ℚ)⟩

private theorem bounded_173 : box_173.Contains ((((((13/17:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) / ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((88461/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_169 bounded_172) (by decide +kernel) (by decide +kernel)

private def box_174 : RatInterval := ⟨(2364872139/10000000000000:ℚ), (1182436127/5000000000000:ℚ)⟩

private theorem bounded_174 : box_174.Contains (((((((13/17:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) / ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((88461/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((1481/5000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_173 bounded_130) (by decide +kernel) (by decide +kernel)

private def box_175 : RatInterval := ⟨(128847/5000000:ℚ), (128847/5000000:ℚ)⟩

private theorem bounded_175 : box_175.Contains ((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_130 bounded_126 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_176 : RatInterval := ⟨(13547556456659/5000000000000:ℚ), (5419022582799/2000000000000:ℚ)⟩

private theorem bounded_176 : box_176.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_177 : RatInterval := ⟨(88785/32768:ℚ), (177571/65536:ℚ)⟩

private theorem bounded_177 : box_177.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_176 (by decide +kernel) (by decide +kernel)

private def lower_178 : PowerIntervalCertificate := ⟨⟨(123822007/2500000000000:ℚ), (495315681/10000000000000:ℚ)⟩, ⟨128847, 78125, -6⟩, ⟨1981152112, 1220703125, -15⟩, ⟨1981262724, 1220703125, -15⟩⟩
private def upper_178 : PowerIntervalCertificate := ⟨⟨(123822007/2500000000000:ℚ), (495315681/10000000000000:ℚ)⟩, ⟨128847, 78125, -6⟩, ⟨1981152112, 1220703125, -15⟩, ⟨1981262724, 1220703125, -15⟩⟩

private def box_178 : RatInterval := ⟨(123822007/2500000000000:ℚ), (495315681/10000000000000:ℚ)⟩

private theorem bounded_178 : box_178.Contains (((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_178) (right:=upper_178) bounded_175 bounded_177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_179 : RatInterval := ⟨(34190225827/20000000000:ℚ), (4273778228453/2500000000000:ℚ)⟩

private theorem bounded_179 : box_179.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_180 : RatInterval := ⟨(56017/32768:ℚ), (112035/65536:ℚ)⟩

private theorem bounded_180 : box_180.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_179 (by decide +kernel) (by decide +kernel)

private def lower_181 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩
private def upper_181 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩

private def box_181 : RatInterval := ⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩

private theorem bounded_181 : box_181.Contains ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_181) (right:=upper_181) bounded_3 bounded_180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_182 : RatInterval := ⟨(151440753/5000000000000:ℚ), (75724937/2500000000000:ℚ)⟩

private theorem bounded_182 : box_182.Contains ((((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_178 bounded_181 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_183 : RatInterval := ⟨(177174323/10000000000000:ℚ), (35436999/2000000000000:ℚ)⟩

private theorem bounded_183 : box_183.Contains ((criticalQ - (((1:ℚ)):ℝ)) * ((((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_182 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_184 : RatInterval := ⟨(504323/10000000000000:ℚ), (102999/2000000000000:ℚ)⟩

private theorem bounded_184 : box_184.Contains (((criticalQ - (((1:ℚ)):ℝ)) * ((((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((17667/1000000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_183 bounded_131) (by decide +kernel) (by decide +kernel)

theorem high_edge_numeric_2_localization : 0<((((11057/500000:ℚ)):ℝ) - (((((87/1000:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_138.lo:ℝ) := by norm_num [box_138]
  exact h.trans_le bounded_138.1

theorem high_edge_numeric_2_omitted : 0<(((((88461/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) - (((((87/1000:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_146.lo:ℝ) := by norm_num [box_146]
  exact h.trans_le bounded_146.1

theorem high_edge_numeric_2_excess : 0<((((17667/1000000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((87/1000:ℚ)):ℝ)) * (((criticalQ * (((87/1000:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((87/1000:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := by
  have h : (0:ℝ)<(box_159.lo:ℝ) := by norm_num [box_159]
  exact h.trans_le bounded_159.1

theorem high_edge_numeric_2_gradient : 0<(((((((13/17:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((11057/500000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((11057/500000:ℚ)):ℝ)) / ((((87/1000:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((88461/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((11057/500000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((1481/5000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_174.lo:ℝ) := by norm_num [box_174]
  exact h.trans_le bounded_174.1

theorem high_edge_numeric_2_gain : 0<(((criticalQ - (((1:ℚ)):ℝ)) * ((((((1481/5000:ℚ)):ℝ) * (((87/1000:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((17667/1000000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_184.lo:ℝ) := by norm_num [box_184]
  exact h.trans_le bounded_184.1

private def box_185 : RatInterval := ⟨(9/100:ℚ), (9/100:ℚ)⟩

private theorem bounded_185 : box_185.Contains (((9/100:ℚ)):ℝ) := RatInterval.point_contains (9/100:ℚ)

private def box_186 : RatInterval := ⟨(70/87:ℚ), (70/87:ℚ)⟩

private theorem bounded_186 : box_186.Contains (((70/87:ℚ)):ℝ) := RatInterval.point_contains (70/87:ℚ)

private def box_187 : RatInterval := ⟨(24187/1000000:ℚ), (24187/1000000:ℚ)⟩

private theorem bounded_187 : box_187.Contains (((24187/1000000:ℚ)):ℝ) := RatInterval.point_contains (24187/1000000:ℚ)

private def box_188 : RatInterval := ⟨(96753/1000000:ℚ), (96753/1000000:ℚ)⟩

private theorem bounded_188 : box_188.Contains (((96753/1000000:ℚ)):ℝ) := RatInterval.point_contains (96753/1000000:ℚ)

private def box_189 : RatInterval := ⟨(613/2000:ℚ), (613/2000:ℚ)⟩

private theorem bounded_189 : box_189.Contains (((613/2000:ℚ)):ℝ) := RatInterval.point_contains (613/2000:ℚ)

private def box_190 : RatInterval := ⟨(2633/125000000:ℚ), (2633/125000000:ℚ)⟩

private theorem bounded_190 : box_190.Contains (((2633/125000000:ℚ)):ℝ) := RatInterval.point_contains (2633/125000000:ℚ)

private def box_191 : RatInterval := ⟨(91/100:ℚ), (91/100:ℚ)⟩

private theorem bounded_191 : box_191.Contains ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_185) (by decide +kernel) (by decide +kernel)

private def box_192 : RatInterval := ⟨(4218503507167/10000000000000:ℚ), (2109251753637/5000000000000:ℚ)⟩

private theorem bounded_192 : box_192.Contains (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_7 bounded_191 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_193 : RatInterval := ⟨(1066728993407/5000000000000:ℚ), (2133457986869/10000000000000:ℚ)⟩

private theorem bounded_193 : box_193.Contains ((((9/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_185 bounded_192 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_194 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_194 : box_194.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_195 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_195 : box_195.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_194 (by decide +kernel) (by decide +kernel)

private def lower_196 : PowerIntervalCertificate := ⟨⟨(120906384903/5000000000000:ℚ), (7556827187/312500000000:ℚ)⟩, ⟨1066728993407, 625000000000, -3⟩, ⟨120906384903, 78125000000, -6⟩, ⟨7556827187, 4882812500, -6⟩⟩
private def upper_196 : PowerIntervalCertificate := ⟨⟨(241812769821/10000000000000:ℚ), (241818469999/10000000000000:ℚ)⟩, ⟨2133457986869, 1250000000000, -3⟩, ⟨241812769821, 156250000000, -6⟩, ⟨241818469999, 156250000000, -6⟩⟩

private def box_196 : RatInterval := ⟨(120906384903/5000000000000:ℚ), (241818469999/10000000000000:ℚ)⟩

private theorem bounded_196 : box_196.Contains (((((9/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_196) (right:=upper_196) bounded_193 bounded_195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_197 : RatInterval := ⟨(51530001/10000000000000:ℚ), (28615097/5000000000000:ℚ)⟩

private theorem bounded_197 : box_197.Contains ((((24187/1000000:ℚ)):ℝ) - (((((9/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_187 bounded_196) (by decide +kernel) (by decide +kernel)

private def box_198 : RatInterval := ⟨(24187/500000:ℚ), (24187/500000:ℚ)⟩

private theorem bounded_198 : box_198.Contains ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_187 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_199 : RatInterval := ⟨(48379/1000000:ℚ), (48379/1000000:ℚ)⟩

private theorem bounded_199 : box_199.Contains ((((96753/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_188 bounded_198) (by decide +kernel) (by decide +kernel)

private def box_200 : RatInterval := ⟨(91/100:ℚ), (91/100:ℚ)⟩

private theorem bounded_200 : box_200.Contains ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_185) (by decide +kernel) (by decide +kernel)

private def box_201 : RatInterval := ⟨(98901098901/1000000000000:ℚ), (989010989011/10000000000000:ℚ)⟩

private theorem bounded_201 : box_201.Contains ((((9/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_185 bounded_200 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_202 : RatInterval := ⟨(24094208395941/10000000000000:ℚ), (24094208396561/10000000000000:ℚ)⟩

private theorem bounded_202 : box_202.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_203 : RatInterval := ⟨(157903/65536:ℚ), (9869/4096:ℚ)⟩

private theorem bounded_203 : box_203.Contains ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_202 (by decide +kernel) (by decide +kernel)

private def lower_204 : PowerIntervalCertificate := ⟨⟨(4741586111/1250000000000:ℚ), (18967014031/5000000000000:ℚ)⟩, ⟨98901098901, 62500000000, -4⟩, ⟨4741586111, 2441406250, -9⟩, ⟨18967014031, 9765625000, -9⟩⟩
private def upper_204 : PowerIntervalCertificate := ⟨⟨(4741586111/1250000000000:ℚ), (18967014031/5000000000000:ℚ)⟩, ⟨989010989011, 625000000000, -4⟩, ⟨4741586111, 2441406250, -9⟩, ⟨18967014031, 9765625000, -9⟩⟩

private def box_204 : RatInterval := ⟨(4741586111/1250000000000:ℚ), (18967014031/5000000000000:ℚ)⟩

private theorem bounded_204 : box_204.Contains (((((9/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_204) (right:=upper_204) bounded_201 bounded_203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_205 : RatInterval := ⟨(222927985969/5000000000000:ℚ), (55732163889/1250000000000:ℚ)⟩

private theorem bounded_205 : box_205.Contains (((((96753/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) - (((((9/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_199 bounded_204) (by decide +kernel) (by decide +kernel)

private def box_206 : RatInterval := ⟨(3962406251777/5000000000000:ℚ), (7924812503609/10000000000000:ℚ)⟩

private theorem bounded_206 : box_206.Contains (criticalQ / (((2:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_2 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_207 : RatInterval := ⟨(2075187496391/10000000000000:ℚ), (1037593748223/5000000000000:ℚ)⟩

private theorem bounded_207 : box_207.Contains ((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_206) (by decide +kernel) (by decide +kernel)

private def box_208 : RatInterval := ⟨(7470674987/400000000000:ℚ), (186766874681/10000000000000:ℚ)⟩

private theorem bounded_208 : box_208.Contains (((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_207 bounded_185 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_209 : RatInterval := ⟨(1426466250639/10000000000000:ℚ), (28529325013/200000000000:ℚ)⟩

private theorem bounded_209 : box_209.Contains (criticalQ * (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_0 bounded_185 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_210 : RatInterval := ⟨(927143627949/1000000000000:ℚ), (4635718139861/5000000000000:ℚ)⟩

private theorem bounded_210 : box_210.Contains ((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_7 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_211 : RatInterval := ⟨(91/100:ℚ), (91/100:ℚ)⟩

private theorem bounded_211 : box_211.Contains ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_185) (by decide +kernel) (by decide +kernel)

private def box_212 : RatInterval := ⟨(1687401402867/2000000000000:ℚ), (2109251753637/2500000000000:ℚ)⟩

private theorem bounded_212 : box_212.Contains (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_210 bounded_211 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_213 : RatInterval := ⟨(169072545297/1000000000000:ℚ), (1690725453027/10000000000000:ℚ)⟩

private theorem bounded_213 : box_213.Contains ((criticalQ * (((9/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_209 bounded_212 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_214 : RatInterval := ⟨(38188416791883/10000000000000:ℚ), (38188416793121/10000000000000:ℚ)⟩

private theorem bounded_214 : box_214.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_215 : RatInterval := ⟨(250271/65536:ℚ), (7821/2048:ℚ)⟩

private theorem bounded_215 : box_215.Contains (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_of_endpoints bounded_214 (by decide +kernel) (by decide +kernel)

private def lower_216 : PowerIntervalCertificate := ⟨⟨(11275316251/10000000000000:ℚ), (11275622061/10000000000000:ℚ)⟩, ⟨169072545297, 125000000000, -3⟩, ⟨11275316251, 9765625000, -10⟩, ⟨11275622061, 9765625000, -10⟩⟩
private def upper_216 : PowerIntervalCertificate := ⟨⟨(11275316253/10000000000000:ℚ), (5637811031/5000000000000:ℚ)⟩, ⟨1690725453027, 1250000000000, -3⟩, ⟨11275316253, 9765625000, -10⟩, ⟨5637811031, 4882812500, -10⟩⟩

private def box_216 : RatInterval := ⟨(11275316251/10000000000000:ℚ), (5637811031/5000000000000:ℚ)⟩

private theorem bounded_216 : box_216.Contains (((criticalQ * (((9/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_rpow_of_certificates (left:=lower_216) (right:=upper_216) bounded_213 bounded_215 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_217 : RatInterval := ⟨(210585557/10000000000000:ℚ), (21059127/1000000000000:ℚ)⟩

private theorem bounded_217 : box_217.Contains ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((9/100:ℚ)):ℝ)) * (((criticalQ * (((9/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_208 bounded_216 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_218 : RatInterval := ⟨(4873/1000000000000:ℚ), (54443/10000000000000:ℚ)⟩

private theorem bounded_218 : box_218.Contains ((((2633/125000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((9/100:ℚ)):ℝ)) * (((criticalQ * (((9/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_190 bounded_217) (by decide +kernel) (by decide +kernel)

private def box_219 : RatInterval := ⟨(975813/1000000:ℚ), (975813/1000000:ℚ)⟩

private theorem bounded_219 : box_219.Contains ((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_187) (by decide +kernel) (by decide +kernel)

private def lower_220 : PowerIntervalCertificate := ⟨⟨(246444918727/250000000000:ℚ), (1971559349817/2000000000000:ℚ)⟩, ⟨975813, 500000, -1⟩, ⟨246444918727, 125000000000, -1⟩, ⟨1971559349817, 1000000000000, -1⟩⟩
private def upper_220 : PowerIntervalCertificate := ⟨⟨(246444918727/250000000000:ℚ), (1971559349817/2000000000000:ℚ)⟩, ⟨975813, 500000, -1⟩, ⟨246444918727, 125000000000, -1⟩, ⟨1971559349817, 1000000000000, -1⟩⟩

private def box_220 : RatInterval := ⟨(246444918727/250000000000:ℚ), (1971559349817/2000000000000:ℚ)⟩

private theorem bounded_220 : box_220.Contains (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_220) (right:=upper_220) bounded_219 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_221 : RatInterval := ⟨(1982890150677/2500000000000:ℚ), (7931560602713/10000000000000:ℚ)⟩

private theorem bounded_221 : box_221.Contains ((((70/87:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_186 bounded_220 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_222 : RatInterval := ⟨(70742440023/5000000000000:ℚ), (2829697601/200000000000:ℚ)⟩

private theorem bounded_222 : box_222.Contains ((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_187 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_223 : RatInterval := ⟨(24187/500000:ℚ), (24187/500000:ℚ)⟩

private theorem bounded_223 : box_223.Contains ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_187 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_224 : RatInterval := ⟨(475813/500000:ℚ), (475813/500000:ℚ)⟩

private theorem bounded_224 : box_224.Contains ((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_1 bounded_223) (by decide +kernel) (by decide +kernel)

private def lower_225 : PowerIntervalCertificate := ⟨⟨(4898157108237/5000000000000:ℚ), (4898157108241/5000000000000:ℚ)⟩, ⟨475813, 250000, -1⟩, ⟨4898157108237, 2500000000000, -1⟩, ⟨4898157108241, 2500000000000, -1⟩⟩
private def upper_225 : PowerIntervalCertificate := ⟨⟨(4898157108237/5000000000000:ℚ), (4898157108241/5000000000000:ℚ)⟩, ⟨475813, 250000, -1⟩, ⟨4898157108237, 2500000000000, -1⟩, ⟨4898157108241, 2500000000000, -1⟩⟩

private def box_225 : RatInterval := ⟨(4898157108237/5000000000000:ℚ), (4898157108241/5000000000000:ℚ)⟩

private theorem bounded_225 : box_225.Contains (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)) := RatInterval.contains_rpow_of_certificates (left:=lower_225) (right:=upper_225) bounded_224 bounded_5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_226 : RatInterval := ⟨(440834139741/5000000000000:ℚ), (220417069871/2500000000000:ℚ)⟩

private theorem bounded_226 : box_226.Contains ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_185 bounded_225 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_227 : RatInterval := ⟨(1604740505451/10000000000000:ℚ), (1604740505501/10000000000000:ℚ)⟩

private theorem bounded_227 : box_227.Contains (((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) / ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_222 bounded_226 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_228 : RatInterval := ⟨(6326820097207/10000000000000:ℚ), (3163410048631/5000000000000:ℚ)⟩

private theorem bounded_228 : box_228.Contains (((((70/87:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) / ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_221 bounded_227) (by decide +kernel) (by decide +kernel)

private def box_229 : RatInterval := ⟨(24187/500000:ℚ), (24187/500000:ℚ)⟩

private theorem bounded_229 : box_229.Contains ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_2 bounded_187 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_230 : RatInterval := ⟨(145127/1000000:ℚ), (145127/1000000:ℚ)⟩

private theorem bounded_230 : box_230.Contains ((((96753/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_add bounded_188 bounded_229) (by decide +kernel) (by decide +kernel)

private def lower_231 : PowerIntervalCertificate := ⟨⟨(3233360594983/10000000000000:ℚ), (3233360595053/10000000000000:ℚ)⟩, ⟨145127, 125000, -3⟩, ⟨3233360594983, 2500000000000, -2⟩, ⟨3233360595053, 2500000000000, -2⟩⟩
private def upper_231 : PowerIntervalCertificate := ⟨⟨(3233360594983/10000000000000:ℚ), (3233360595053/10000000000000:ℚ)⟩, ⟨145127, 125000, -3⟩, ⟨3233360594983, 2500000000000, -2⟩, ⟨3233360595053, 2500000000000, -2⟩⟩

private def box_231 : RatInterval := ⟨(3233360594983/10000000000000:ℚ), (3233360595053/10000000000000:ℚ)⟩

private theorem bounded_231 : box_231.Contains (((((96753/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_rpow_of_certificates (left:=lower_231) (right:=upper_231) bounded_230 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_232 : RatInterval := ⟨(1546729751077/5000000000000:ℚ), (3093459502279/10000000000000:ℚ)⟩

private theorem bounded_232 : box_232.Contains ((((((70/87:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) / ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((96753/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_228 bounded_231) (by decide +kernel) (by decide +kernel)

private def box_233 : RatInterval := ⟨(14229751077/5000000000000:ℚ), (28459502279/10000000000000:ℚ)⟩

private theorem bounded_233 : box_233.Contains (((((((70/87:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) / ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((96753/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((613/2000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_232 bounded_189) (by decide +kernel) (by decide +kernel)

private def box_234 : RatInterval := ⟨(5517/200000:ℚ), (5517/200000:ℚ)⟩

private theorem bounded_234 : box_234.Contains ((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_189 bounded_185 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_235 : RatInterval := ⟨(13547556456659/5000000000000:ℚ), (5419022582799/2000000000000:ℚ)⟩

private theorem bounded_235 : box_235.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_0 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_236 : RatInterval := ⟨(88785/32768:ℚ), (177571/65536:ℚ)⟩

private theorem bounded_236 : box_236.Contains (criticalQ / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_235 (by decide +kernel) (by decide +kernel)

private def lower_237 : PowerIntervalCertificate := ⟨⟨(595627469/10000000000000:ℚ), (119132021/2000000000000:ℚ)⟩, ⟨5517, 3125, -6⟩, ⟨2382509876, 1220703125, -15⟩, ⟨476528084, 244140625, -15⟩⟩
private def upper_237 : PowerIntervalCertificate := ⟨⟨(595627469/10000000000000:ℚ), (119132021/2000000000000:ℚ)⟩, ⟨5517, 3125, -6⟩, ⟨2382509876, 1220703125, -15⟩, ⟨476528084, 244140625, -15⟩⟩

private def box_237 : RatInterval := ⟨(595627469/10000000000000:ℚ), (119132021/2000000000000:ℚ)⟩

private theorem bounded_237 : box_237.Contains (((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_237) (right:=upper_237) bounded_234 bounded_236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_238 : RatInterval := ⟨(34190225827/20000000000:ℚ), (4273778228453/2500000000000:ℚ)⟩

private theorem bounded_238 : box_238.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_1 bounded_4 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_239 : RatInterval := ⟨(56017/32768:ℚ), (112035/65536:ℚ)⟩

private theorem bounded_239 : box_239.Contains ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))) := RatInterval.contains_of_endpoints bounded_238 (by decide +kernel) (by decide +kernel)

private def lower_240 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩
private def upper_240 : PowerIntervalCertificate := ⟨⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩, ⟨4, 3, 0⟩, ⟨16352462684463, 10000000000000, 0⟩, ⟨16352534466703, 10000000000000, 0⟩⟩

private def box_240 : RatInterval := ⟨(16352462684463/10000000000000:ℚ), (16352534466703/10000000000000:ℚ)⟩

private theorem bounded_240 : box_240.Contains ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))) := RatInterval.contains_rpow_of_certificates (left:=lower_240) (right:=upper_240) bounded_3 bounded_239 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def box_241 : RatInterval := ⟨(364241683/10000000000000:ℚ), (364263241/10000000000000:ℚ)⟩

private theorem bounded_241 : box_241.Contains ((((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ))))) := RatInterval.contains_of_endpoints (RatInterval.contains_divNonneg bounded_237 bounded_240 (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_242 : RatInterval := ⟨(8522709/400000000000:ℚ), (213080337/10000000000000:ℚ)⟩

private theorem bounded_242 : box_242.Contains ((criticalQ - (((1:ℚ)):ℝ)) * ((((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) := RatInterval.contains_of_endpoints (RatInterval.contains_mulNonneg bounded_4 bounded_241 (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

private def box_243 : RatInterval := ⟨(97109/400000000000:ℚ), (2440337/10000000000000:ℚ)⟩

private theorem bounded_243 : box_243.Contains (((criticalQ - (((1:ℚ)):ℝ)) * ((((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((2633/125000000:ℚ)):ℝ)) := RatInterval.contains_of_endpoints (RatInterval.contains_sub bounded_242 bounded_190) (by decide +kernel) (by decide +kernel)

theorem high_edge_numeric_3_localization : 0<((((24187/1000000:ℚ)):ℝ) - (((((9/100:ℚ)):ℝ) / (((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ)) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_197.lo:ℝ) := by norm_num [box_197]
  exact h.trans_le bounded_197.1

theorem high_edge_numeric_3_omitted : 0<(((((96753/1000000:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) - (((((9/100:ℚ)):ℝ) / ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ))) ^ ((((1:ℚ)):ℝ) / ((((2:ℚ)):ℝ) - criticalQ)))) := by
  have h : (0:ℝ)<(box_205.lo:ℝ) := by norm_num [box_205]
  exact h.trans_le bounded_205.1

theorem high_edge_numeric_3_excess : 0<((((2633/125000000:ℚ)):ℝ) - ((((((1:ℚ)):ℝ) - (criticalQ / (((2:ℚ)):ℝ))) * (((9/100:ℚ)):ℝ)) * (((criticalQ * (((9/100:ℚ)):ℝ)) / (((((2:ℚ)):ℝ) * ((criticalQ * (criticalQ - (((1:ℚ)):ℝ))) / (((2:ℚ)):ℝ))) * ((((1:ℚ)):ℝ) - (((9/100:ℚ)):ℝ)))) ^ (criticalQ / ((((2:ℚ)):ℝ) - criticalQ))))) := by
  have h : (0:ℝ)<(box_218.lo:ℝ) := by norm_num [box_218]
  exact h.trans_le bounded_218.1

theorem high_edge_numeric_3_gradient : 0<(((((((70/87:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - (((24187/1000000:ℚ)):ℝ)) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((criticalQ - (((1:ℚ)):ℝ)) * (((24187/1000000:ℚ)):ℝ)) / ((((9/100:ℚ)):ℝ) * (((((1:ℚ)):ℝ) - ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ ((((2:ℚ)):ℝ) - criticalQ))))) - (((((96753/1000000:ℚ)):ℝ) + ((((2:ℚ)):ℝ) * (((24187/1000000:ℚ)):ℝ))) ^ (criticalQ - (((1:ℚ)):ℝ)))) - (((613/2000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_233.lo:ℝ) := by norm_num [box_233]
  exact h.trans_le bounded_233.1

theorem high_edge_numeric_3_gain : 0<(((criticalQ - (((1:ℚ)):ℝ)) * ((((((613/2000:ℚ)):ℝ) * (((9/100:ℚ)):ℝ)) ^ (criticalQ / (criticalQ - (((1:ℚ)):ℝ)))) / ((((4/3:ℚ)):ℝ) ^ ((((1:ℚ)):ℝ) / (criticalQ - (((1:ℚ)):ℝ)))))) - (((2633/125000000:ℚ)):ℝ)) := by
  have h : (0:ℝ)<(box_243.lo:ℝ) := by norm_num [box_243]
  exact h.trans_le bounded_243.1

end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false
set_option maxHeartbeats 4000000

local notation "qC" => criticalQ

private theorem seam_edge_exponent_bounds : 3/2≤qC ∧ qC<2 := by
  obtain ⟨h₁,h₂⟩ := criticalQ_tight_rational_bounds
  exact ⟨(by norm_num : (3/2:ℝ)≤((780239/492276:ℚ):ℝ)).trans h₁,h₂.trans_lt (by norm_num)⟩

structure SeamHighEdgeBounds (E K D U Xi M : ℝ) : Prop where
  ePos : 0<E
  eHalf : E<1/2
  kNonneg : 0≤K
  dNonneg : 0≤D
  dSmall : 2*D<1
  xiNonneg : 0≤Xi
  mNonneg : 0≤M
  loc : (E/(qC*(qC-1)/2*(1-E)))^(1/(2-qC))≤D
  uSmall : 4*D≤U
  uLarge : 2*D+(E/(1-E))^(1/(2-qC))≤U
  excess : (1-qC/2)*E*(qC*E/(2*(qC*(qC-1)/2)*(1-E)))^(qC/(2-qC))≤M
  gradient : Xi≤K*(1-D)^(qC-1)-(qC-1)*D/(E*(1-2*D)^(2-qC))-(U+2*D)^(qC-1)
  gain : M≤(qC-1)*((Xi*E)^(qC/(qC-1))/(4/3:ℝ)^(1/(qC-1)))

private theorem seam_edge_gradient_constant : (2:ℝ)^(2-qC)=4/3 := by
  have h₂ := (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'
  have H : (2:ℝ)^qC=3 := by
    rw [Real.rpow_def_of_pos (show (0:ℝ)<2 by norm_num),criticalQ,
      show Real.log 2*(Real.log 3/Real.log 2)=Real.log 3 by field_simp [h₂],
      Real.exp_log (show (0:ℝ)<3 by norm_num)]
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2),show (2:ℝ)^(2:ℝ)=4 by norm_num,H]

private theorem seam_high_edge_normalized {E K D U Xi M ε σ η a t d : ℝ}
    (C : SeamHighEdgeBounds E K D U Xi M) (hε : 0<ε) (hE : ε≤E) (hK : K≤σ) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) (ht : 0≤t) (hd : 0≤d) (hNorm : t+d=1)
    (hPos : edgeBudgetValue qC ε σ η a t d<edgeScore qC ε σ η a t d (η*d)) :
    ∃ s,edgeScore qC ε σ η a t d s≤edgeBudgetValue qC ε σ η a t d := by
  obtain ⟨hq₁,hq₂⟩ := seam_edge_exponent_bounds
  have hq : 1<qC := (by norm_num : (1:ℝ)<3/2).trans_le hq₁
  have hE₁ : E<1 := C.eHalf.trans (by norm_num)
  have hGaps := edge_budget_gap qC ε σ η a t d
  have hGaps' : edgeLargeGap qC ε σ η t d<edgeSmallGap qC ε η a d := by
    linarith only [hPos,hGaps]
  have hPow : 1≤1/(2-qC) := (le_div_iff₀ (sub_pos.mpr hq₂)).mpr (by linarith only [hq])
  have hPow' : qC/(qC-1)≤2/(2-qC) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hq) (sub_pos.mpr hq₂)).2
    have H := mul_nonneg (sub_nonneg.mpr hq₁) (show 0≤qC+3/2 by linarith only [hq₁])
    nlinarith only [H]
  obtain ⟨hD,hA⟩ := edge_positive_defect_local hq hq₂ C.ePos hE₁ hε hE hw₀ hw₁ hη ht hd hNorm
    C.loc C.uSmall C.uLarge hGaps'
  have hRaw := edge_raw_excess_bound (a:=a) hq hq₂ C.ePos hE₁ hε hE hw₀ hw₁ hη.le ht hd hNorm C.excess
  have hU : 0≤U := (mul_nonneg (by norm_num) C.dNonneg).trans C.uSmall
  have hGrad := edge_gradient_large_imbalance hq hq₂ C.ePos hε.le hE hK C.kNonneg hη.le hw₀ hw₁ hd hNorm
    C.dNonneg C.dSmall hU hPow hD hA C.gradient
  have hGain := edge_descent_gain_scaled hq hq₂ C.ePos hε hE (by norm_num : (0:ℝ)<4/3)
    C.xiNonneg hGrad C.mNonneg hPow' C.gain
  obtain ⟨s,H⟩ := edge_score_descent (a:=a) (t:=t) (d:=d) (s:=η*d)
    hq hq₂.le seam_edge_gradient_constant.le hε.le hη.le hw₀ hw₁
  have hRaw' : M*(1-η^2)*(ε/E)^(2/(2-qC))≤M*(ε/E)^(2/(2-qC)) := by
    have H := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show 1-η^2≤1 by nlinarith only [sq_nonneg η]) C.mNonneg)
      (Real.rpow_nonneg (div_nonneg hε.le C.ePos.le) (2/(2-qC)))
    simpa only [mul_one] using H
  exact ⟨s,by linarith only [H,hRaw.trans hRaw',hGaps,hGain]⟩

private theorem seam_high_edge_positive_axes {E K D U Xi M ε σ η a t d : ℝ}
    (C : SeamHighEdgeBounds E K D U Xi M) (hε : 0<ε) (hE : ε≤E) (hK : K≤σ) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) (ht : 0≤t) (hd : 0≤d) :
    ∃ s,edgeScore qC ε σ η a t d s≤edgeBudgetValue qC ε σ η a t d := by
  by_cases hPos : edgeBudgetValue qC ε σ η a t d<edgeScore qC ε σ η a t d (η*d)
  · let c := t+d
    have hc : 0<c := by
      by_contra! N
      have ht' : t=0 := by dsimp [c] at N; linarith only [N,ht,hd]
      have hd' : d=0 := by dsimp [c] at N; linarith only [N,ht,hd]
      rw [ht',hd'] at hPos
      have hq : 0<qC := (by norm_num : (0:ℝ)<3/2).trans_le seam_edge_exponent_bounds.1
      have hzero : moment qC 0=0 := by simp only [moment,abs_zero,Real.zero_rpow hq.ne']
      simp only [edgeBudgetValue,edgeScore,mul_zero,add_zero,sub_zero,hzero,zero_add] at hPos
      nlinarith only [hPos]
    have adj (z : ℝ) : c*(z/c)=z := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    have hs : c*(η*(d/c))=η*d := by rw [←mul_assoc,mul_comm c η,mul_assoc,adj]
    have hN : t/c+d/c=1 := by rw [←add_div]; exact div_self hc.ne'
    have hRc : 0<moment qC c := Real.rpow_pos_of_pos (abs_pos.mpr hc.ne') _
    have hPos' : edgeBudgetValue qC ε σ η (a/c) (t/c) (d/c)<
        edgeScore qC ε σ η (a/c) (t/c) (d/c) (η*(d/c)) := by
      refine lt_of_mul_lt_mul_left ?_ hRc.le
      simpa only [←edgeScore_scale,←edgeBudgetValue_scale,adj,hs] using hPos
    obtain ⟨s,H⟩ := seam_high_edge_normalized C hε hE hK hη hw₀ hw₁
      (div_nonneg ht hc.le) (div_nonneg hd hc.le) hN hPos'
    refine ⟨c*s,?_⟩
    simpa only [←edgeScore_scale,←edgeBudgetValue_scale,adj] using mul_le_mul_of_nonneg_left H hRc.le
  · exact ⟨η*d,le_of_not_gt hPos⟩

theorem seam_high_edge_score {E K D U Xi M ε σ η a t d : ℝ}
    (C : SeamHighEdgeBounds E K D U Xi M) (hε : 0<ε) (hE : ε≤E) (hK : K≤σ) (hη : |η|<1)
    (hw₀ : 0≤1-ε+σ*ε) (hw₁ : 0≤1-ε-σ*ε) :
    ∃ s,edgeScore qC ε σ η a t d s≤edgeBudgetValue qC ε σ η a t d := by
  have flip (a' t' d' : ℝ) (ht : 0≤t') :
      ∃ s,edgeScore qC ε σ η a' t' d' s≤edgeBudgetValue qC ε σ η a' t' d' := by
    rcases le_total 0 d' with hd | hd
    · exact seam_high_edge_positive_axes C hε hE hK hη hw₀ hw₁ ht hd
    · have h' : |-η|<1 := by simpa only [abs_neg] using hη
      obtain ⟨s,H⟩ := seam_high_edge_positive_axes (a:=a') C hε hE hK h' hw₀ hw₁ ht (neg_nonneg.mpr hd)
      have he := edgeCorrectedBudget_flip_tail qC ε σ η 0 a' t' d'
      simp only [edgeCorrectedBudget,zero_mul,add_zero] at he
      rw [edgeScore_flip_tail,he] at H
      exact ⟨s,H⟩
  rcases le_total 0 t with ht | ht
  · exact flip a t d ht
  · obtain ⟨s,H⟩ := flip (-a) (-t) (-d) (neg_nonneg.mpr ht)
    have he := edgeCorrectedBudget_flip_all qC ε σ η 0 a t d
    simp only [edgeCorrectedBudget,zero_mul,add_zero] at he
    refine ⟨-s,?_⟩
    simpa only [←edgeScore_flip_all qC ε σ η a t d (-s),neg_neg,he] using H

theorem seam_high_edge_scalar_budget {E K D U Xi M : ℝ} (C : SeamHighEdgeBounds E K D U Xi M)
    {w : Fin 4 → ℝ} (hSum : ∑ i,w i=1) (h₃ : 0<w 3) (h₃₂ : w 3≤w 2) (h₂₁ : w 2≤w 1)
    (h₁₀ : w 1≤w 0) (h₀ : w 0≤1/2) (hEdge : w 2+w 3≤E) (hK : K≤(w 0-w 1)/(w 2+w 3)) :
    ScalarBudget qC w 1 := by
  let e := w 2+w 3
  let σ := (w 0-w 1)/e
  let η := (w 2-w 3)/e
  let a : Fin 3 → ℝ := ![e,(1-e-σ*e*η)/2,(1-e+σ*e*η)/2]
  have hs := hSum
  rw [Fin.sum_univ_four] at hs
  have h₂ : 0<w 2 := h₃.trans_le h₃₂
  have h₁ : 0<w 1 := h₂.trans_le h₂₁
  have h₀' : 0<w 0 := h₁.trans_le h₁₀
  have hE : 0<e := add_pos h₂ h₃
  have σe : σ*e=w 0-w 1 := div_mul_cancel₀ _ hE.ne'
  have ηe : η*e=w 2-w 3 := div_mul_cancel₀ _ hE.ne'
  have hσ₀ : 0≤σ := C.kNonneg.trans hK
  have hσ₁ : σ≤1 := (div_le_one hE).mpr (by dsimp [e]; linarith only [hs,h₀])
  have hη : |η|<1 := by
    dsimp only [η]
    rw [abs_div,abs_of_pos hE,div_lt_one hE]
    exact abs_lt.mpr ⟨by dsimp [e]; linarith only [h₂],by dsimp [e]; linarith only [h₃]⟩
  have w₀ : (1-e+σ*e)/2=w 0 := by rw [σe]; dsimp [e]; linarith only [hs]
  have w₁ : (1-e-σ*e)/2=w 1 := by rw [σe]; dsimp [e]; linarith only [hs]
  have w₂ : e*edgeMix η=w 2 := by
    unfold edgeMix
    rw [show e*((1+η)/2)=(e+η*e)/2 by ring,ηe]
    dsimp [e]
    ring
  have w₃ : e*(1-edgeMix η)=w 3 := by rw [mul_sub,mul_one,w₂]; dsimp [e]; ring
  have hW₀ : 0≤1-e+σ*e := by linarith only [w₀,h₀']
  have hW₁ : 0≤1-e-σ*e := by linarith only [w₁,h₁]
  have hAbs : |σ*e*η|≤e := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hσ₀ hE.le)]
    exact (mul_le_of_le_one_right (mul_nonneg hσ₀ hE.le) hη.le).trans (mul_le_of_le_one_left hE.le hσ₁)
  have hε : e<1/2 := hEdge.trans_lt C.eHalf
  refine ⟨a,?_,?_,?_⟩
  · intro j
    fin_cases j
    · exact hE.le
    · change 0≤(1-e-σ*e*η)/2
      linarith only [(abs_le.mp hAbs).2,hε]
    · change 0≤(1-e+σ*e*η)/2
      linarith only [(abs_le.mp hAbs).1,hε]
  · simp only [Fin.sum_univ_three,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.head_cons,Matrix.tail_cons]
    linarith
  · intro x
    let t := (x 1+x 2)/2
    let d := (x 1-x 2)/2
    obtain ⟨s,H⟩ := seam_high_edge_score (a:=x 0) (t:=t) (d:=d) C hE hEdge hK hη hW₀ hW₁
    refine ⟨x 0+2*s,?_⟩
    have e₀ : ((x 0+x 1+x 2)-(x 0+2*s))/2=t-s := by dsimp [t]; ring
    have e₁ : ((x 0-x 1-x 2)-(x 0+2*s))/2= -(t+s) := by dsimp [t]; ring
    have e₂ : ((-x 0+x 1-x 2)-(x 0+2*s))/2= -(x 0-d+s) := by dsimp [d]; ring
    have e₃ : ((-x 0-x 1+x 2)-(x 0+2*s))/2= -(x 0+d+s) := by dsimp [d]; ring
    have e₄ : t+d=x 1 := by dsimp [t,d]; ring
    have e₅ : t-d=x 2 := by dsimp [t,d]; ring
    simp only [Fin.sum_univ_four,Fin.sum_univ_three,signCenters,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,e₀,e₁,e₂,e₃,edge_moment_neg,a]
    unfold edgeScore edgeBudgetValue at H
    rw [w₀,w₁,w₂,w₃,e₄,e₅] at H
    linarith only [H]


end HlawkaSchatten.Threshold
end

section
namespace HlawkaSchatten.Threshold
theorem seam_high_edge_params_0 : SeamHighEdgeBounds (2/25) (5/7) (17739/1000000) (70961/1000000) (29/100) (11456/1000000000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,by norm_num,?_,?_,?_,?_⟩
  · have H := high_edge_numeric_0_localization
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_0_omitted
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_0_excess
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_0_gradient
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_0_gain
    push_cast at H
    linarith only [H]
theorem seam_high_edge_params_1 : SeamHighEdgeBounds (17/200) (3/4) (20799/1000000) (83201/1000000) (59/200) (15663/1000000000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,by norm_num,?_,?_,?_,?_⟩
  · have H := high_edge_numeric_1_localization
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_1_omitted
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_1_excess
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_1_gradient
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_1_gain
    push_cast at H
    linarith only [H]
theorem seam_high_edge_params_2 : SeamHighEdgeBounds (87/1000) (13/17) (22114/1000000) (88461/1000000) (1481/5000) (17667/1000000000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,by norm_num,?_,?_,?_,?_⟩
  · have H := high_edge_numeric_2_localization
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_2_omitted
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_2_excess
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_2_gradient
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_2_gain
    push_cast at H
    linarith only [H]
theorem seam_high_edge_params_3 : SeamHighEdgeBounds (9/100) (70/87) (24187/1000000) (96753/1000000) (613/2000) (21064/1000000000) := by
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    ?_,by norm_num,?_,?_,?_,?_⟩
  · have H := high_edge_numeric_3_localization
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_3_omitted
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_3_excess
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_3_gradient
    push_cast at H
    linarith only [H]
  · have H := high_edge_numeric_3_gain
    push_cast at H
    linarith only [H]
end HlawkaSchatten.Threshold
end

section
open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

theorem critical_sorted_extra_edge_band {w : Fin 4 → ℝ} (hs : ∑ i,w i=1)
    (h₃ : 0<w 3) (h₃₂ : w 3≤w 2) (h₂₁ : w 2≤w 1) (h₁₀ : w 1≤w 0)
    (hPeak : 49/100≤w 0) (hHalf : w 0≤1/2) (hLow : 7/100≤w 2+w 3) (hHigh : w 2+w 3≤87/1000) :
    ScalarBudget criticalQ w 1 := by
  have hm : 0<w 2+w 3 := add_pos (h₃.trans_le h₃₂) h₃
  have hd := hs
  rw [Fin.sum_univ_four] at hd
  by_cases ha : w 2+w 3≤2/25
  · apply seam_high_edge_scalar_budget seam_high_edge_params_0 hs h₃ h₃₂ h₂₁ h₁₀ hHalf ha
    apply (le_div_iff₀ hm).2
    linarith only [hd,hPeak,hLow]
  by_cases hb : w 2+w 3≤17/200
  · apply seam_high_edge_scalar_budget seam_high_edge_params_1 hs h₃ h₃₂ h₂₁ h₁₀ hHalf hb
    apply (le_div_iff₀ hm).2
    linarith only [hd,hPeak,lt_of_not_ge ha]
  apply seam_high_edge_scalar_budget seam_high_edge_params_2 hs h₃ h₃₂ h₂₁ h₁₀ hHalf hHigh
  apply (le_div_iff₀ hm).2
  linarith only [hd,hPeak,lt_of_not_ge hb]

theorem critical_sorted_extra_edge_band_wider {w : Fin 4 → ℝ} (hs : ∑ i,w i=1)
    (h₃ : 0<w 3) (h₃₂ : w 3≤w 2) (h₂₁ : w 2≤w 1) (h₁₀ : w 1≤w 0)
    (hPeak : 983/2000≤w 0) (hHalf : w 0≤1/2) (hLow : 7/100≤w 2+w 3) (hHigh : w 2+w 3≤9/100) :
    ScalarBudget criticalQ w 1 := by
  by_cases h : w 2+w 3≤87/1000
  · exact critical_sorted_extra_edge_band hs h₃ h₃₂ h₂₁ h₁₀ (by linarith only [hPeak]) hHalf hLow h
  have hm : 0<w 2+w 3 := add_pos (h₃.trans_le h₃₂) h₃
  rw [Fin.sum_univ_four] at hs
  apply seam_high_edge_scalar_budget seam_high_edge_params_3 (by rw [Fin.sum_univ_four]; exact hs)
    h₃ h₃₂ h₂₁ h₁₀ hHalf hHigh
  apply (le_div_iff₀ hm).2
  linarith only [hs,hPeak,lt_of_not_ge h]


end HlawkaSchatten.Threshold
end

open HlawkaSchatten.Threshold

theorem solution :
    let B := fun v : Fin 4 → ℝ => ∃ a : Fin 3 → ℝ, (∀ j,0≤a j) ∧ (∑ j,a j)≤1 ∧
      ∀ x : Fin 3 → ℝ, ∃ h : ℝ,
        (∑ i,v i*|(![x 0+x 1+x 2,x 0-x 1-x 2,-x 0+x 1-x 2,-x 0-x 1+x 2] i-h)/2| ^
          (Real.log 3/Real.log 2)) ≤ ∑ j,a j*|x j|^(Real.log 3/Real.log 2)
    ∀ w : Fin 4 → ℝ, (∑ i,w i)=1 → 0<w 3 → w 3≤w 2 → w 2≤w 1 → w 1≤w 0 → w 0≤1/2 →
      7/100≤w 2+w 3 →
      ((49/100≤w 0 ∧ w 2+w 3≤87/1000) ∨ (983/2000≤w 0 ∧ w 2+w 3≤9/100)) → B w := by
  intro B w hs hpos h32 h21 h10 hHalf hLo hBands
  rcases hBands with ⟨hPeak,hEdge⟩ | ⟨hPeak,hEdge⟩
  · exact critical_sorted_extra_edge_band hs hpos h32 h21 h10 hPeak hHalf hLo hEdge
  · exact critical_sorted_extra_edge_band_wider hs hpos h32 h21 h10 hPeak hHalf hLo hEdge

#print axioms solution
